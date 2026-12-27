import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s39125 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3514795) (lf 990888685111476246) (lf 90119)) (node (lf 8412490009117514285188) (lf 9371783753541599313964) (lf 8560262132181328658494) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 1026938370838528086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909355) (lf 6124994649384040972300) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 981879285692973100) (lf 7231979445490303877146) (lf 1384593)) (node (lf 97318390292621) (lf 7896161322331974303790) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 138003608616974) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 675618013457858574) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 139646903238710) (lf 999917875270189088) (lf 5570207763)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1044959918857977888) (lf 135804116066455) (lf 135804116066455)) (node (lf 3113020) (lf 7674701296663068655630) (lf 3113020) (lf 3113020))) (node (node (lf 14698373275) (lf 1080989262411497479) (lf 936845484885508144) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8486484160886587736122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 16846143548) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 999900282278576148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335431) (lf 3457387) (lf 7674701301061115166742) (lf 1335431)) (node (lf 1384489) (lf 963864886311043116) (lf 8560262136579375169606) (lf 1384489)) (node (lf 14027399367) (lf 8855473108646722584676) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 95666437734446) (lf 738678303845810208) (lf 10403045515)) (node (lf 34637770711055) (lf 8855464071760653877294) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 138003608666132) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 7305604285601620901902) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840614172431630340) (lf 1144016568389681159) (lf 990893084097576996) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 131948912164918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901705) (lf 1022418281623388198) (lf 8120901705) (lf 8120901705)) (node (lf 2089201) (lf 999917874062229518) (lf 2089201) (lf 2089201))) (node (node (lf 120957017735316) (lf 131950321795184) (lf 855785088431390776) (lf 120957017735316)) (node (lf 8523341871) (lf 1026937269984591950) (lf 8523341871) (lf 8523341871)) (node (lf 8707908163813707907236) (lf 124809335308356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309881) (lf 999917874464882708) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3375481) (lf 999917874599100438) (lf 1351813)) (node (lf 12416524453) (lf 810743594062610478) (lf 12416524453) (lf 12416524453)) (node (lf 119860392116362) (lf 1022408384273760268) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735119) (lf 7674674273965792755724) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 98965106638900) (lf 999895885037305888) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 837768491972378676) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 124809469149206) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 8560009904213916385294) (lf 7852564533) (lf 7852564533))) (node (node (lf 117657945956486) (lf 963886877550231636) (lf 792724797909237798) (lf 117657945956486)) (node (lf 34638307581975) (lf 119854821228598) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1022425978875985968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 6051252713483388846100) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580033433614) (lf 8855220876281263800364) (lf 122060556140600) (lf 1288063580033433614)) (node (lf 104465954111648) (lf 126451891093582) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454243941) (lf 138003609157712) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 6125039690877872898070) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3441023) (lf 6494001596149522546714) (lf 204817)) (node (lf 11745452195) (lf 1035923578652377134) (lf 11745452195) (lf 11745452195)) (node (lf 7583965263) (lf 1022401787338113038) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 999917873928011788) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436219409) (lf 98964099989509) (lf 990896382364074016) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 8043735278220454035508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713690646) (lf 1044959918455324698) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 999895883829346318) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 117656804851798) (lf 999903582021468198) (lf 14563877015)) (node (lf 101716906541208) (lf 1080966172667134010) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943790294) (lf 138003608961080) (lf 139652943790294) (lf 139652943790294)) (node (lf 3408159) (lf 6789149498030877360148) (lf 3408159) (lf 3408159))) (node (node (lf 8338730055520019054755) (lf 954857684640120876) (lf 120960775290940) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 108807751488355205353373736) (lf 6124958620587021942796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490135) (lf 6494001593950499291158) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 7010591492808599076886) (lf 155659)) (node (lf 1368103) (lf 1080958476085739564) (lf 8560181070686570725444) (lf 1368103)) (node (lf 1646665) (lf 1080981566367072342) (lf 1646665) (lf 1646665)) (node (lf 1630363544824922154) (lf 7969669056758351577100) (lf 1630363544824922154) (lf 1630363544824922154))) (node (node (lf 1646761) (lf 1026915282100977708) (lf 8560145018799807512602) (lf 1646761)) (node (lf 130304007577741) (lf 954858786567913518) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1022408384810631188) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7674521152677973508110) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 954865384510095418) (lf 1044957170078908448) (lf 10403094675)) (node (lf 12148170899) (lf 1080962874669400116) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 90166597746724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 8560145012202737745934) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805797013) (lf 1144039658134208517) (lf 990896383437815856) (lf 10805797013)) (node (lf 4094074925) (lf 8486529196882861523002) (lf 4094074925) (lf 4094074925)) (node (lf 64328477483077) (lf 1022431477373730878) (lf 64328477483077) (lf 64328477483077)) (node (lf 3244337) (lf 120956211658772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3375473) (lf 8560145016600784257046) (lf 1597579)) (node (lf 7046766631) (lf 981879284820557868) (lf 8560262142076933308496) (lf 7046766631)) (node (lf 14564270277) (lf 9372026978707803340900) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 7231862344203410636812) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 981880382318559239) (lf 6494001599448057430048) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1035923579860729902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544182333624451366932) (lf 1022407285433204758) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859763) (lf 999883789201260558) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 119855693643854) (lf 936838887815741476) (lf 14295408787)) (node (lf 134702591025317) (lf 1026937269984591926) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 1022424878693253158) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227907) (lf 5903633724897170210836) (lf 3227907) (lf 3227907))) (node (node (lf 2214813719) (lf 1144046255204073479) (lf 1044936275599523896) (lf 2214813719)) (node (lf 140200551866543) (lf 1026938369496236110) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1022431477910601798) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 5903651740395191353366) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3187075) (lf 1044957169407819798) (lf 188423)) (node (lf 15637881001) (lf 8043591159733843034158) (lf 15637881001) (lf 15637881001)) (node (lf 182524299526156) (lf 124803965485068) (lf 182524299526156) (lf 182524299526156)) (node (lf 17114734831) (lf 8560117989505461846028) (lf 17114734831) (lf 17114734831))) (node (node (lf 95667176464518) (lf 98965106835508) (lf 7674674284960909033504) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 8412553066105004310580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330671253) (lf 1022408385213284378) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 7010510423617259749390) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797335) (lf 116557159006292) (lf 828753594928267302) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 125352379449398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 124809335144496) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 720657308266528788) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 6862999537914772619308) (lf 936853181466918972) (lf 1319065)) (node (lf 13624713411) (lf 139646433427534) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 124809469689944) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 7010483406417541988374) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598057) (lf 8925921287) (lf 6789194537325686030362) (lf 598057)) (node (lf 12550758539) (lf 7896044228741662457902) (lf 12550758539) (lf 12550758539)) (node (lf 663569) (lf 1022413881966198798) (lf 663569) (lf 663569)) (node (lf 16175177937) (lf 6493920524759159963662) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940559) (lf 1144013269854748677) (lf 7674728328156437577760) (lf 14026940559)) (node (lf 11879702673) (lf 9371900851529957670964) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 1022418281220735008) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528306077753) (lf 7231952417295469838350) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458905) (lf 1080983766262743130) (lf 999907980068044838) (lf 12416458905)) (node (lf 11584834534455804051482) (lf 8043735281518988918842) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 17047478486) (lf 107758783856700) (lf 17047478486) (lf 17047478486)) (node (lf 3195173) (lf 999890386673778708) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 1035922479140749356) (lf 127558247841852) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 8855473099850629562452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 7674485122781442850828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359067) (lf 7231871356900223533078) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 999900282412793878) (lf 548883)) (node (lf 88859811120682653817520134) (lf 8043735273822407524396) (lf 999917877686108228) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1026940569861783642) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 6493947545257412608012) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 94566926450732) (lf 999913476820959258) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 8855401021365870575662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 124804502355988) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 8559964868217642598414) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 6789194542823244169252) (lf 12013723795)) (node (lf 1482805) (lf 954865381221548086) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 1022425978070679588) (lf 5973401685) (lf 5973401685)) (node (lf 17114783983) (lf 7674737325460087685134) (lf 17114783983) (lf 17114783983))) (node (node (lf 14832328853) (lf 1080990363332509798) (lf 7674737344151785357360) (lf 14832328853)) (node (lf 4228341815) (lf 8855473085556978401338) (lf 4228341815) (lf 4228341815)) (node (lf 13134604253569890156580) (lf 120959030550590) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424565) (lf 999903580813508628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1026915281094344748) (lf 122060556402776) (lf 3825606697)) (node (lf 15638143177) (lf 1144046255204139120) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 7969741114352389636108) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 1080959577006932014) (lf 7969741125347505913888) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 1144009971320422446) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237843) (lf 82470016352278) (lf 121510599237843) (lf 121510599237843)) (node (lf 991349) (lf 6789122473134578204686) (lf 991349) (lf 991349))) (node (node (lf 117110136316053) (lf 125353386082382) (lf 7674728330355460833316) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 981902372551442486) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 977398781112287384) (lf 124809335062566) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3482023) (lf 7010438369321756573716) (lf 3482023) (lf 3482023))) (node (node (lf 4228128791) (lf 139647037456504) (lf 8560145035292481929272) (lf 4228128791)) (node (lf 1564857) (lf 1080983764853276750) (lf 1564857) (lf 1564857)) (node (lf 131407277777063) (lf 138003609075782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309885) (lf 7010456384819777716246) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7010483408616565243930) (lf 1237127)) (node (lf 3959791659) (lf 810743598491795502) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 1022431474018287628) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718383) (lf 122055186415628) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 981883683739484212) (lf 855771894291857440) (lf 2214731791)) (node (lf 62125695688749) (lf 9371783757939645825076) (lf 62125695688749) (lf 62125695688749)) (node (lf 9002984002601856041108) (lf 1022421579353014298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 990883187016384526) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 1144030862645379156) (lf 8560118003799113007142) (lf 3825410069)) (node (lf 66524279136297) (lf 131949449314358) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 101161714024504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 7674566191972782178324) (lf 3178773) (lf 3178773))) (node (node (lf 2885984291) (lf 8043591158634331406380) (lf 120959432949820) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 8855401042256591503444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 15235530972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408207) (lf 990879889018322966) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253511) (lf 810742494416699399) (lf 999895884634652698) (lf 1253511)) (node (lf 33538393350181) (lf 9371783754641110941742) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027391120) (lf 1022421578547707918) (lf 14027391120) (lf 14027391120)) (node (lf 16175145137) (lf 999880490666328078) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879587985) (lf 102263507337270) (lf 7969885240535582031904) (lf 11879587985)) (node (lf 11879686289) (lf 9371909858729212428340) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1022424878290599968) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 8560117990604973473806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 119854821228551) (lf 8560226090190170095654) (lf 1269787)) (node (lf 105015911276715) (lf 954865383637680186) (lf 105015911276715) (lf 105015911276715)) (node (lf 23622975520) (lf 114355853721660) (lf 23622975520) (lf 23622975520)) (node (lf 3162407) (lf 7969786154746709934100) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 837764093925867564) (lf 999907981678657598) (lf 99517413499043)) (node (lf 56630687948871) (lf 9372026969911710318676) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 6051198665889813790732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490139) (lf 990883187553255446) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 120956345876502) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 990906280519008326) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9371981937213971415130) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 1144008872412823596) (lf 1044957169676255258) (lf 9597722763)) (node (lf 1433647) (lf 8855419035764380090414) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1022431474555158548) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 6789095451536813932558) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1080966172666970119) (lf 8560081973902582349860) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 102262634922038) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 124809469263908) (lf 5973385289) (lf 5973385289)) (node (lf 17114718399) (lf 7969930266636251168782) (lf 17114718399) (lf 17114718399))) (node (node (lf 14832377997) (lf 1144040757645852677) (lf 8560226095687728234544) (lf 14832377997)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 1044959920871243838) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473719) (lf 999907978860085268) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3424627) (lf 7969930271034297679894) (lf 303109)) (node (lf 11879653543) (lf 9371981911925203976236) (lf 11879653543) (lf 11879653543)) (node (lf 745547) (lf 1022399588180606988) (lf 745547) (lf 745547)) (node (lf 7584210991) (lf 7674638245168773726220) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 1144009971790233646) (lf 792721499374354464) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1026919677798301748) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 1022431474689376278) (lf 121510330785941) (lf 121510330785941)) (node (lf 958565) (lf 7674566188674247294990) (lf 958565) (lf 958565))) (node (node (lf 5838921751) (lf 8926462030) (lf 8560226089090658467876) (lf 5838921751)) (node (lf 34638441930791) (lf 117655797940278) (lf 34638441930791) (lf 34638441930791)) (node (lf 50033349713947) (lf 96763667513392) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 6493947549655459119124) (lf 3178761) (lf 3178761))) (node (node (lf 4228079631) (lf 7895990184446622285868) (lf 999913478834225208) (lf 4228079631)) (node (lf 12416589985) (lf 1080989262411497550) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 124809335406672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 7969687076654419230742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 139271) (lf 3539325) (lf 990879889286758426) (lf 139271)) (node (lf 11745468587) (lf 954858784151748654) (lf 11745468587) (lf 11745468587)) (node (lf 12322920480632667160590) (lf 138003608600588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662138928) (lf 999907978323214348) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 1044923081459990560) (lf 3288473613)) (node (lf 62125695672337) (lf 1080962874132250676) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 1022435873004388378) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 7010555459613533536270) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1035945571099918422) (lf 122056931246118) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 963872580610670650) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 1022424879901212728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 7010501419716539875348) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 810742498980167724) (lf 120959567183932) (lf 12013838499)) (node (lf 6778691653) (lf 8486484175180238897236) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642313) (lf 138004280361064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 738672806287671318) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 837764092583575559) (lf 999900282681229338) (lf 1253509)) (node (lf 11068316686594672508964) (lf 1035923578652573742) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131955422724240) (lf 1022431474152505358) (lf 131955422724240) (lf 131955422724240)) (node (lf 974965) (lf 6051207674188580175886) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 125353251864630) (lf 7969930276531855818784) (lf 1204243)) (node (lf 16174686353) (lf 9371927873127721943092) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 124809335013408) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 122055320633358) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 7969822198936891752496) (lf 12550627475)) (node (lf 1126004372998078634) (lf 8855401027962940342330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843875) (lf 14764761148) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 7010591491709087449108) (lf 3457325) (lf 3457325))) (node (node (lf 125905692598437) (lf 8412553061706957799468) (lf 999913479236878398) (lf 125905692598437)) (node (lf 118210990497987) (lf 981902374564741206) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080992019110232232) (lf 999880490532110348) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408225) (lf 792716001816215574) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 999895884366217238) (lf 155655)) (node (lf 8412526037914533249156) (lf 954857684640317484) (lf 122060556189758) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 9371972927815693402198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 6493929530858903093260) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 981879282806915079) (lf 7674701303260138422298) (lf 1646737)) (node (lf 95119232770189) (lf 8043735274921919152174) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1044959917650018318) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 7010438366023221690382) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 139647037456438) (lf 8560262115688654241824) (lf 1812127763)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25502318652) (lf 7969849201842958352398) (lf 25502318652) (lf 25502318652))) (node (node (lf 120409073868947) (lf 1080989263955099748) (lf 122057602334768) (lf 120409073868947)) (node (lf 33539064504365) (lf 8855419042361449857082) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 127550328954940) (lf 1859779) (lf 1859779)) (node (lf 3506479) (lf 8560117993903508357140) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597575) (lf 3506539) (lf 7969849206241004863510) (lf 1597575)) (node (lf 2751782949) (lf 9371909854331165917228) (lf 122060556255302) (lf 2751782949)) (node (lf 14564270279) (lf 1035953266674679908) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 999887087601975308) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 95666571952174) (lf 7674584212968361459744) (lf 11476787339)) (node (lf 61026049777679) (lf 1026916380605972526) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1044959918052671508) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 7674539167076483022862) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645083369476) (lf 1144016568994218042) (lf 999900283352317988) (lf 10182981059645083369476)) (node (lf 101716973740197) (lf 8053702710) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 91266109374502) (lf 8120901657) (lf 8120901657)) (node (lf 2081008) (lf 122060555796494) (lf 2081008) (lf 2081008))) (node (node (lf 120957017735308) (lf 131950456012912) (lf 936849882932019256) (lf 120957017735308)) (node (lf 12819325103) (lf 1080980466318344270) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 124809469526084) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 8560262109091584475156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3408249) (lf 8560262110191096102934) (lf 1613957)) (node (lf 15637749925) (lf 6862999539014284247086) (lf 15637749925) (lf 15637749925)) (node (lf 5033730061) (lf 1022413881831981068) (lf 5033730061) (lf 5033730061)) (node (lf 8523735087) (lf 7969822179145682452492) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 837768495663366196) (lf 8560081971703559094304) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 7822257255745224917044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 138003608682518) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 7674584203072756809742) (lf 7852433461) (lf 7852433461))) (node (node (lf 117657878806662) (lf 1026937272199315540) (lf 990888686185218086) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 1144034160575987766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 936845486160740400) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 6125039689778361270292) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 783720901215895596) (lf 1044956072177893432) (lf 1318945)) (node (lf 1597507) (lf 1144040757645852750) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 6493974572352735019030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 3473791) (lf 7010510430214329516058) (lf 335889)) (node (lf 12550791339) (lf 95665565122606) (lf 12550791339) (lf 12550791339)) (node (lf 663625) (lf 1022405085873045518) (lf 663625) (lf 663625)) (node (lf 16175194289) (lf 122060555780108) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731956877) (lf 98964972961844) (lf 999903581618815008) (lf 9731956877)) (node (lf 11879702701) (lf 8412670159695316156468) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 1022407286104293408) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 8560081961807954444302) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1144031961552699397) (lf 8560145025396877279270) (lf 10805780629)) (node (lf 1531963) (lf 102262635085882) (lf 1531963) (lf 1531963)) (node (lf 14967062742) (lf 1044959920468590648) (lf 14967062742) (lf 14967062742)) (node (lf 3490079) (lf 747678906030800916) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 963864884029079596) (lf 122060286918716) (lf 1351717)) (node (lf 125908377215173) (lf 8855464092651374805076) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404901) (lf 6493893502061884063756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211609) (lf 6789149499130388987926) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 7674674279463350894614) (lf 286731)) (node (lf 56628540203047) (lf 94566053691436) (lf 7969930296323065118788) (lf 56628540203047)) (node (lf 4899528773) (lf 1144031961552978006) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 990874390789013516) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 1035922479140667399) (lf 999906879751094298) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 9371900848231422787630) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1022413882368851988) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 7969669057857863204878) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 963872580610506757) (lf 747687702123823140) (lf 12013707411)) (node (lf 12550824099) (lf 9372026952319524274228) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 124805576097828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210015244697662) (lf 7674728318260832927758) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805797005) (lf 1144039658604183652) (lf 999903582692556848) (lf 10805797005)) (node (lf 1423171021246464044) (lf 8855464078357723643962) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731139018789) (lf 1130517868430622782) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 122055723286548) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7674728322658879438870) (lf 1335443)) (node (lf 3288670245) (lf 9371927868729675431980) (lf 122060556337232) (lf 3288670245)) (node (lf 15638012101) (lf 1144039658134372452) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 7674584201973245181964) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 981880385338818606) (lf 6789149504627947126816) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 9371981913024715604014) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486623764) (lf 1022408384944848918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 8559982882616152113166) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 119855827861582) (lf 120957285400612) (lf 117110136283283)) (node (lf 134702591025301) (lf 1080980466318344246) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374647496) (lf 1022425978204897318) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260675) (lf 6124994653782087483412) (lf 3260675) (lf 3260675))) (node (node (lf 2214813711) (lf 139646433427461) (lf 7674701319752812838968) (lf 2214813711)) (node (lf 139650796044462) (lf 1080981565829988430) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 1022435875957178438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 6493947550754970746902) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3219847) (lf 6493974574551758274586) (lf 319495)) (node (lf 8560118009301034123428) (lf 8412526041208705155118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 182523896823820) (lf 1022421578413490188) (lf 182523896823820) (lf 182523896823820)) (node (lf 16175194287) (lf 855760899175579660) (lf 16175194287) (lf 16175194287))) (node (node (lf 95667109314694) (lf 954862085975212084) (lf 7969822190140798730272) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 8486340042399976734772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002018649834406084) (lf 1022418280818081818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705476960436) (lf 7305658328797149446158) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 3825410071) (lf 116556286296071) (lf 7674674288259443916838) (lf 3825410071)) (node (lf 1515577) (lf 1144039658134208566) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 124809469362224) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7010483405318030360596) (lf 3260685) (lf 3260685))) (node (node (lf 1319057) (lf 810742496161595436) (lf 972881979022753852) (lf 1319057)) (node (lf 14161584323) (lf 8043744303011894837332) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 138003609223256) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 7231844335302459260950) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573189) (lf 7010555466210603302938) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 8486340039101441851438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965201) (lf 1022418280012775438) (lf 7583965201) (lf 7583965201)) (node (lf 16175177905) (lf 666610814203101198) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 999906880153747488) (lf 10805715085)) (node (lf 16174686383) (lf 8043744285419708792884) (lf 16174686383) (lf 16174686383)) (node (lf 135804653084887) (lf 87967574491168) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 7674674275065304383502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1080983766396960858) (lf 8560181054193896308774) (lf 14563942553)) (node (lf 11584834534455803985946) (lf 8412670162993851039802) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973352481) (lf 124807723647036) (lf 5973352481) (lf 5973352481)) (node (lf 3227941) (lf 8560036929110215540756) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044227608580) (lf 1080958476085542956) (lf 7674728344649111994430) (lf 88255274414894044227608580)) (node (lf 1026937276495052932) (lf 1035944470581657684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 999877191997177868) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 8560117995003019984918) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8412670155297269645356) (lf 8560262135479863541828) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 7010456379322219577356) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 94566053412871) (lf 8560226083593100328986) (lf 2885787659)) (node (lf 1062946280693907596) (lf 963865985822670894) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1022421578950361108) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 5903651735997144842254) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 7010555471708161441828) (lf 14161207443)) (node (lf 31339638579221) (lf 981886979388424246) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 1022431475628900388) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783967) (lf 7969885230639977381902) (lf 17114783967) (lf 17114783967))) (node (node (lf 14832328845) (lf 1080990363466727526) (lf 999907980739133488) (lf 14832328845)) (node (lf 69823216705591) (lf 1035930176930496570) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 124809335259198) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 8560145015501272629268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3506545) (lf 990900779739562006) (lf 1089541)) (node (lf 7046832169) (lf 9371972904725949218860) (lf 1044957173837004888) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 16845135932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 999890386136907788) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 95666438078510) (lf 999890387479085088) (lf 9731940491)) (node (lf 131403519221927) (lf 837768490630168628) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530437) (lf 124804636573718) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131109) (lf 720654009731645454) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295670933) (lf 126452897726542) (lf 999907979933827108) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 1026938369496236086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 138003608813606) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795))) (node (node (lf 4228128783) (lf 6641611587432091074604) (lf 990899682509619256) (lf 4228128783)) (node (lf 12819243169) (lf 119854821228622) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 1044959921408114758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 7231817313704694988822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3441021) (lf 7231844337501482516506) (lf 1368199)) (node (lf 3959808043) (lf 9371756733043346669614) (lf 3959808043) (lf 3959808043)) (node (lf 12322785372643846045710) (lf 1022435872064864268) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 1044912086343712780) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 936836688792485920) (lf 3288473615)) (node (lf 62125695688745) (lf 954862082686828596) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002017000365523092) (lf 1022424877887946778) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 999890386271125518) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 981902375437156438) (lf 855775192826740774) (lf 5972893717)) (node (lf 66524279136281) (lf 1144046255204073526) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 124806918275128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 7969714097152671875092) (lf 3195157) (lf 3195157))) (node (node (lf 87650737709102135901454371) (lf 8412526040109193527340) (lf 122058944577596) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 963886876543598676) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 16846143708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 999887088273063958) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384583) (lf 94566925910060) (lf 7010591495007622332442) (lf 1384583)) (node (lf 26941055082509) (lf 954858784151945262) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422724240) (lf 1022424877082640398) (lf 131955422724240) (lf 131955422724240)) (node (lf 132506789224625) (lf 8559955861018387841038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 8926117942) (lf 990900780410650656) (lf 14027071633)) (node (lf 16174686381) (lf 8486484157588052852788) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 1022425977802244128) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 855761998687207438) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 119855828107354) (lf 122060555993126) (lf 3959644179)) (node (lf 105015911276699) (lf 9371900854828492554298) (lf 105015911276699) (lf 105015911276699)) (node (lf 193519952724000) (lf 124808529051708) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260711) (lf 990888684977258516) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 7822257251347178405932) (lf 8560181067388035842110) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1144030862041350228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461608) (lf 6493920523659648335884) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3539291) (lf 999890386807996438) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 122055857504278) (lf 1597573)) (node (lf 1035920284480454790) (lf 8412679162496524402732) (lf 999913479773749318) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1080983765390327898) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 6789122472035066576908) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 810743599364210734) (lf 6125057710773940551712) (lf 10403029131)) (node (lf 34637904994343) (lf 981880384332185646) (lf 34637904994343) (lf 34637904994343)) (node (lf 8043744303020015894674) (lf 1022435872601735188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 693632411967373326) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 102263507845178) (lf 828752495416639524) (lf 1220629)) (node (lf 33538661720085) (lf 1144016568389681206) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 138003608797220) (lf 8120901717) (lf 8120901717)) (node (lf 17114587327) (lf 990906276760911886) (lf 17114587327) (lf 17114587327))) (node (node (lf 14832279693) (lf 1144040758115811430) (lf 999917876343930928) (lf 14832279693)) (node (lf 4228309039) (lf 1144016568390189114) (lf 4228309039) (lf 4228309039)) (node (lf 134705543946405) (lf 1022425980218163268) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178809) (lf 7969930269934786052116) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3473779) (lf 990906277297782806) (lf 565253)) (node (lf 12416524455) (lf 1080958476622889004) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1022401787203895308) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 990888684440387596) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 1144009971319816199) (lf 7010555469509138186272) (lf 1171471)) (node (lf 105015105904783) (lf 1080962874132054068) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510599237829) (lf 1130517865746268182) (lf 121510599237829) (lf 121510599237829)) (node (lf 958549) (lf 7969714093854136991758) (lf 958549) (lf 958549))) (node (node (lf 84023517546404981246148614) (lf 9060679758) (lf 999917875538624548) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1144031961552699446) (lf 34638441930775) (lf 34638441930775)) (node (lf 190221619183690) (lf 124806381404208) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211529) (lf 7674539170375017906196) (lf 3211529) (lf 3211529))) (node (node (lf 4228046863) (lf 8043564137036567134252) (lf 8560226100085774745656) (lf 4228046863)) (node (lf 1515697) (lf 125352379449422) (lf 1515697) (lf 1515697)) (node (lf 9076843046387410583718) (lf 138003474939984) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 990876590483390486) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204807) (lf 3359103) (lf 999887088541499418) (lf 204807)) (node (lf 11611234467) (lf 963865983540707374) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 7969930265536739541004) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 1035926877187244039) (lf 7231979448788838760480) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 98964100202548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 124809334964250) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1080981567373705302) (lf 1044926379994873894) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 981886979388588090) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853205) (lf 1022431476971077688) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 7674584206371291693076) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 9371756731943835041836) (lf 120960238354492) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 8855419056655101018196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 5460875833932270125068) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 7674584207470803320854) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384581) (lf 94566926106668) (lf 8560117997202043240474) (lf 1384581)) (node (lf 11068316686594672508940) (lf 1080959575597367342) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1728595) (lf 1022435872199081998) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 6124994650483552600078) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 126452763508790) (lf 990906277968871456) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 8486529193584326639668) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 138003474546720) (lf 135804653068487) (lf 135804653068487)) (node (lf 3113076) (lf 1044913185855340558) (lf 3113076) (lf 3113076))) (node (node (lf 14698111123) (lf 1035953265466703879) (lf 999900284157624368) (lf 14698111123)) (node (lf 1126004372998078618) (lf 963872582892437562) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 811075) (lf 15235514428) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 7674674278363839266836) (lf 3522861) (lf 3522861))) (node (node (lf 125906229469349) (lf 8486340038001930223660) (lf 8560226103384309628990) (lf 125906229469349)) (node (lf 127007083520195) (lf 9371927891819419615318) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080992018976014504) (lf 8559955859918876213260) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440993) (lf 7010555464011580047382) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286727) (lf 3391845) (lf 8560081966206000955414) (lf 286727)) (node (lf 8412526040113556504708) (lf 981879282807193644) (lf 1044956072580546622) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8855473100950141190230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 7010438364923710062604) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 1026915281966759980) (lf 7969849208440028119066) (lf 1384601)) (node (lf 97318390243469) (lf 8412670156396781273134) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7231799294908138962958) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 102263507501114) (lf 122060555943968) (lf 3422740499)) (node (lf 12550840499) (lf 1035926878395613236) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 990896381156114446) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868939) (lf 125353252028516) (lf 1044931877553012784) (lf 120409073868939)) (node (lf 4094124085) (lf 981886981401952314) (lf 4094124085) (lf 4094124085)) (node (lf 1859747) (lf 127558583386172) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 855765297222090772) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204363) (lf 3539307) (lf 990896381692985366) (lf 1204363)) (node (lf 3288670247) (lf 8412697176895033917484) (lf 990910679236673616) (lf 3288670247)) (node (lf 15638012103) (lf 9371981942711529554020) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 8560009903114404757516) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 954858787440328750) (lf 999889287967440928) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 9371972905825460846638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1022401787874983958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 7969687072256372719630) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645284720644) (lf 116557292929102) (lf 8560118002699601379364) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 139646433083446) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048106303450790821912) (lf 124805710315558) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162371) (lf 1044956069359321102) (lf 3162371) (lf 3162371))) (node (node (lf 120956615032972) (lf 1144046255204073477) (lf 120958627577912) (lf 120956615032972)) (node (lf 17114325179) (lf 116556286296142) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 138003609059396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 122060555845652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3424633) (lf 122060555862038) (lf 1105927)) (node (lf 12416589993) (lf 810743595673223214) (lf 12416589993) (lf 12416589993)) (node (lf 5436383245) (lf 1022418279878557708) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 990893082486964236) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 837768490630152199) (lf 828750296393383968) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 7896044232040197341236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 1044959918186889238) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 8560027918612425900046) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1080980467727859796) (lf 999895885439959078) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1035953265466703926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 1022431476434206768) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765))) (node (node (lf 270361) (lf 9371729710346070769708) (lf 1044957171689521208) (lf 270361)) (node (lf 4765294659) (lf 131949449314382) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 124809335472216) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293511) (lf 6789122477532624715798) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598033) (lf 3506559) (lf 999890387076431898) (lf 598033)) (node (lf 11745452171) (lf 1144009971319881774) (lf 11745452171) (lf 11745452171)) (node (lf 7583965257) (lf 1022407284896333838) (lf 7583965257) (lf 7583965257)) (node (lf 16175177961) (lf 5534689832924518449166) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715087) (lf 98964099989511) (lf 8560145022098342395936) (lf 10805715087)) (node (lf 132503030849709) (lf 8855392017465150701620) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 828740400788733966) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 1144031961552699399) (lf 7674728331454972461094) (lf 12416393365)) (node (lf 34638710399003) (lf 1144016568389845050) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 104460248924220) (lf 139652943790294) (lf 139652943790294)) (node (lf 3424547) (lf 7010510426915794632724) (lf 3424547) (lf 3424547))) (node (node (lf 55528894341157) (lf 981879282806997036) (lf 1044953867785797692) (lf 55528894341157)) (node (lf 954873085387358340) (lf 1026937271326900308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608659657) (lf 6789041407241773760524) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 747680005542428694) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 7969822184643240591382) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1144008871808450604) (lf 999913479639531588) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 8486529214475047567450) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 999881590043754508) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 1035922481355735084) (lf 7674737332057157451802) (lf 1138699)) (node (lf 792728653582860428) (lf 8043744282121173909550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1022418280415428628) (lf 14295916739) (lf 14295916739)) (node (lf 13651122103079349665842) (lf 990874390923231246) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161191059) (lf 981886982274367546) (lf 7010510435711887654948) (lf 14161191059)) (node (lf 12550824083) (lf 1144013269855305780) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1022421580024102948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210015244632126) (lf 999906878945787918) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14832378011) (lf 1144039658134208519) (lf 7674728336952530599984) (lf 14832378011)) (node (lf 1564735) (lf 1026922977675739194) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170628) (lf 972881979761164350) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3309873) (lf 1044916484390223892) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3441009) (lf 990899680227917846) (lf 1597587)) (node (lf 3825541157) (lf 8486529189186280128556) (lf 1044956073788506192) (lf 3825541157)) (node (lf 14564335817) (lf 1080990362460094566) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 999889286625263628) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 7305658338692754096160) (lf 1155085)) (node (lf 97318524510351) (lf 1080959576134516782) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308434414017740820) (lf 1022413882503069718) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 6125039686479826386958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 125353251864654) (lf 122056797028388) (lf 12147957909)) (node (lf 828761849185206420) (lf 116556286296118) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 977398781112287384) (lf 1022431475763118118) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3416479) (lf 6493929535256949604372) (lf 3416479) (lf 3416479))) (node (node (lf 4228128795) (lf 139646903238776) (lf 990896383974686776) (lf 4228128795)) (node (lf 12819308721) (lf 117655797940302) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798886) (lf 124809335324742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 6789095455934860443670) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3375485) (lf 6789122479731647971354) (lf 581639)) (node (lf 1400875) (lf 8486313017503677579310) (lf 1400875) (lf 1400875)) (node (lf 182524299477004) (lf 1022424876948422668) (lf 182524299477004) (lf 182524299477004)) (node (lf 17114718439) (lf 936825693676208140) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 954862082686615559) (lf 999900283083882528) (lf 1187857)) (node (lf 8781505959233624260750) (lf 8855274923874838855732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117540287063797563540) (lf 84669039607834) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 7674593210272011567118) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 116557293224020) (lf 990893084231794726) (lf 5972893719)) (node (lf 31339772813353) (lf 126451891093558) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 138003608895536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 7231844334202947633172) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 7822230229749414133804) (lf 120959030247484) (lf 1335331)) (node (lf 13624729795) (lf 8412679184486756958292) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 7674566193072293806102) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1106053) (lf 783720902088310828) (lf 7674638252865355120666) (lf 1106053)) (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 78071969841166) (lf 7583965257) (lf 7583965257)) (node (lf 132507057660081) (lf 7010429358823966933006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 1144013269854748679) (lf 8560172043696106668064) (lf 11879456909)) (node (lf 11879686313) (lf 8855401024664405458996) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 124805307662368) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 7969822180245194080270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 119854821228549) (lf 990906278371524646) (lf 14564139161)) (node (lf 11584825526706189451290) (lf 8486457139288823463994) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 23623041104) (lf 108858295500860) (lf 23623041104) (lf 23623041104)) (node (lf 3260709) (lf 6789194534027151147028) (lf 3260709) (lf 3260709))) (node (node (lf 95119098552483) (lf 94566053494828) (lf 7674737351848366751806) (lf 95119098552483)) (node (lf 1026937276696404100) (lf 9371981933915436531796) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789388489) (lf 8559928838321111941132) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440987) (lf 7674593214670058078230) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 855766396733718550) (lf 1138821)) (node (lf 127005338427555) (lf 8855392013067104190508) (lf 122060556238916) (lf 127005338427555)) (node (lf 5973286981) (lf 8855473103149164445786) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 999883789067042828) (lf 1958115) (lf 1958115))) (node (node (lf 5033271307) (lf 94567060668460) (lf 999917874867535898) (lf 5033271307)) (node (lf 1062944631225090188) (lf 9371909855430677545006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 6125012664882062114830) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1080966172666970117) (lf 7674638258362913259556) (lf 12013756563)) (node (lf 33538930286629) (lf 1035930175722176566) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401673) (lf 1022435873675477028) (lf 5973401673) (lf 5973401673)) (node (lf 17114783935) (lf 999907978457432078) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805747853) (lf 126452763656294) (lf 990906279042613296) (lf 10805747853)) (node (lf 4228341807) (lf 9371981919621785370682) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 122058542178366) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 7674728321559367811092) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3359091) (lf 999907978994302998) (lf 106501)) (node (lf 7046897705) (lf 8855473077860397006892) (lf 127558248792168) (lf 7046897705)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 8560036924712169029644) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 95666572296238) (lf 8560036935707285307424) (lf 11610988683)) (node (lf 105015240155279) (lf 98961281433652) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530389) (lf 1022424877619511318) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131093) (lf 7010483402019495477262) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230218758660702340) (lf 131950321729614) (lf 990906278237306916) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 1035945568885194806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311240331416) (lf 1044959919260631078) (lf 119311240331416) (lf 119311240331416)) (node (lf 3547567) (lf 999881590580625428) (lf 3547567) (lf 3547567))) (node (node (lf 1812127759) (lf 783720896786710572) (lf 7674737348549831868472) (lf 1812127759)) (node (lf 1564849) (lf 1144034160575987790) (lf 1564849) (lf 1564849)) (node (lf 131407143297191) (lf 972891875365814352) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3473789) (lf 7674566195271317061658) (lf 1630343)) (node (lf 3959775267) (lf 837765192095285294) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551566) (lf 124809334849548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 999903580276637708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 1026919677798285319) (lf 120957016965152) (lf 5435957263)) (node (lf 62125695688721) (lf 981883680853704756) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834291348) (lf 1022425977399590938) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 8560036925811680657422) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 981902375571374166) (lf 882796790993616934) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 139646433427510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029609626) (lf 1022421581366280248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 999887088138846228) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 1044942872669356092) (lf 11208532131)) (node (lf 6778593349) (lf 9371909876321398472788) (lf 6778593349) (lf 6778593349)) (node (lf 66527500738633) (lf 127558584336488) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457359) (lf 8560009908611962896406) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646727) (lf 94567060127788) (lf 7674674281662374150170) (lf 1646727)) (node (lf 33538393350157) (lf 981880382318821422) (lf 33538393350157) (lf 33538393350157)) (node (lf 16107839632) (lf 1022425976594284558) (lf 16107839632) (lf 16107839632)) (node (lf 16174948529) (lf 5682272792713718054926) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027202705) (lf 9060335670) (lf 999907979665391648) (lf 14027202705)) (node (lf 132503030833297) (lf 8855419039062914973748) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 1022431475360464928) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089211) (lf 936826793187835918) (lf 2089211) (lf 2089211))) (node (node (lf 3959644171) (lf 1144034161046044762) (lf 1044956070969933862) (lf 3959644171)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 118753900298300) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 999895884231999508) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 7896044227642150830124) (lf 7969930293024530235454) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 8486484176279750525014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 7231790286609372577804) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3318163) (lf 8560036930209727168534) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1044917583901851670) (lf 1138823)) (node (lf 1035923583082487942) (lf 8486466138791496826924) (lf 8560226107782356140102) (lf 1035923583082487942)) (node (lf 7047159881) (lf 9372026973210245202010) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 7010483400919983849484) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 95666437537838) (lf 6493992592248802672672) (lf 11476770955)) (node (lf 26941189316623) (lf 9371927869829187059758) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 124809334915092) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7010456380421731205134) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 102263642062906) (lf 7010591500505180471332) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 119852807864374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385241) (lf 1044959919126413348) (lf 5973385241) (lf 5973385241)) (node (lf 140204310257855) (lf 999913476015652878) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87971266199692) (lf 1144040757645852679) (lf 8560262124484747264048) (lf 87971266199692)) (node (lf 69823216672815) (lf 963886874261880910) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 1022431477776384068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227961) (lf 999913476418306068) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155205) (lf 3506547) (lf 999913476552523798) (lf 1155205)) (node (lf 15637749927) (lf 9372026947921477763116) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 1022405085738827788) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 999895883695128588) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 1144009971924451374) (lf 7674638256163890004000) (lf 3154255887)) (node (lf 105015105872015) (lf 98964100005940) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007239381) (lf 1022435872735952918) (lf 134705007239381) (lf 134705007239381)) (node (lf 958517) (lf 990879888481452046) (lf 958517) (lf 958517))) (node (node (lf 83573018345606) (lf 139646903238734) (lf 1044956070835716132) (lf 83573018345606)) (node (lf 31339772698647) (lf 1026940568519524406) (lf 31339772698647) (lf 31339772698647)) (node (lf 190221619183642) (lf 1022421580829409328) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227913) (lf 999883789603913748) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580436119574) (lf 8412499018511429255212) (lf 999917876880801848) (lf 1288063580436119574)) (node (lf 1515681) (lf 1144039658134208590) (lf 1515681) (lf 1515681)) (node (lf 9076870067985174806694) (lf 122059750137936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 999883789738131478) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335879) (lf 3383707) (lf 8560009910810986151962) (lf 335879)) (node (lf 12550774955) (lf 981880382318624814) (lf 12550774955) (lf 12550774955)) (node (lf 663631) (lf 1022398488803180558) (lf 663631) (lf 663631)) (node (lf 1657386792259289136) (lf 999913475881435148) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 7674701306558673305632) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1144013269854961716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713788998) (lf 124809469181978) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 7969786151448175050766) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 117655797940229) (lf 7674701309857208188966) (lf 10805780631)) (node (lf 12416622761) (lf 1026922976333381690) (lf 12416622761) (lf 12416622761)) (node (lf 14832845012) (lf 1022435875017654328) (lf 14832845012) (lf 14832845012)) (node (lf 3162391) (lf 990882087907393556) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 837764092583657516) (lf 122059749982268) (lf 12013854883)) (node (lf 117111478853827) (lf 981901275053113428) (lf 117111478853827) (lf 117111478853827)) (node (lf 108807456308923179341512744) (lf 5534662810227242549260) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408215) (lf 999889287296352278) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 94567060324396) (lf 855768595756974106) (lf 1646725)) (node (lf 11068316684945203691532) (lf 95665565319214) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 124809334865934) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 6493929531958414721038) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 131950321729590) (lf 999913477223612448) (lf 1812111379)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 124809469231136) (lf 122609976533143) (lf 122609976533143)) (node (lf 25502318652) (lf 7231979438893234110478) (lf 25502318652) (lf 25502318652))) (node (node (lf 12550627467) (lf 1035953267681312868) (lf 8560118009296671146032) (lf 12550627467)) (node (lf 1126004372998013082) (lf 9371909862027747311674) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 811043) (lf 14898978876) (lf 811043) (lf 811043)) (node (lf 3359023) (lf 7969822183543728963604) (lf 3359023) (lf 3359023))) (node (node (lf 125906229502117) (lf 8855274919476792344620) (lf 990910678028714046) (lf 125906229502117)) (node (lf 127008023060679) (lf 8486529212276024311894) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 5682272791614206427148) (lf 909411) (lf 909411)) (node (lf 3473761) (lf 7674638250666331865110) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 828744798835245078) (lf 548871)) (node (lf 8412526040113757855876) (lf 1026915279751987244) (lf 999907982081310788) (lf 8412526040113757855876)) (node (lf 1035945575395639430) (lf 1035945570093285462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 7674521151578461880332) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 1026915279751708679) (lf 999903581216161818) (lf 1646745)) (node (lf 130304007577765) (lf 8855392014166615818286) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 1022407285298987028) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7305586271203111387150) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 102263641718842) (lf 1044956070567280672) (lf 10134659219)) (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244697710) (lf 999903580410855438) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 981886983751221386) (lf 125353386246244) (lf 7674701315354766327856) (lf 981886983751221386)) (node (lf 4094124077) (lf 9371927876426256826426) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 1022424880303865918) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 936830091722719252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3285391) (lf 999903580947726358) (lf 1335435)) (node (lf 3825541159) (lf 8855419034664868462636) (lf 999917878491414608) (lf 3825541159)) (node (lf 14027399365) (lf 1080989262948466788) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 7010501415318493364236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 981880385204600878) (lf 8560027928508030550048) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8855473078959908634670) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623812) (lf 1022405086409916438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 990876589946519566) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 117656804573262) (lf 855774093315112996) (lf 12147925139)) (node (lf 101716973625493) (lf 981901273039798326) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 1022421580158320678) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 1044957168870948878) (lf 3195139) (lf 3195139))) (node (node (lf 120957017686156) (lf 1144046255673950320) (lf 122058139205688) (lf 120957017686156)) (node (lf 17114325167) (lf 1144030862041055310) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1044956069761974292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3449251) (lf 1044956069896192022) (lf 122887)) (node (lf 15637815465) (lf 7822230230848925761582) (lf 15637815465) (lf 15637815465)) (node (lf 182524299526212) (lf 76972458213388) (lf 182524299526212) (lf 182524299526212)) (node (lf 16175194343) (lf 999900281741705228) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174434898054) (lf 98964972617780) (lf 7010591498306157215776) (lf 79174434898054)) (node (lf 8781442908838841073806) (lf 8043618184630142189620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 1022405086678351898) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 747675607495917582) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 1080980467862077524) (lf 8560081975002093977638) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 1080989262411497526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610379350219) (lf 1022435874480783408) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149))) (node (node (lf 270353) (lf 810742494550982700) (lf 882809985133166652) (lf 270353)) (node (lf 13356277955) (lf 1144046255204073550) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 138003475005528) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 720658407778156566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598041) (lf 95666437472263) (lf 8560036932408750424090) (lf 598041)) (node (lf 12550758563) (lf 837765193437495342) (lf 12550758563) (lf 12550758563)) (node (lf 925777) (lf 1022408384407977998) (lf 925777) (lf 925777)) (node (lf 132507057856721) (lf 5903624714399380570126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 98965107179572) (lf 7305793446681575456800) (lf 11879456911)) (node (lf 11879702697) (lf 954862085102796852) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7010591488410552565774) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 999906880556400678) (lf 14563877013)) (node (lf 11584834534455804051498) (lf 7896161328929044070458) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 17047478490) (lf 124807320944700) (lf 17047478490) (lf 17047478490)) (node (lf 3178789) (lf 7674593213570546450452) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 1026915279751790636) (lf 14899970108) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 9371972926716181774420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 7010402336126691033100) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342681) (lf 7010510428015306260502) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 990893083158052886) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7896161321232462676012) (lf 8560226106682844512324) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 8855464095949909688410) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 5903651734897633214476) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 1080958476085460999) (lf 7969930273233320935450) (lf 1006739467)) (node (lf 1062946280693907620) (lf 8486466139891008454702) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 81370504724500) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 999881590177972238) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 8560036937906308562980) (lf 10403111059)) (node (lf 837768498751226002) (lf 102259816349750) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 8560172033800502018062) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094669) (lf 1144039658738401380) (lf 990899681972748336) (lf 10403094669)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604255219359170596) (lf 1022435875420307518) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326257) (lf 7674701299961603538964) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3457393) (lf 999906879482658838) (lf 1597603)) (node (lf 7046766629) (lf 8855464070661142249516) (lf 1044957173300133968) (lf 7046766629)) (node (lf 15638077641) (lf 1144040757646000230) (lf 15638077641) (lf 15638077641)) (node (lf 131957302001836) (lf 7010510422517748121612) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 3020038157) (lf 1035923580733145134) (lf 7674593220167616217120) (lf 3020038157)) (node (lf 105015240155303) (lf 9372026949020989390894) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486509076) (lf 1022418280549646358) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007157) (lf 6493974567954688507918) (lf 2007157) (lf 2007157))) (node (node (lf 14295441557) (lf 125351037091847) (lf 7674701308757696561188) (lf 14295441557)) (node (lf 1098979476296319140) (lf 1144030862041055286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311374647448) (lf 1022435873809694758) (lf 119311374647448) (lf 119311374647448)) (node (lf 3449251) (lf 6789077440436839301140) (lf 3449251) (lf 3449251))) (node (node (lf 2214780943) (lf 139646433427463) (lf 999903583229427768) (lf 2214780943)) (node (lf 12819308705) (lf 1026940568519524430) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 124809469542470) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244349) (lf 693636810013884438) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1171591) (lf 3391869) (lf 720660606801412122) (lf 1171591)) (node (lf 3154485291) (lf 8855247898978539700270) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1022425976460066828) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 120955674787852) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 963869285229969460) (lf 8560118000500578123808) (lf 1140973581)) (node (lf 1450033) (lf 837768494790950964) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 124804905009178) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 7969741115451901263886) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 1144030862511161428) (lf 999900283486535718) (lf 2214797333)) (node (lf 66524279136309) (lf 1144040757645852726) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 1044959919931719728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 7896017206044386557996) (lf 122058541875260) (lf 2617548835)) (node (lf 14161600707) (lf 8486466160781729382484) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 14899970147) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359055) (lf 7969714098252183502870) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187975) (lf 810742499852582956) (lf 7969786158045244817434) (lf 1187975)) (node (lf 24741897609229) (lf 837765196256067630) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839688) (lf 124804099702798) (lf 16107839688) (lf 16107839688)) (node (lf 16175145169) (lf 7674512145478718750734) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 1144013270459334708) (lf 7674737335355692335136) (lf 14026940557)) (node (lf 132503030833321) (lf 963869284357554228) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 1022421579755667488) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 999900281875922958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 119855693889626) (lf 999913477626265638) (lf 7969822190145161576596)) (node (lf 11584834533905444192282) (lf 8855392020763685584954) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23623041056) (lf 124807857881148) (lf 23623041056) (lf 23623041056)) (node (lf 3309861) (lf 7674638249566820237332) (lf 3309861) (lf 3309861))) (node (node (lf 99517145063587) (lf 1144008871808253996) (lf 990900782423916606) (lf 99517145063587)) (node (lf 1630279) (lf 1080980466855444564) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 5903624713299868942348) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473755) (lf 7969741119849947774998) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 936831191234347030) (lf 1204357)) (node (lf 783718705347707014) (lf 954857687056285740) (lf 7969930297422576746566) (lf 783718705347707014)) (node (lf 7047028805) (lf 1035947769116541018) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 6125039685380314759180) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 1144008872278605868) (lf 122060555894810) (lf 1812062219)) (node (lf 1062946280693858444) (lf 8486484154289517969454) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1022425976996937748) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 6493947546356924235790) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1080966174076698682) (lf 999895885305741348) (lf 14161240211)) (node (lf 33538930286613) (lf 1080966172666970166) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901719) (lf 124809335046180) (lf 8120901719) (lf 8120901719)) (node (lf 17114718431) (lf 8560181040999756775438) (lf 17114718431) (lf 17114718431))) (node (node (lf 14832378005) (lf 126452897874022) (lf 999913478297354288) (lf 14832378005)) (node (lf 69823216705583) (lf 1080966173204283450) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 138003609010238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 7674737328758622568468) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3391859) (lf 8560181045397803286550) (lf 172037)) (node (lf 11342766245) (lf 1035922480349102124) (lf 11342766245) (lf 11342766245)) (node (lf 647243) (lf 1022398488668962828) (lf 647243) (lf 647243)) (node (lf 7584211023) (lf 7010555458514021908492) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 1144009971319816197) (lf 6789194540624220913696) (lf 11611021453)) (node (lf 131403519221903) (lf 981883680853508148) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785989) (lf 1022425977131155478) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 7231844330904412749838) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 131950455947342) (lf 999913477492047908) (lf 1237015)) (node (lf 1098979476296204436) (lf 1080981565829988406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 1022418282294476848) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8559964871516177481748) (lf 3383707) (lf 3383707))) (node (node (lf 4228079639) (lf 6862972516317008347180) (lf 990906279579484216) (lf 4228079639)) (node (lf 1564833) (lf 1035953265466703950) (lf 1564833) (lf 1564833)) (node (lf 9076870068535266394310) (lf 1022435876628267088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 7674539171474529533974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 57349) (lf 3506557) (lf 7969714100451206758426) (lf 57349)) (node (lf 90067113590792198824411146) (lf 95662746550318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322920481182758518798) (lf 124809469067276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1657386792662138960) (lf 7674728317161321299980) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214731789) (lf 1026919680147488820) (lf 122056528592928) (lf 2214731789)) (node (lf 62125695672361) (lf 1026919677798498356) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1022431474957811738) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 792711603769704462) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1026938371845161046) (lf 120957419618342) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 954865381221711930) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224362949183415074970) (lf 882806688678707256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 8560009907512451268628) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 8855247897879028072492) (lf 936857579513495612) (lf 11476967587)) (node (lf 55531042054213) (lf 8412697198885266473044) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 127558584352872) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490127) (lf 6789140491931134230550) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187973) (lf 837764097616855084) (lf 7969822186842263846938) (lf 1187973)) (node (lf 33538124849165) (lf 1026916379263615022) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422724240) (lf 936826794463068174) (lf 131955422724240) (lf 131955422724240)) (node (lf 8892402629997261095088) (lf 5903633721598635327502) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 116557158711350) (lf 8560181050895361425440) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 981883682867068980) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 1022435873407041568) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 120955809005582) (lf 2056411) (lf 2056411))) (node (node (lf 6107389979) (lf 1144034161180262490) (lf 7674674293757002055728) (lf 6107389979)) (node (lf 102816351084699) (lf 8486466146488078221370) (lf 102816351084699) (lf 102816351084699)) (node (lf 827491) (lf 124809065988156) (lf 827491) (lf 827491)) (node (lf 3244331) (lf 8560081965106489327636) (lf 3244331) (lf 3244331))) (node (node (lf 99517413531813) (lf 8043618180232095678508) (lf 990906279982137406) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 8855419057754612645974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 7674512144379207122956) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375457) (lf 6789194535126662774806) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 7231979443291280621590) (lf 1204359)) (node (lf 1035923583015338118) (lf 8855401020266358947884) (lf 999917877820325958) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1144034160576233562) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7231844329804901122060) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 837765197128482862) (lf 6789140497428692369440) (lf 13624254603)) (node (lf 34637904994319) (lf 8486529190285791756334) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369477) (lf 124809469132820) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7231817309306648477710) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 1144016568860000314) (lf 7674674287159932289060) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 125351037091894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865737) (lf 1022413883576811558) (lf 66526426865737) (lf 66526426865737)) (node (lf 9408965512754617893054) (lf 8560226076996030562318) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990879889287708812) (lf 1144040758250029158) (lf 122060556075056) (lf 990879889287708812)) (node (lf 8523341879) (lf 981901273039798350) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229092) (lf 1022435875822960708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 8560226080294565445652) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3252619) (lf 8560226081394077073430) (lf 1220741)) (node (lf 11879653541) (lf 1144008871808794668) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1022407284762116108) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 8560081960708442816524) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 98964972421172) (lf 990888685782564896) (lf 5301985295)) (node (lf 131403384938639) (lf 1144013269854765108) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 124809334931478) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564565) (lf 999887087736193038) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 139647037456462) (lf 6789194543922755797030) (lf 963853893275631750)) (node (lf 65424767508519) (lf 1080983764853276726) (lf 65424767508519) (lf 65424767508519)) (node (lf 190221619118106) (lf 1022424879364341808) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260681) (lf 8559982885914686996500) (lf 3260681) (lf 3260681))) (node (node (lf 1288063580436119566) (lf 8486285994806401679404) (lf 8560262128882793775160) (lf 1288063580436119566)) (node (lf 1450145) (lf 1080990361923141710) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 124809469624400) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 8559982887014198624278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598023) (lf 3408255) (lf 999889287564787738) (lf 598023)) (node (lf 11611234443) (lf 1026916379263418414) (lf 11611234443) (lf 11611234443)) (node (lf 7583965263) (lf 1022399588314824718) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 8560226075896518934540) (lf 16175194345) (lf 16175194345))) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 7969849211738563002400) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 7896161325630509187124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 138003608715290) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 990888684574605326) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 117655797940231) (lf 990896382766727206) (lf 12416393367)) (node (lf 12416622745) (lf 1035930175722340410) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 124809335210040) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 999889287162134548) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 94563234922540) (lf 1044949469739221052) (lf 12013887651)) (node (lf 125907571876035) (lf 9371927890719907987540) (lf 125907571876035) (lf 125907571876035)) (node (lf 108807751456828358694338600) (lf 5903597691702104670220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424599) (lf 8560027923010472411158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 954857687928700972) (lf 122056125939738) (lf 1253521)) (node (lf 97318390292645) (lf 1144009971320078382) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 124809469083662) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 6789077437138304417806) (lf 958515) (lf 958515))) (node (node (lf 3422724115) (lf 8926462006) (lf 8560226086891635212320) (lf 3422724115)) (node (lf 3691421747) (lf 1026919679140855860) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 138003608764448) (lf 135804653068439) (lf 135804653068439)) (node (lf 25502318652) (lf 7305766415188206534670) (lf 25502318652) (lf 25502318652))) (node (node (lf 14698111115) (lf 1080989263820882020) (lf 855780690384879664) (lf 14698111115)) (node (lf 1126002723126591642) (lf 8412697184591615311930) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876195) (lf 15235530812) (lf 1876195) (lf 1876195)) (node (lf 3408175) (lf 990893083023835156) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 837764096744439852) (lf 999917877283455038) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 8855464093750886432854) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 5903633720499123699724) (lf 909387) (lf 909387)) (node (lf 3490145) (lf 7969786155846221561878) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p39125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e23cec83f0f394d9612185f8903f207c42887d08f431fd43d05363890a137a9b0c20b15794d7e31a870690432084304531b8df21aac185830d263615629aec6f90aa61aac1c0535b8d762b9a9acc72d109d4d5e22f865aa6a74c0c9a7534b8e6e213437e53498df2098c1d1837ca68f190456d534584c6189a91fc439247d49269a6924911c94c5634b86ab099d0de637c8263075219441bc869f0e3d49263f487070e6e19e49274d9590ba1fa2472c53f0a7a17fc98a48e18fd6213c9a247ff8df209a40c2837e8e1f190438645398a720e349a545398a721ffc47288e1074a0e8c1da83b707622c343918a51157a4d3c42d87370f921fdc3878d9513b209743158293015a49d456d4d95957a4d3c42d8737109a1b6c47386fb0d762b9c6ca81a1212e04bc09481a9027a41126cac55b24922bda387d0c12692433229cc7ff249a27646ca90870df20df41bd861b0c4a098c34f86ab0ab2294438f8abd15ee2c3436d92470a721c3a3ffc17103022bdc9a687ff268e239c0be93530c621c34586865115b6032c5289355817e3c1a9a9c17103022bdc9a687ff268e1be44738abd269e2c3438f86e515de4d049a8c139204d4d3e36d870aa69b216c42f87370e5a21343f593448fff4d1c9a547338e661ffa9a5d34b14a20e6c55e534b8df2098c1bc869f157a0e7c58686510e3d4d2611885710ade038420c815925ab01ac96a835aa68f0e340b883a5161a0e8c52886430e1a216c42f87370e5a21343f5818115ee4d1629e93438cfa1bea9a0c10f02854cfe9368adaa67b1be41be533b8a22137a997c4c303411c3e1318a510c862af41ce870f10be1cb43f587850a7514be99787068a5714ac043852ea673123424780308a17060457b45058a161a7428253378c861b6c1ce8708a66b1bec97d93338dae18ec38453318af216ba997d2fb0e014cb611e82370b3d4cae2c0858504314ca639b881d0c114c9e38193258c12213442e881c8fe31ccc3f853238df20dfa936d3210df6213439b87e910b649b2990c43b0c8219e433e870708eb11d429d531f90a21faa98ec43f263710f4018531988be112223ac4750fd54c5e1868030a5f34be443053158d061c1a989c5830b0a00c2988c6d90e0d4c3e42a930d90621f2a978d2f10e0d4c2e32c9309909e21444155307846a08bc88e5305a5ee19643be885d10514c0e21c885f0e5a1fac42d8737109a1bec33e853aa603077410f52ff84c60b2297ec57f0c5a4aba97dd2df10b51e1621d8ada8e6b1cd43c252f9908e203a97bc24f05a20a9297ac61b0c160a3a922d2450c114bce1f885aea5e31b6c55e52ef8c121fbc4188820a5db0bcc14752eb86060d9a974c25306060dba973c16102794b9623e84dca5c714ec22487e910ba1f22970c7e925bf2174426478190621e0296ec7811062218a96dc2170c9e086a96cc10702694b5e02982170c9e4a3a1acc35900d64b563cf92d3904e1cfa2d8c3c708050ace02985b105660862968c043013e02e219bc041046e0754101432d865a1a5c19b52cf80a608e41578216a59b12442a9410b821a042c35652cb860a0de2964c69f0d56140a963c4e309d61ab2960d2c121e2103487c52c5a58a42dc11a90c2a58b08c411990cea5874b0c881841b21f14b0e20e841921fd4b06207841921dd4afe01f816501154af62c085b50c4d4aee0ea820103fe1b1c19852b983aa0802959c055256549761c3925ca56f15fc2c183e6a56b4abc31386f7030d4ac611c8237051d43b695890ed082643fa873d0e721ee102c87650e78822105c87352b3879a1002958c41b082e43a2957c6f904ba189a956c16d08624a9a84dd09b216a088c853509b845208bc84d52ab844a08cc85a52a9846608bc84e52a780a608ec04552a584620d52951c18f1e914a862a7862689f7212c3c344f589f613d4356529f884211da94ec66f08f14a6e02a842501154a662c086f50dc61ab294bc18906694a560ca8334a5270ec41dd90baa52310bc33785f88ed3212c3b4528b80a64a2a947c23700a6075410d528d855e4a22945c21b0032022a944c053047208723e0c8490f811e961b781c10f4a21443b052878f461eac39b8733109a1fc429e867d0e0506fe1ca80bf037d4a1636d839f0e1d4a0e217808aa5031c0c42687370f4620d41b386050d19208e41c88470f4d1f363e686090e66208a93fc4910dee156421e8402a4fb21743d1527b86061b6c1b792610e1149e6934856ca4ef21743fb44758e5a217a237c46f010611d293ac45d086e112291bd2370ab1471e8e38e4b088a4722926c6f9249949662bb86c124b149ce1828334a4e314442b6459d8afe1672937c133034149b6320843b0e0e1a0c29d526b82ee0dba934d23d0fed06f609c81bca4cb1af41c486fca4bb497439b884d24ca1e94396926790be1c2c33c86fca4cb0da4931c67f0df9498642f925f90a21e9292ec7a310b60da4342870aa4b70c041b3525983ca164292bc45d0ad9495637c8378a4a710ac2fc52518fd21cdc927c84d0df5493612e837ca49705dc129853d0d160dba924c70b10be1cb43f58439248e1a1c29d52478c86093c384860910be4916428881ea4871ac437e52418616086a91fc47f0a750dae0bb836aa47b217442d523b8aae1aac1bf52398aae48de24b8499006117ce21b83f108a117c62f880890be5) (ReplayFast.packedGroup 6 0x14c10b421980a6086210dc0530435087e029821e880b0154202440780aa101a201c0550805100602a84008e3f1bd438f421d80a60872100c0410401490602992408aab1bdc2aa45538dee154a1c0c6f90701156637b85588aa31bdc2a845578dee155a0f0c58503c10f462c183d08197013c06545bd8b0216f209fc051027d050e0288142828301440a040c9809e0322062c04f0189031e02780c6817300f405c4135807e04d209ec0510279167e2bf859e8b4715fc2d145bb8b0216ea2dcc5810b7116de2c085b683ff01040ff42078082081a101c04104050816020820487cf010c1f343e580860f921f5c04307d50fa602183e887db010c1f6437b8df20dea2d0c57f0b4116962bf85a4a77f013c9df53938c564e4a9b5c6f726d54cae029932aa56f010c95b436b870e0daa40fc81f0c110dae0bb928706d51c963928012a7a7037407090c8a7a304e454853cf818a028c9e6c0a50c4d4f2e356811927894f2630f826904ce1ab49e3c493092a00c29e2c61f0c3a02ac98953c3834e068404d80b8a3b347642d49156a78318ec2d653bf81d24eea9dec3cd08054eee05280c6a773013c02982c6a76f079413c53b580aa14129d9c5850c3e080c14853b1886e117422a53af84ba062c14953ad891213429d5c42308520f429d4d0a51eaa0c648664f999f3a39c42278f98a74f3c1c8fc844f23e13ade75b8fcb036a414a82cd0591fa206d475e53a38af218fc36f93a2a74b1ae49d0c253109f0e5c9d0472d8e5a213a9d1c20b0b594e86321885aa73f1ae437e539d85e60974148510ba2363f6419e910a8ef320c43bc52df807e01046488d0b0632354a92dc25324b5216e37e92df10b51f5641887d4a69715240c347a3a6961e8a272c4e50d594e6e18786aca733094c1c78366a72f0bcc14b5395807e01049395393807a010417282590521208e411868c8efb21743be539183ca342a9c7c2231a694e069c0806aa71b191c2dc538b8916156c26948099062202239ec83f0e7a01aa9bbc06b26ee079a9c4c807108e214a9c3c15f01150abe15782188ebb21243ae47478dee1bd43a3483790a220dc346473f8e7e01aa3a9c84b0ea51d1e2b08db089f71d1c27d82e0a70b276c1c28a00a70701ac0589381a6fe1cea3cbc8470f2d20e642388390d194dfe4258746a6fb05ac078808a90df0e1c1c2886ea6f703cc0455379816e0a4a9bbc7690e751cfe39f811f104e1d5a3b5c83f0ed5263e4c5898f01154dd60b6808aa6e70be417b808aa6e30b949b7c64b0591135635d86fa899b133434a84d4a6cf4dac2ab86270932125c12f825b006149de1c9934e8fd349dc3f453618dc24d9a3efc8470fbd1f5e40087d6a68f03d404547ad8f6a1eb298bc2e30589238617182c8902320c440847cb87264baa2d7c30307220d9a285d33f15ed0df61be850b13b218ac391450b86fa2c342858acf0b5e213442e838704a21f2c1cc885b90b61e8c384880f8d0a0d9a3e5c37d268e2c323c2c6530e450df63c28af70f962b6c22e855f15de1c6c1be8acf0b5e2154427883110a21f543fc85710ada144457387210ab62c2431b843708de11540d991f68f970df4567878515ee184c308860f101e0e1c4ec862d0c562bfc58485770d72119c2d78855109e20c442888090f9620bc3fc88e10aa215642ad819315ce0f6422385910bfe078c32d82cf05192386248848b15de49c4573480f901e2af240ec7f90add203e1818391101e11ec248848b15de2b9c37086bb2501203e308860f0ab205c42d787cf86d21e4e93e884c8f0b0df456785af109a21743f487850a7116be37d87010d720e1c57f862d13b114e60bb853e86fb184c2d78af715b610ec29c871b08ba0df4470853f10a21fa4415885d0f92213437d87010d722bfc390862d1612276431b927504ea196a1bec6130c1e05c41be472fa626189a396c8510ff116be9b7880f0b5e2b6c22e860b0e5e1cb4584473783024d22396c50b161a14e42af8aef15b610dc3c987370f9e11442f983ef160a1b8c39647938a162c3456d84370f9220a442684490cb61c0413a89d9074a1cc60c0924c8e5b16f42db82090b7e195c414882b105e1cdc39687310f261f3c42787fd08aa1bec2b881af0cf219fc0d9834915791cbe2858b0d0a722b6c22e860b0abe2bbc315862913b22bfc21b85770d721bec426885310aa1cdc39787310f9e207440387cb08a217cc304844907de2c1413786e30b1e16fc2db480f8a162c3429c855f15de2b6c37c88e70b02160c3548b05080e0fc438d83810a9236b22d7d36f0a162c3429c855f15de2b6c37c88e711c64c5c52880bf26e2189c324864d16122c14230857907e21b7422b87d30e5e203c9b085aea6e314e447388e30a8e153c1bf53178df20ea43289316a6df142c5868adb0c6e1c8458453178c4e153c21f843d262e0e02979c84d25e321743e747eb8af24bca285cadb0c82142c3f5872d10be4bc29b6c6d70c761c1a98bc30b262d4dae30e86a70aad4d9e09c83488b570fc42d548e5a69a2392285c50b02e2060457b87850a7d48ee07380c68a17142c9a48a508a1748ec9b3850aa6d310ac045523ba4762bdc9b3c3a10c864c0c386523b8742190c47388e306fe1c3442d8737109a1bec35d855b15cd0dfe37c923906fe48ec185830d26394b4e969806aa4731be4312826704d2)) (q (ReplayFast.packedGroup 6 0x21543ea94bd1789536e1c8830302ee0dbc3038538a9b3098c96554d784a20e1c2d754d58fea1bc2a69c0bf0c8a0a9aa68c25905c60a4aa67c1a9035a408aa66c7af0eaa0472a65c143268204441bd54c98d621aec5f754c78e822132a62c6871031530e04480850a6952bea578b96a9831ac437d88550faa52f45d854bf8b7e16dc60a54bd817e19149d8468d8d1a137aa5dc1390dc24cee23e933aa9731ac437d54b782ee2084a5ac7ab0fe252ce21c8538a95f1ac437d88550faa2d8422e94aea963189414954a7a94e2e8a9b1c1390dc24d8aa57c43b017e191422a54ad86060da2a55c161028152a61cd839114d9529e21d8538a94b08ec10e54a38a7e1cbe21d8bc4830706140c183750e5d52863648133099d527e362949d883e0f9aa4dc6c507cd526624484cea92f4b8429f54898d920cc2a33c3b524a92c861339254962f519c58b8b2108de11749154b17a912156c58b546d80fe11e258bcb3f162e51b2a4ac30506612c5e59f946716a21ac458b54938dca1c7a58bc4390df64fb44268b371b2a1b9429f853902e22c5c1d29415a82a1c7aa48c3b50e3d523e82081af1e4152360ae813ca9170e9c38f54798c821c3c22e94792761522659586bb16a2146ca1b8b20a90f1d4c39c548583fa520e31685a4a90301fc29a547f874a518aa3ec6bb0df64b8491f547589a605ac2148532a8cf519ca3a8722a8f7097492a5479836615c2a3bc3050d5951d62af8b21166e2d44a39c6b128e3145ca1b546f8e5a15ba189c7d90fea20e425583130de151b65a9926d164151ae36786b128a5519ea338566a8d31ae437d546796a21ac459f871b164210ec237845d0df6213442b8d950e6614fc29c857102e22c5c0d681ab1e024d2499e94658146032aa31c25d25955186133945f84d24ce2a2ec26704d24ce4356545b83e20a3aa25c47f2895516635d8511289e15baa2bc3cb07c951561d19404a8a7494429d85ff28a31bec97d8706a8971aeca0092510a76217ca25544fa84e1fe2a26d23d0a76512e2ff8706a89316fc1f785b6a87709740c09322a65b16dc2dd860b0c9e4cb4a1d8216a88f122c2655445a5f61bf2a21c64f0b6d51060ec81fea87f06041bf543d8c5e189aa1dc1d50b3d1f3e1c287cea8730f1c20054378df611743f0d3e310ad1f3e3e786fc8d1b1f8434654358c9a1b8c21184310b6d50ce32686e30b7a16dc11e85faa863122426540c384ca030c164542f847a085aa16c8570df550ae3ed8840a853217ca13d3590df550963f8868ca84702840625421820e04f2a0fd35910855076087941b82be04f2a0cc25d2645505e12485f8903b500440e54158c364cf2a09c2c90596098410d54078eee1cea900d4070a7d410e881904303624802a08c30106d1503e05080caa81b1cec3bb82dea817170c974540983fa0cbaa03d2e10e0550161319254a80706c42b75401a6b213529ffc13b0eba1caa9fec6c50b394fee050923aa7f3028406353f781e611ca9fac2e905ce022a9f9c48b0aa14fc622e921a8fd31fa42b745f388ba17ca9f7c6b127db49449f053eb81d203229f4c7d50fdd4f9e0d58570a7cb13a429953e38e6615b29f0c48527bf10e429d53dd8faa4ec29edc23f040d4f6612385f4a79f10ec29d53c185e20bb404553b3821e04f29cec6b50a361bb29cbc4390a7d4d9e39d877705c14c162828503092a04f297bc4910aa14ba61ec858ca577145c37652a384a60dba949c2470bf149fe07380c8a4f7093c40c524b878e101291bc7250e55217628986ec90a31bdc9b3484b872a492a1b5c25106d5212602793ce908f15fc9d9484585a24c1241fc6f7246d20f602092ba8b571b742d5483b80aa49fa41ac39324f517ce31e85f2906315e49e0482f8c564e5a413c62b27390abe02982ae904b18e497b4821871e4ba240dc42d08e1202e0c592a2900b0ef4949458d8aee163208ec037023907a601c81e883cf00e40f343db80760f6a058c035016104ee024813a824300dc09040c1808e0302107c04b041d08460258210841b012c1064125806e04920f5c03903d5084e0258212824700dc091411f806e047a1fac04d07e90fde02683f687e701341f945ad8af216b2400c85110091d0642e87408fb7217440547bb90ba1f6a009c82700251ed641387ba8ee7209c3b9476d904e1db23a5c8270e951e2e413878a8e5320fc3944755907e1d523bdc7b50ef51f8640087e08ec720043b1481990622082403c831105d074e42381d28feb211c4224791908e1e423ecc8470fb11efe42388068f671ecc3df47e78f66206a3e3c7b30fcd1ee63d987c68f631fd440c478d8fea1ec23bbc7f50f191dd63fa87748edf1fd43b7472790961c9a3b8c84b0f711c9642487248ecb21243b8468d907a1a323a1c83b0d191d0641a868c8c13209430442578eee095a0e9c76503a501ae3a1806a8e771d0403547398e7601aa395c73900d5004e39580128e531ca400947278e4e004a9ebc3d90d7e112c056829503c616422c7c5770b1d16462bb8590a77b01549de53bb809e4eea9d5c58327554b9e02892e6a477013c91d538d8b024e329b8c25926e14c060299300856708e415952d7846e4b5a96dc05325b54cb62bf932ca5b300fc96c45b180aa16c29a0c05126814f563209310a59b1bdc96652cb8df24b2a95cc23725714a461249290842f) (q (ReplayFast.packedGroup 6 0xc7c25086f0ac1b1fd4416560b8dce16daa2bd45707ca0f1c281560988560fb23a0c2ff0e81581e21583e6ac0b4f3cb01c7f110ae1c023fdc7fb0ad958061288366abff075410b545f8d565774a2f9322abfb10f41f341bd873e06f2afdc1fd0c5a0a3aafcc801105557de2448532abeb173c2c655f39002210aaf8c63526061c1aaf7c309024e0cc2af6c12d278157ae14b829303e2097c01855e98916156ca5055e78d7a0e1437e54e58c5a5392a87c6f92a1d579608981110d59578e13082152bc3193c16255dfaba21caaaeec30b04ce4c8aaedc11d2bb30d54aebc7a10eb15756013802f07ce02e436281f30c5a167aae9c15f04760d82ae8c765041a0a6406255cf806a036c39555cd81ae00d402480fb0e7d572e1938134ab9310c42fb85a50bf218a42fb55c78d8e16923afc7b90ebd571602680492069570e326871e85bb1cec3bb82dcab47568c3b355c18bf256fe0428532ab7b12c435655bb81ea11e2adcc07f0a6556de0778476ab6b56bc08f55b38d1e1a7426755b1ab62146c28b8a0eab63285c2888a20ab5f1ecc3ad55ad82d614caad5c4110e7956a63088625051d569e1ae83c0aa670924a994357839e018403187750f421dbc10883570b8607a2ad2c4b309821ab23a1c8110e85568e3b2820eaaeb038caba55a18b2e0f9aacfc1150d59567607d811eab37076410155998b2e17ea3a6c06700ca01a40f3876f0eb21d34acbc11d001202c2ac7c06700ca002c007958eab2b13c409f55938ed656463a480b0ab1f02c4aa9811eab1b03f408f558b89fa1002ac4c4790bc60f9aac3c753023d5616033806903d20494ac1c76f0eb1560619e81cf042155fe04c80e3018d55f69308366aaf708fc101530ba6161beaabcc6c902660cc419a9577848208029b4c04326d155d604c80b8aae7124428355718d924ce4268556f81a6034485e556d81be03547574213844a084aab5c4191b8555a66d58d2f0b523732ab3c6bb0df95596a0f86feaac74f1c28355618d3e1aac283524b883e492aaafc1cf03cd55761428200aab7328c18d8d1caab31ae499a5555873e551e36d9508a9e71c34934857085470a8c39154e382ba0502a37c0e501913ad60da8eb4a7a31e4418f42a38546157c2a4855b0e3652fca79955510aa215c3ea873328de538c295954529964d2458b93d1204606b47dc54e397a22eacaa39436a8df15c4a37845d175551bea71954528dd555e11792d2a7a304e49e894bd17555556a7986faaaa71d2c3ab555184c60e02aa5d2d32a95553e3188626aa9b1b3c385554b8fca1492aa4d54517a2551e28d8c08aa8b145c2888beeaa87043c09f55418f761fdaa9fc2ff068954f612794d2aa77219442b870b0cf21beaa9cc45d16c154b6a9688e4aa6f1b3ca8455358d921ab2a96c7f30fe21eb4432952caa6710c42fd553183ca1b042c7552f873e4d3aa96c3990e1a1c2c300868506dd54ae1d09528a4b70e1492d55298c861c32a93c39504a649aaa92c39504a61fcc3d6926aaa470964149552184b20b22a8fc2cf03860f02a8ec17706d9546e0f2831caa3311fc29e55178ca20ea438f551587b21642a89c1fd066954460c8818d1e95543e18293c92595522609994888e6b19342de4609817e10dc15487350c1154363c4879d06b5542e35e86faa6a32a641cd950b0e3e1b945fb94cb26a1542e1bc8a990c364cf4a079355176150263639408aa131bec97d870aaa0f010401f832caa0b4f249915353873e4d4aa81c6e70d595406363859ca9ff10e437d8855109a1f546ca8bc70a7e52f40b89349155d14ee301853aa9fb05c4a7b54fba5c252e2a7cc0990061522e328948aa9ef49449cb54f58dbe1b5461654f38d7a1aec57254d987465362942c641250953c60fe832ca9df04e428984dea9db1af4a75d25111c953a60ad813ca9cf0c1499142a38546159aa72c1fd0b3d538ea6486faa9c31b9c2dc54df855206d41a454bf860a0deaa57c391173149ee9a6870a92d3191493d42a38e361c5c3898b170aba0a8c60d86d50d621bec42987970fbe1fd4a608a9912d22e0c1c88303295e2fdc09c851709c24d8437683ef0b5252faa57c30307221ac437d88570e66213493e88530f2e215498686d509122ec421b845d286e111c2b8850f07a6517457a834f070a0d140d48368a8bb1b2409984d092d31b544b5896929b24d24a028af5032205e40be86970d560c2c1a780310de21bbc28785bf09a20f841e38c0f0b6e170c60a436b84d24cf2151c71b0e2e1c4c151836a88a710e435894970df50dae1b586d50d621bec42a8853109a215c3ea879724fa365439994db087214fc29d8b610d1611742b881ad035606a49d88453069218f41f782090b7a2e421b5d45d155a2e5c21c8391060605dc1b5853914761fbc3f9825905c61f543d682c9178a0dbc05d860127615176a5b94ae85471c6c151945d0d621bec429884d10ae1e5c6ca87330daa10e429f853b02e21a2c9a4837b14f60c1422e8a4f0ae20d3c0d681a90689517655694d926922c240b886bd14134944a5142a38e361c4ca2e86d507360a64a5c885510a621343cb8d95087214fc29d81710d0e1a2c926837b267a0c1412682690196537456c8a09069e0e24994834305463bcaa6ec7d52979517637a89a31342537435786bd0d722c2461392cb060a15fca2e54dd8df6) (ReplayFast.packedGroup 6 0x51de37c9476af435064957979f82fa05e4989579d81ce2122bcdc437088d5e6628d86f10d06129abcbd3090cb556e621084028597020cadc42c38596186c16142a78c720a9abcac6510c9a29e2bc9c25905c6594c14957918aaa155c2488568af1f19441d38263077e0b222c8c855101216421f4c5830afe0fa2bc6c0e527f15e2e248855f0aa106f6a9781bd0ec62192bc4c2eb26dd5e1e1df8676906b094c41a57859e42489c227921eaf07191c2db559d828e5672bc0c6290b3d5dfe2e1835aaefb09b41025677acee177aacfc1172b3d5dee1e29748aef3105c9695777839e0832bbac42301155dce2139664aee31ee4035576f8ca611babb1c02d2ec55db638d8566aed703a4063576988560f92bb3c7a106b50a5e0b58534851b0a343098296aecb10c429a576389e21002ab8c025003e005c0159570ab4310acad0576189ae14aa3afc13b0ebe0fdabafc16b2e35561e01582168fc71494ac387e2aebb165c2fb575b82da0d82b8bc3f72e2e0f6abacc5b3084a100ababc42b07d15d562188532aea707fcb268202aea31094200574f8f820fdc26b8140ae9b0f1c20f83e4ae9710a42965749881a0fcaba3c24901155d162ad97438916155aba0c0e5018d5cfe2ad8562ae7b10b4b32573b820e04fa94dc24325355ce62458552ae6f10b429955ab809a56aab9ac017003e022ab99c1d9061d5cc600a801d01150ca619483230d59565e9bf9596ae5f054418b92a52baf575c092572d80fe020c29984890a695cae216964aae530f241f3529d885e4a72195c2490bed0c9609a832506561ab2b93c14f2b195c9604e809f0c4d5c8e276971eac8708dcb21473f806e1cfab90c03702a6106439f571f82c2550ab8ec4890a195c6e01e80eb01155c662168478ae2f1dc43e142ad855a0adc313571581fa0c6408e571380fe021c2385711810a021c2d985f8adbf089cb6f570f884a16cc9de559988565662b86c73b0f420d52b85c77504215c2608792e6ae0f088c0e781e8ae0b0924120859e820b040c08294250a8150e620f9438a50703d494157038562086401380c4ae0300ec20a92d2901b136c66248018b1e200440656ff98a215ac62956fd9b1e15ac6c456fb81424c4ab7cccd90ad6335ab77c61f2ddd5bde6ad856b1ab95bd6b5f8d071aa60c6c64656f381a231e2b78c4092b6e5ae2b77c2952af60a4ab76c65519e95bae64296e982a633dab73c67508dd5b962e38be0adc7064c0cc8cc6adc30c5c0a8811cadbf0ce41aa56dd885a56eab4ec5812dba0f64b4e56dd8b9e170c1ec8be8ad7715fc2c08afb15fe171c57e56b9ad72369c2098dc2a71f5aec9c78d1cadb70c6caaf56d98ce217c2b6bc157029e326ab6ac61f0b021614b69d2b104355b463ab811ead9f038cb5456cd808200f414a56cba5a61bacb64c79f06b55b1e06b96c5812202c2abdc57f0b0a55eab61c167097e14d2b60c0e101a631e2b4cc57f0b021bacb4c5697ad2e2c12b5fd6bf19220c5464356bf862e0c646854c899a4a0c5c64456bd9ae615ac6bb56bb845e08a468156b98836105c6ce5377839e4ddab59d6b30e715ade06b80df18a15ad639e87390e92565e3a99596ad671d4c09256b189920faab57cbcf17a55ab61939662ad57370c2b58dccad53026406242dd8caa0b72b53d6a71a9e089469a56a7846608a468f5675884659d2b52ccfd1b9336fc2b58dc8ad47326c2b58c98ad4305b42118534ad3f324c2528d86ad3b15fc2c08bef2d372f942e08beaad332c1457f96978b822c22b4acafd2d27170c58156638afe1614b3156919abe1bac6e2568f9ab635642228c44ad1b162c678568b809a012465b568981ba4d9a5e7c57f0b022f3c2e18bccad0f1a6c35385810b06100c284568599f25a0e6dc856b1b895a063038540acff15fc2c28243040559f667884a519ed59ee242853cacf315fc2c184bb07d1211e03b808101de03d442356778f621ceab3ac5810b0613a420242dd853a0b72b39c42707cd59c619e8ca6acb700fcb2d566f884e56dab36cd070b163562b35c21b058959a6a0382daaccf0cdc162566581de11c2b31c24104055986360858b0639597e6748ce3063232126d7cdaf1b92136c660565d84720862b2dc10901364c4ab2cc57f0b02021c04285f4acaf05fc0bd8030acab18d43678708a9cb1b1ca7256538c16184c164565183ba0c3ab27c3372c865936316859cab2b0584aca564b81e611c2b24c3c707d11f963da87e48a03579409e44f989f214043565647abca050ab22c23b04354b660ad92d8ac8707540ff514185424502b20c6bd0d72292ab1fc69f0d2e16741e3932c96430c2c590563d8b7a50bc2db563b8b4a090c2ce4185830a0daaafac6b32be93946728912d04e6460ab1cc675078158de0729422a6371aac98d56358c4a099c134883eac675354430563182724112b17c6e72a1d58b62c086e72a69207628d881caa6b1224a9a45ab8af216aab15c1bb1d6558a60ae813eac4f1aac2a2854d24720e02b12d2e10a81588e37d92e1279d588637d941f0dd94f9e230843b0c6e1bec42a884d10ae1f546ca873308aa4f9c29f561f8abe1c7ab0ec1391fa5586e0af8140ac331f6c426561790aa201c32b561580fe04f298dc559087e4c6ab09c4910a050dfe2a6837eac2310dc228560f81b20b6c058937f0f0d12863c887f51072)))) (q (q (ReplayFast.packedGroup 6 0x1376369851308fa1f7c3fa84dd28922172c6fc3872acd63762b195c2b1b74b84a8c58d981fa576ac6bc1a1034e026c0c3570384725c0ac6ac3952fc1634e0c3819cb1a3193431358cf8d2615fc95c832eb19b076435658cbaafe0b1ac64d57f05255826b0483ed084e19dac63c625087a10fcb668030b18b1b9435658c384a25fbabb4d8252ed16306248855f0ab162fe3128556b17b010401f8334b1771944b0fc6e52c3d62e61a583d90d6a1efc3ec951525d2078c375832d023612bac5bd0bb1ff606bc76c58b58d3e1c7abe6c6472f99527e373949eaf9b178cbe6859cb167190c38453458c964d12bf1c64b2fc562c62148534b15f1a5428658ad8dea19449a258ab830252fac54c4a110a5629e2f18676b14b0c14c4d58a39e0a40940d790e0b143109c1f647e98fd248fac4fd81d2c79627616781e30519626e1d494048e831b543a058998c9a16dac4bc42907d91f363e6979ab12b201c3fe5825808601042d25769b04a5da2c49d719085a5202c48c28d03360cb2c47c18104c6539ac46c1810345622eaba819c89f301549e384f90231622698e98878c3a1ab298ec30726396216a6986acb107181434483668e8b1c943a258818b7e0f4c2ce569fad3e363ac3fc437103161f63228818abeb1bb424f95f4b0f7014c02a85bcb0f3022410c58758daa61d2c3bc439089161d617f84a0b0e7082c41245ad8c66171c36885acb0e34fe416456138dca584ac37c62d0b4161b62ff8448b0d703f408e44ad806e00ec256585d8af261729cdc02d005e4e6ac34c45f2f35619e21f843d29a600c40f8832eb0cb1244356485d8d6a2172c30c63730c12176369885cb0c7173c32b586188be195aafcd5f52bf2195ac2fc7a70a82180c41c58058b7260142de585d8dba20e2c2dc1370a1961662df94e4afef0c1cbfb58578c9a1b8c2dc5855821204d2c29d3f905991fce3f687f310721eb4302836e89431ad4250585188520f92bfbc25b2fed60ae2bf862d290a60acc24580db01a061ac27c041007a0a32c26d5c30be1612e10485b8aed3571cbb4859eb0935214bb494e4b08f00b40c35513ab3e061a8dbc6c72a2539168db84451c896116373938cb08703b405c5841831e0c9c146583f87921102c1ed01b307706bc77c5839a19a60debd59010a6af18dc9ab58358416603ac19c3a93063098c99e5635ac6a4c6c991555187525542c17d5f90cb160b6a0d813d025a0cc2c15c3c90c4d60a631c8658b04f069c07693c2b04b07d401858238b7e078c2cf5821883659dac0fc1670269607602a83ff0061606e11d82188fb71f6c4145819a7f20b0ac0bc161027d60562e38c24a6bb11fc2a04555a6ba18942aa523b858a48ec1665813a5924b9c2865811ac7617e42ce580f8da218cc2e385ad28561bbac06c0290935602e23f8836b013167c92985a4b00f58d498d8380a6231694b1d81fe88eb4c442428474b00b10942fd42a584a60c0c1058343054a1e663c08798a8b7096ca2d58038b7e1962c00d61b0282056c19857ff8d72163a98ec6ab06124c742ac4499aff6595c2a9855509325ff621f8030aff7125c21e8550a92f10e4a4b9468aff300c402a97d0879f00bc1e797d0afef07c40f057f5860a5062bf9c43d087e595c018812703415fc619695a9051a063c2ab57ef8dfa16be3c985aeafdb18ac12e828eafd75774a0c8200afd309242fd57e78b864e8abf2c64b04b20b9431582c5066e0a3abf1c2590c56189abefc6fd25f654ba9dbd26525f654aa900c439240120062e088012fbd1dee1c4824f05a249949db877b10b15116a228708afc3579c3c9925aafbf17049d1560186020e0cb0056e58b9e5b92a82c34f0daa1bba304c6450c1104162438104a93f1be4a8241838df2060a3f1c489293d0c960a987e282cb059419256d58c1a5b52aedc1512bb556262139588a9df1b84a7753c98df24f22971c43925c51f9620787e4ab9b0524ae655c984925722ae0c4312b810dfe2a2837e908b18e4422483d846e20f2be9c3032fa55f4632697d0af971b94be557dd82be0d82bdbc1512f6d4dee028937aae2b0544b8a56db84465b6ab81c0e72e055f6e0a7811e83a715f40e957c382c25f0aa80c2432a015ef612197bcafb305acb9b5571825655c2b9dc15b2e7556661219598afaf0924bad555f8446557a423c60d108d5bbe30696eeab970594ae545ab8c7a16aaac5c4212b15557611f955caadf0354ab7556d81c255b2418c6d710610abe11c82aeabff08dcaff5649883e5922b3cc4292cf1570e37195c2a90b1b1ca4257d588424ef296bc1d525ad16c620f85b0a573010495c57d384a20e4c1b357d18dc658f2bd5c1af1ddd534e18497aaa5bb4b74a6957cf85ca548abe6d74d0b6d1166154860708b15f2e32695c309fa16f29bac24526e95f261f3802901715f1e11f81feaf8b091c2fd47e5829a0f1426d83db0fca1492be1c4f3027d5d7636285a2aa0310acbae40c183fe5404100400d801a0302be0c265057e4f32bdfc0e927f15ef62cb8202af7718ac33b57b981ce508aac7d58f0e995ede18c8124af6b50cc2f8532f89764cbabd9c02307cd5ec607480c4af5f03bc05c5283848e4a0abd6c0a9014e189abc0c6c52f015eae1838030af5316641f357a7805e0802bd2c0e908e1527ead984cf099a527c28457a38872111a9bdc15d26f5) (q (ReplayFast.packedGroup 6 0xc0c28d9565095a160432695c307620e34c7d84d510aa214c3ea87970fea4e742df85b931320824aff83fd069204dc2838535010a059c10b832d03ba1ab4365974d0b4218b44e594bd136512b635a851b2aca5fc430186d506061df4afa84d510a61fd49ce86f10bb617642e383530abe1b94a45849131c20e4426a884d24fa214c3cb87d90abe1b9424e830331f6654461082530c7220840b898c1019611bc21a93290d0e15ec2be84ab095a03f408e87510eae1c94969809708d231da610c9bf149a515c54f477d8722180cbf8855f0d6a146cab286e5291630845818a4f0c7e1df2610c30331f6180cbf8855f0dca522c35a849d0daa502cca38c21041618fc12983030df62154429884d0f021e5c93e94de984328d4c898c20b28f1ad436a9469328e214aa05c49d154e2704a05991315411df65278ad91606094c3be582587b265fabf8d7f10d6a146ccaa9565286e2b72bf8c7233302180c24886b5093a0f7cc8d87230c521b1c35a99550daa1bec42a8853261a1fd49ce85bf0b3a0f4ccbf8a0c87bf612401186290d8e60941799849290a53940fe83df0bde655cbf859818a361ad4caa99852aca6602cc2c51b0d6a655436a86fb10a6651c5de59838bc61682cc0cb0115ba51a41ec95f390aa4c34cbf540b8b86502caf9939ca903020ca4047cd886e1f32cbfc45d2f352ef6a1b8bbcb2fb07ccad4597b8ff215b2cbcc6330cad36461c78a528c07364439086028efb082c22e877cb0eb10dc40f4a058c9a16e4c4c820907de0aa43c1c4570fae1e0a301c6030d6a1b54181851b2aca61d4afa86fb10a61fd49ce85bf1409537ea6f8820940b1bec42b87330ada11845d78ad529ca646c50258758d6a146c30195ecad0351a4b0c97e6abdb50dc5d8477d817e15b4154877d0fed50aea15939caa071bd437286ad0a1a4b248ecc1610a01364628d99551b22180c35a86d52aca2be435a849d0aba1bec42987f5328e4e7460985bf0c521b1ca7295030b3e16745158c19251e5d341c391d8aacb1b541a783852aca1bc26c8d9550c065a042bb8c1312ee25d435a86d50df6214c42687f524fa3644a6b9875145657b457c4d918d6a1bec426927d32aa15dc60983630722535cc3a8d9114562be4c8283aaad030c0c35a86d532aa180c60e86fb10a620e43fa8855261a57d46099681093e61a45da5681b2aa1b5437886ed069e16fc57c94e514562ed4128863730fd4e661c89680a6bb0c0c9cc460388fe1ad436a83030df6214c42688391b2a180c0bb935cb2ef094c1b358638c6e1184c315975a7121beacb9c2e52f7565c628b8bcab2df16fcbff54f1826653c2cb6c25b042d65ae1e383e6b2d31b14b26596788b619dacb2c4670cb5658e21383e4b2c31c14391595f84ea583acaec64130fd64f609994e503fa5214196842b06ba0d7c9e0993cac231174b0858a78c8e629acadd44f0ad96566a138842b2af0d7cc9e59478fea651acaac6b107261b54a8459538ab65ce2ca8c04b00920d22ca7c139139d6536356959f061d652e1f384d2abdb53940fe94850b7e10ac377834b065a57b4c4859498c86094c40c59478a3662e437855058d6e5412ca2c2511031491e21c9246b2870f4c28784cab283119c2b6593f8852134ac9ec08b06c202dc0fe828cb2770f4c269458f8d66163ac9cc259051d64de28b856cb26b096432582e5058964ce28386e70b6164c62d884d0b25f521c09055a3839e568c0f4592d8e66495a3e5c3930dfa1f2ca22592b84b20b1ac94c6e70c9e16e2c93c08100fe0d82c92c61b2c79648e13f82870c4d4e8e084981e8e8715e43a193a2b24317a4373864707fa16da41ac643106954f6168953caa7f0d3ca9f57698c521b1cbb458f7ae9a5f423e5c84d0c0249f43e548458b8e082c4225613b1ee584ac2fc54f030551262c09448ac17193cb0555038dce540ab40c30302ee1fccc2f9680b23f04440a1591d8f460d9ac8dc387318562460fe9890b233090497a59178c320b1ac8ac5bf0b75644ea7281fd30925214215802f092e0f1cbe8941725265fc6c4897f0b0eb1ad41a783852bce5fbc429860530e9515e24894e530925214215801b004600bc21e9457107d57d635a86fb298e215442988090fea57d2afcc5cf2bf1612e32686e3309564463c8831cb21f60742de48e18ca22382c86c42708ed4bbe2bc863f25dd18261cd85790c11602e03f82faa8af5d34c7b94568a834c7c23f85410c06602aa63c577298e51a29e8d3d110a5642e29a8508a68b1be4a2a86a92689642617997ecb20f0604c5f933cb20b0b8cc7e55038b3a5d34996485d84b22172a24c4912a05114621b86572892114229dc853109a20e46ca853ab2074d64381590184a663aac7fd28f058918261058608b1fb0964afd5681ad020dbaafac6b50b9e57d2c7dc251070e637c3c98366b1f30944c3f540b8d6a502ac7bd7090a1949ae10585ac9047181c301882324d563d641c88530df51fce1c8830302ee1fcac79c6cf26bd62063fa87d90d6a12bcc4086ecb1e30e8438458ef87325802401d27d100563b6b0f86192f1563ae3228437265161f621d987cb1d30bac16158e78c5a0cdac72c61b0525638e314859caffb5fecbfe8550b1c305fc21f8558b193190438353718c560a4a42ec2e3052655fca90484f85e618ac9b882593191144e1c38251109d) (ReplayFast.packedGroup 6 0x1b245c08be4950b137436386c917ca1abc34b8a8506f605c4c6d86fa950b0e94615892f8db6512a3c1c6db0f95137626e86c90d8e1e0c5f386af0d921374363892f150a2ca4422d429266d1e0e26e86c90d8e2ca44978a850d1e1c845f18b6b074a518c9658b211426186c1cd884517c258f41f78ba10c7202fca9e84610f052dae36484dd0d8e24bc5428b6b04a62ca41c7872117c618e434786af174202fc23086fb10aa1e043ea8811100e0aa422b926b30c208241f7991517c1212e6ca927d109524be36486c709ba2ca44978bd717262f9ccaa988f16d52e4e26e86c90d8e2ca4347892f17ae1abca45855f174251c45e6492f8d8e1374364892f17ce6554a6c8b6a925f1a5c36486c709ba24bc606884d1b2a2e4a606c6af0df52e4e29f843b174124be0b881772aa22daa26ec4dd0d9e24bc5c984d4925f24bc26a4b77846a146c2b6841b181924be35784dd0d9e146c42987f50de24e7411a87d9313a215c399884d247a2ddc36385a7103a1c1c2b681550c82037c20d85dd0fce24bc03556198c8663c2aa7c425177b090c2fd44dd8d8e13745de81d3163e146c3579436977b146c357961889bb137442684d489bb365428d8b77177a193436386af0d2e1a3c1d2837b02e21beca8c885310ae553c26e87330ada11845d7961f17516016aff81f730094b86a8c92e109a92e065ca933696ef2e043678b770d5e0e84a84589d806e00ec2574b8197022ef636386af17795b96367944a977b146c5de569b85320eaa606c56f0ada055406f970c97031b1c606969b06c62e02b4dcc0d03a6146c36386af17122d12606c51b0d8e1abca3e8c0d1712553cb0cd43716b9553e36387211722303a606c1f3181a51461d298aaa6bf0e94965861b0e3d2e46c55871b0d2e1a540c093230c4a15625bbc6c716ee2e4454f8aa526da2e56a00885e97232ddc5c886af0da21b1c5ca863b28a12e56a6c8a6a97231b1c5c84b93909a48f49af4b778d8e2ddc54f8b91968a074ca6c81f2971713b42954b778d5e146c5c486c716ed2e2636885c72c412dde5bb94d917031c845c581d3168d2dde3908aa08b5b16b4b0c86fa96db57fc1964b5f81ca031258ac43b314d2b2e1cc839f163129ae5a581d3171d27ee5f18bef0b862fa2489d6e52d35244654398a516dd09be137844a83e707cc5b684d5109a3654488923f170124460f98b6d09aa215c399891116ee62645af491183e62db426a88570e66213491e88550faa2d7ca5e947914d62e543e6c3a7317507ce0f98b930d1e52e442a87d531ea2e543e6948b14d652f45af47cd97261abc58a8b810abe2ddca388b5e83e72c545c0855b091624444899957172266244fd81f304b6093431282590aae29acb2b863908ce1f3426584d30a1e04cc2b68acb0ff21af4a1347cd87a60f845c485770f9a2d7a0f9d957172266244fd8b9308ce2c545c0855b0dee244ca5c8855330a661c4048807026604a40c796ef313a2e243168295052607cc16798c72a9e196ac4ec5cf2ffe627432e5989b2ae2e442338b151702156ccc48acb02666614a5c8b92b313156c1c4846f23b5661e42b873310aa4c342458557086a15b4ca18446b30b215c399848b099e143c2b6598185e64dc2cabcb930e422e54c7ac6cf2972213491e98c916bd2c56c7a8b1517296546a06823104661bba928c4cb032e134258ad3032a5e2c52341c6830cf249449ef5947a6066506a9d870b0fe21a0c9ef58f5972653ec9ef867d0e4263d2c9cc6bd27cd64be3968570aa275eb4a895913aaa65672a16d57f281e068a472c8e524f61fc433c942cb223043cc7dc0a1030d63d65c893e716bd633e3908566ae8f10bcba358a78c8211d2c4cc45d24e161b636c935eafe31184cad56c7a6b251a2afac6cf0e0d577e362859eab4708e40ed82ab042d4dde1119376aacb10a4021804f01ce4dd2a8ac30d070153be0a980fd325d50969f084852849537e932838903ca6444429545781b65c82a24c1330d925252a05c5c730c14e66c368656a7035ffc9c49468a6534e04b6352e981f61cfa63bc25905ca57ea610c4391031300e11195a295fb1aa4c674af18c52629a576c6f728911afe35f951492cb1afc97449638862505a3bec04b2bbd0c4e35b831289030d74240460585c664e2301c14f0e7d12b630982cc894f11fc9cc44838dc66262240c24306590f7e38d904086a70ec419741d383a6146c256872106a611f435a86fb286e215c5d5873332810dbe0ed821e86a71b5428d86b50efa1bec42987df0606531c3ec84ab29de1b5435a86fb10a61fd437686f10236215c399956503a612b424e87210a560d4c576846708de36d21a9c5bf06960cb46ba838706a65394ca08a1e86a716fc2bc8bfd0c9a1b8c2dc95ff074e0e446c643518b8e170c57e41d3b2aa12b41a8847d12c625943018481090611ec39186b5093a1b54181851b2aca2bc437d885510a621343bc87f524fa1bc43768353317216fc601862907be1b1c511859f310209441c398fb03c604741b6833904fa1d4404881d30e490d4639186530d6a1b5418194c70a3655943be86050af21bec429884d0fb21fd493e84ab094e1bc4376841706a217743d883530eb2047407e836e8efb1b5435a830331e90dbe1c8836e8c0711fc23e8bfa895b5fc439097f10c06157c372948b09221bdc35a849d0daa))) (q (ReplayFast.packedGroup 6 0x1b242c7825717222e743908b6e973b1b242c78b91230a1b242538b91173a22a454382530c8a02fc4884b9d9722163c36492bb173a1c845ed52bb9722163c36491858e422e8a5cec4471722163c36486af0d1e522c390855f28e22f425c8c4a704ae111c36486af0b9e2e442538b9d02ee525a5cec447094e173c36486af173a2e7c5bbcb7730c12e7695d858f230a194422384a70b9e1b2435786fb10aa201cc308b9d074e587a95dc447094e173c35785d727ae210a951c1772a3a1a2c29e5185894e111c8c2986327ae20aa8c2c447094e173c3648a732972119c31c961697232ddcc308b5696ef509c4154543890a05dc2a14a038f264e7a414c577320220a4c3149118aee61d49d8476182ee10ec0df8761263e497c2a1868b2545095e12b8b910b1d095e8c288a90b1e62941b186c90d5e0e949659463049a095c48893e714e5095e25385770d921abc12b86fb16ee215212bc6c90d5e095c9f38a0284af111c25386af04ad4616454858f314a111c25386c90d5e2f6c54183a528c6095c50848a98e42163a32ecb73070e28622c7c6c911525e642c7845d174d175e36992ba8b1f1abc36488a92f321bec42a930d0b1e49d45d3458f894e1b2445497990bae1abc37d88551012111c2c7865d273263acc4791810cde4612c47c0ad03c609dcc4758eb8d92197445497990bae111c25386af0df62154404858f0ce219d417991df04ee28629ccc0ad088e175c25386af0d9222a4bcc86fb10aa20242c781e3059e63aa32ec4a70d9222a4bcc85d7088e1abc5f886fb08ce2154404930d100e163c32e939903c60b3c05698eb84e6623e1468a18b0ff074c1c389eeac7b191cb1e57cf8c565f3ac12c1c5038e5c32bccc4a70bae1b1a9c6c32d12cb075c13546c7b22a25922ebc447094e173c45485d70d922fc426a8855261a60945e345d791521b2425386c728fa10e42bb946910aa21346ca938d0a7e05c40bb8b732fea539c50c82630bad4e3636488a90d8e2f0ea3e8ba68d8f129c22385c311521b243638bed09aa21549869825178544560e98b4292d3074c59246c78d1e16fc9c684a71152111c36386c92f322f7ca5c8855261a2e9c22e997f24ea162c4b4862b0cd219ac50c92b9222a09d48944969894e1b244548447297221549868ba724ea02b442685770d5e25a4179987f052525a65d38437143225a4545988f165e646c5b944e182721382c3fc24d04b263ac5455799888e507e25384d510a61abc3fa83d90fb262e4bcc45d792d22a2a225d41f248509be3908b1684af173c31c82d12615074698688090aee0f6421b987f12ca1afc22581d104de175c04981e70ed6095ac8ad38909a963d613e80d904f151366ca944cb1e309a4c2181a2b17f19043218a66b13b0604c5f94e697c30b6416b970c96ef61f45d148a997c222a422386cf094e1b2435794692a1221341d0923d3192536453948a9afde2f84223851b0d9e0c44357869709aa512ca84944f10a60e341d087d90fea62aca02989d273a1bc44548b76b1b7480c0d98f22afdf2e54a974be1888e2f84aa8d5192a5d2f862238be12a33217c9ebd35929712f8622386cf0e1663241cc8b0e888f2f842539551088e4e7c4268d950d921abcbef9519088e5fbc25393d7273d5466c47826329ce05c4596951916815fbe2539551088e4e7c606c84d101f49f491e880e97c3111caa884a7273e213491e927d0d9254ac54498db14de203e1cc880e888f111caa88c0d09aa213491e8be12fde0e64386870f0c8629f2bf7c4d527af213491e93d6888f303426a884d247a2f8422393d7aaa254bc58c4447870e303426a884d247a111caa8952f13d9111e22384a709aa215498688090d261a4431597e304b210d49eb4c0d97c2554425384470d921a4c3488b71070e285c31582f3181a21544268809261a48f4c788a890c965f8c12c84352b520a4c0f180ad2ffe5fbc22458f18c860e5c3864be1aaa2129c364836331b62f84544952b2d8f5b1c42f58dbaaa21354426923d29b254aca978a62aaa3554425386c917e6636c42a930d304a2f22c6dd5510d9213545f958c7870e1f2ac53ca63072629ba137c60704dd616e1279244901f1c343858601101d5fbe2df9966aaa31c84223554190c654aa998d33106920fbcc2d553d8e6615c22ffc3d90bfe135299dd26d17894c3e12782a785a20a9a938c47f2c452f86a6c8b70979b157ca454ba1870e5fba542c46109aa1cb4938468d860604e4370868c8f4b04e43d24447888e1b245d284370d922fbc22f8637094e2a1454480bf08aa5b1c3e84a858d922fbc25386af053253645b8843708be18dc2bb86fb10aa4c34403987f31f211249ab98610126174cb0745ffa61e61a2223ca8509aa2154404930d100e129c1ec84670d7e6094226844703c602b42ff865b059e09cc1468a0a950b2a1442a930d094e60945e24a85a8d2129a26ec5c132f1129e26e86c7169213743638ba118222a145c686af0d922f9425384dd0d8e1abc36d8c2b0e422eec9f38c2697431b1c26e8a85171a2e8461586db0d922f941c984d5109a48f4384864117752e8636384dd0d922f945d08aa30ca20e9cb0f872118022eec613846102721b84938954126752e8626e86c70d922f945dd8b9389aa2daea6e8854950b1b1c26e8a8518222daca288c2a96d7137436394d91546) (q (ReplayFast.packedGroup 6 0x6676123885ab33715fc2c294a2b333339c1388ceca70b66649c252ed8c3e1834976599987120e1c56859978afe16041249996af43185430e86a90c1a2b4447797a113b5665e21585f6b32b15fc2c183eaaf3f22e445e979eb3274e4c44b5991987a339c1398ce2b31f226444b979eb31b0a4c100444b88961bbacc5cca518c206bc66359898862216acb0c60d0c3e0a3ccb08d4eb30f020c040885ab30b5bd41c481951a1634ec1398c48b2f7352468b827318a965d611682311a09659e1e984d0b2c31a4c354832f1ac634746c2831504e2276acabc43b0a7d642e11880dd05c164062c0858309e21012c47cd030b1634a2c3ec5490acd53a626194e8b02b0e249c8581397da170c5f957abaf3e4c8ab46d68d19c55dd60ca818927895d8eb5e8cecadf7347418a8d84addb1aa475d861f0afe18342c28693065e57bca539313016a0a4aafac57f0b0257d2b09c3012c0209440d6836cac0b1aa43498330a6d716142c1936aac0718e43198aaaabeb2c042e08b06aa8b65d42c6550f86020e1418e54f59916129469f54c98b0253229b5d65726d553a621483e8a99353242e785c1185d53262bf8581302a30aaa51c23f04014f7668096ed19cd4d5668b858b1b414cee353857f0b061a4c21484cf07d54ca66788c4d19a6035c0a79328a6630a4c94dd5ef016a4c4a92dcd111b66162c6cd5223821e5bea8f8c317063244aa6c6c42f10b530c65868b010b862c1a616c257317a543a613c42d0a691fa628d87e89837146c3784c09a7a21c0a5f7c48528d52f1635885c72c2e1bea5cbd22b1e46113c9114b898d622e225a8c6e509221f5a584c07100ea14cc29a86e509121f5a556c45d147765ec504d31f26b24d0c9ef49a38c8257d24d0c64d0dc661ea488c1af21e6113c87d481380824a6a3f5c4232ec656523ebc05100aa14323d5c937126a00c23d4c2ff069e12823d3c69f30251e9619e82108f33041ca74476380aa5dd2397c13d32151a360728459b24e0f02203c39f0742298a0dfc9a10e5e306c4d181bf311d0aa60df8b970e5e306c4d189a105520a8ca1f42a9837e2e5c3978c1b134626840c09634838308c4b4441bf8e461cbc60d8bc5037e2ab432883a72c3e2d445e2872f18360e440e0855b08de11748fb41c1872230245f7852b2a8a532423e8d8d0d1906fe1298645037e1c6c23794bd086e11743e88dbd248906fe5a8838f0606191412981bf02e21cbc60d81c11812101c3898717017e2824a6b925b14762c2422c8c2d055208242de9439290a244461342a9a6c21e64154445984161f5a203cc0916a20a64ae18c2d07e2082c8f89161080e00bc10f41c1b1821864b0f41bf8e5e306c3f58aad04a606fc2af8c09178a0e5422c41bf90261fac61881c118122f143b18c2d07e2204c3f581be8ec72f140e08c090fd62ab412995c3071a116605f8b5106061e920e0c7eb155a2f1432288130e5e306c3728b5106060e3c41087a90f4e20443cb93312b864cec1f781bf955a2d4441087ab0ec61ea43ea8781071e2f14a0780bf08b206fc1d881c1067a5eaa99dc6e50922584a998c72f1836124461694f504164cc2618cbc5155a503c1ca93549027204c3f58aad0e5e306c2af871b178a0e5405f8e9d27d6032484180e5059641442b590848fd730c43f58813978a11bc22e90908fd72f1438d8c3116a211bc1c8845d21051f5e31e87eb10261f5c9d84c3196a21cbc60d8c310abe30242a4871b072204e49a0902498632f145a8839108de11741d391f894134f743d4474f82be550a397c74f16124cec51d8c310d7a1cbc1c28b9704ba0e9499e817114111cbea518b9704ba0e9499e81710e5e580c29f54a38d7a05dc900533b8e9e2c24932884d24fa36541c4933b172e0944951533ba6762ab4932884d1b2a528c9a4533ba4ca21541c4824f178a5814343987c8e9f268c4d0874f26762e5c1829901186164560b892e0b2030e941bd817132024b845f75901860a0e941bd817902fa2c8401892cb0c3e184c12b8133289255e4a30927306ba0f84a3b92990182517437295c0a6771d3c51d933b07222d4299dc38704a21c044268d9524fa0d9c34593cf17891d3e3a781712fea05dc5cb4c31a67630c23a7c74f28fa2fba3a7c9a3134264f4a4b8c26801b01ac39e87b90e9e00341fa58eb870e09441cb86430e11623ea1f8b9686d70314a11836ab11306ac78354a382e20604a518c1ab10f4ccc97c8830b10b1084202587586021af4c8e47eb8dba1faac32c2570dee187421f9884aafb1bdcc438558a713095c37b84910abe1b94c4498c0a64b15dc992939e8f471e8c1b6485b8b0215fc2fb46bf89aa4e2435f470990b61c2433f957c8e131c2433c885aaf33194ccb0562f8cfe0db298bc259262d54761248360a94f090c10054638616099c1c0542b9de643440d790149ff33fe40d78ed69dcb3b940d79006a83f0f84269435384ae0d4a3f5c63d0fd5492631d9248a62f194498b5399813600c295dc6f730c9461628d851118153aee12b8041007e0cca5cec257060a62f4b1747938b7a553c2dc44478f2665da12bc447283e095a5c8cebb03763f3a394c7550e52016c08e48a98daa170ca1597e688b3191405f84588d9308ac16d87890ed61cf42c7c00503cd129e025937684af163c5c88257094e1b244548b6f28d221346ca94a68b1f) (ReplayFast.packedGroup 6 0x17542c08b4f17ce299431f857f16960b3c19386a90d26170432c882d10561efc9ac97ff273e078c1978a6a97cf280c19386a90d260b8c4f7999b0baa0cbc5358b078afe2d2c19386a90d260cbc5f34a038b022d3c2bf8b4b16aa170c5018b071a9e04841c686150c3e0b1469a829b14c9280e9478a0296035bf467741218afe04842c08b5516025b64583cb07140715fc5a583270c3e1aa4306869314052f9e9c88abe960f240c19396ed2cfd2c062c08121169e15fc5a585c3160e078c9c04a03851e0cbc4f79815157d26be2c085850472086a4d5c9ab19d1266675d88ea931b04940268411290d23a665381b518c522a601f85850b06028408480308b9b0244b0745c584a264721a6c5810b0a08f410d41218b9a26344cc8d67064e354c4548121069a4b7cbd5434d864e0d346a988a911d65eaa1a6c6a91aa61604349832f06624a3c4d74121864e1aa43498a03196604843cc833082430ed469d812101a60364637957f189104861938d53069a280c65983b51a7608c42bf8b010d722b44090878931860b6a090c3271aa60ed469d82310f3232440a888ed11d215fc3ce87550b8a1cf41ad8d850812074c42d8121010a03e409e45c591d22c042e2873c94070d341938d530d5215fc2c085850d26012419e814b1a4a086c10f82bd251a4a3c110823d18de34ec1978d8501a623a458095f50b8a50321a6c3271aa622a42c08585069a280c692821b043e0af4946928f010a31bc69d8d0b2dea508465981b5199e596c6248273011e583a501c3271aa60c442bf8585067a32cc501813d010a056c10196be94070c441938d530afe16042c28583020e5afcb3f82031b0a02242d484031add22a602880531151266650185cd0c2a187c3068581185e5bbc5f382e313320a3a5f3c61f0d52294c1c28be714e130be30f86a9270a51545f3d79f26452c1e1938d99076a6582501c98d0b9a0c9c3548693065e280c557c5850afe1a4c19386a9065e2c1c1008089294e666c5f385810d260c9c354832f251e0cc475d86150c3e160cbd595ef14e24c4c16382c501421e642018aaf184a06a41db99aa984b32ac66285a9196d2f9e19386930d520cbc58381e3066215fc1c38a3302661afc50c4b078d260c9c354832f03c6187c306899d14720a4a557ccc9194a0cf46654a398d523aec349929a933b15fc2c082cf05c60bcc5528aaf336e580c4ce4a038b024a3c30a861f0afe1614039804f117a080417182c6935759c4672499db05e5ffa4c6c5810b9a2aac19386a90d2626346a9899d13560cc457e89af8f3222a24d5c581147215fc6128585040a4e44583499d8b02185430f860d05c60a3c1498999a51e632a4c6c5810d5251540f9899b133e0c9c30f860d0d260e1c1c28a39160e0b8c998498983ca341a2e6c5cd0b02161414c821f0afe26241058d27076a26345c79681173526366928d1f0c3e1aa49918999131a310413a998e931b34941938d210d5215fc2c28693131a063c198820513b609c468149998d52187c99183271a42183413696cd05262634354861f26460c9c34997a1031e52524c6c18f191126262e68581133e266cbd581f2915332cc19e8d248bab187c35494668b9b17341b185810b0a0a6410f820b0ba917362e683030b02161414c821f0afe3094bf08b07131a22a45019976915316044c488a903a630ba4c6c581133e0c9c69a8d27076a5bb24c4c3270b020e1469e45d58756349a2e6c5810b0a0a6410f83270afe53245f38d211a4e08d41da83b71a3e339469280dd02aa17542e689ab185626bc2e299b48b9b170c2e68989131a66d22ead4c90afe16044cc899d184a30bc2ea99b5870e4d9a5f3c299064e160410599b503a62f9cbf08d3d960e04ccb024327b34a0ec4cdf99b9064e0e3c69e8d26864f0c9c30a83bb0c3e66941d882c50afe16045558aa53377170c55859b9864e1aa430f83b124aa15fc2c08b8f03e6170c5cd4d3db37e1aa430f83b124aa18541dd99a5058a1604cdd99bd1ace0ec42c086150776187ccd282c50d524954cdd99bf337a34f414e8c71041666e4306838714725b3c14959bf864e15fc2c08b4b169e170c5aa59bd871e66e2cddc3270c2a0eec30f99a507620b142bf858115562a942e199b4b37307cc1058a70864f1aa430f83b124aa18541dd99a5058a0c9c69a8d851a9e366414d8a7114ca0d941a08ce1283a3312cdbc57f0b022aac55785c1154966d66178b5504162ac2cd7d9af1b5166aecd58cf2aad755ac20e841b1b6d55aeab58dccb36710442078dccb36315fc2c19672b35f370c2d48d2cb35b15fc2c1855b07d566ae67285a91a01164635c859128d166a620b841d1b3d669e68797071a5166962c085852c89668e2c085830805668613a82771a09604e6268c53094a30da5f3c57f0b02604c5f359979206267c10588bcacfb59f4642587fad1a3402a7ad4f51a8d5eae30f86a92f5536466c88ad094d72afc1c28b1a91532fb41058b2e864f16042c28249043616fc30a861f0d5215fc2f885f71b1a665c043843106c20eec1de83b124aa0b1445483272ec6580497681e3270230ac5358be6ac0328fc500987f14310c9e353857f0b021a4c268832725da5802454c6a728ba15fc2c09763070e2c6c5c78a7103e62e6c4548b72ac0328fc5198a39138a5a044f74803aa62200cb00599f8862))))) (q (q (q (ReplayFast.packedGroup 6 0x38406f8d3f077e33c2617c74d1b3a1db46178cb781c2035465b8d3f18e634a4659c23919570ac49954c2f8e9a36743ce83af1ab2054401b86150c1a4b4c026804b008e366c6948c73185e022421184252656367c6d382b10dd634fc33b8655055130be01b874d1b3a1e741d78d5902a24b4c02699a31b351e762048419081a30bc6cf474d875e32ac3a68cd301fa0ebc6ac879d02a200dc2c18c89023a1d5c3c58cb319e2349c69f80dd035206ac6d18cb518e6562c9f580e9018e366c14c8025009a0b7c09e92e725a6194cb2c99b29a4f0ebc08d8afd0e9a334c07e8d5902a2322408e87590f421d5c3b6879d0b020d6c55789af1b4e669c33a8ccf8b9e5a4a659c3bf1a7e333c687874d19a603f41d78d5902a2322408e87590f421d5c3b6879d1966349c1388d6a9a4f15fc2c089d313aa557c6938d29069a369a659cccf1965349e1d78d5902a25dfa667c74d19a603f41d78d5902a2322408e87590f42046c2bf8afd066e34fc69492a506720edc6c34ccb812203640584c89875e211c6ac474d8e9a349c678474d8e9a0344665474d875e35643ce874d108f0c5c6b5479d8afe160411082350462369c69f8673085e17d23a6cc891b0e1e743a48789108e0ed41d7811b0d521a4c1998d0f1ab2054469f8cb30e9a31340c98da08e9b00dc13980b12b2e21c4005874d0e7132ce30f860d051d211e1d7811b0afe161457e8d3f1966081419b826d108e34a416d8299053a508c6394cb3875e32ae08d96048f3b0ebc6ac81510f3a1d541ad811d024a146c07d8d9f2e1232d21d7ccab19660ebc67883b11b0e32260d98cca875f322469f8cb319560ebc9bf818b1ad6313413a80d90162023c665d7bf18e5322665983af0ea615fc2c28c89189a00f404d955d1a1e35ac18d818b19e2053c08e80f901f64c4c0288cb499130ebc9bf8c89199631cc04780b104da666c69e8d0e9997322466783af1996343c1dc8cf1029e565c69ec2771ad5322606b8c88999f0c44b318cce99930ad4a114cb39a7a33c41d7937f19a632cc6268cc9077234fa664c0d919925b1269eccd3029e3aea659ccd3196634f469f8d531d7735ac07e83af0ea60474188831b2cc6343a6a9c169195603bc01e83af0ed2054c0a38d9f196a10b4953937b1a5209046878d6b04e25b6a69eccab007a03f41d78753048a34f408e8153028e367c65a842d26f534f62c2857f2aba333e687831b1ad532ce6788cd32afe06ac6394cab875e1da401b99a51a52012c65b8cb31a7e089469e8cf1029e333c14c829d18e65b3c6a98d3d334a34a46598d3f044a012c6558037189a33249944d53996634fccd28d29006e012c1d78769196e089469e8cf1029e333c14e8c730532503a667cd9d199e32aca064d3d996634fc1d78769334a34a465b937f1a7a31340cc8da09a7b3324b628cd31a4f06346d04cc98afe161413682732aee343a659c3af0ed266946948cb726fe32cc6398d27189a023c058826d333633246874d278b0a15fcaae8d0f334a34a41d787690ea635ac18d96db04da610c04d8cd301fa04740a78c8899670ebc3b499a51a5232dc6658cb29a4b0c6c08e4ccb809e09141d7937f0afe1614020966304025574188826d189a565cb62814719a6488c65a4cb3875e1da4cd28d291a1e32cc6268cc99ad609dcb6d4cb3aaea32cc6b54cb79b3a15fc2c280e101aa036c69f8c73189a5574aba8d6b1a1e32ce13696da9957102465543afb34a0eba644c3b919e10ebe69483af196a051c65b804b006e322404180cd0e7232ac07480f3196532ae2bf8581199532261d78cb50c2a187c1dd8c8918e632ac6c382c5036e508c6694c89837632ac6c343af9992361c1d783ad1a7d0ebe6648d87191203741d74c899a5208946648d871a52012c01b857f0b02349439c840919120cac6d34d25829e0ebe1d78cf099970cacb5c4cc99a5233246948787077634fc1128ccb1b3a038416f8ccf8afe160432986550be2369a665cd29077634fc112804b006e16049488da71912333c39c80dd1995333e0a78ccb877a33c2664c29b077634fa662c431065532de11282291a7e2abc6d34cab99560ebc659cc73035e33c2655c3af19e206a49fc8cd2994b012c114873899131024cd48411185f64046cd4afd8d521a4c198957a955f15fc2c096d8954b1024cce96b89407089c19e820c933b5bec6b1498981a2037463448e9807e5dd2416c5c30b820aa2193c8e9035206ac62f4121824220b45018327071a187c3068391073629c44ce898905c60a3a4c4c121064e280c416839115a226241a78b9a940704841c6861f0d5249524cec6150c3e1604947957b05890c9e57e85810b0a087c090882d064e0ce419d8cab00a226745558aaf1a492676416839b02410c9e61781e30c3e04841c692cb0b02161457e821f064e20b469099bd14062674ccd4a0395fa15fc2c0861f02420e34965882d0b0a087c1938d21337a2a945558c893376280a644c58115fa161410f83271a42665cb764c2f864e1aa4349832e95fb04841c683270c2a187c35485810d262bf4162928f065d2f9e139960e95fb04841c6832705c62bf2583c65926121bf24c4ca010afe2e3c1938585040a26245684afd8c2a187c354869315fa0cbcccd82c49407358c19c8d34905b280c2ea8b1b105a2d4c17989ef33360e1c583482d9406) (ReplayFast.packedGroup 6 0x1854354832f19e2109c04582211a7e1c7c33987229a7f633c23b4cf18c2a183433b8b031ba9333e11895da996f0394a748c6f818e317604c80a103492ffe2e18bfe93a7101416e99b1195618542bf860d0b0a06640cb92b701120efc1de96050cee080cb7a8b031a9e316c6b18d851a3a09d44e98ca296071604b5d8ccf160502ae655840501560b746ac8cf12cf266c463d8c5d19061854354860d0d260efc1de8c6f066219dc63583172d3132ae69482dc880b0b74055840518c5274e30f86a90afe183434981e306320ccc1488cb713a510162bf85832c0e66c42028cf90efb15fc2c196b0880b340467a841b190a32ac61e80db1b3610140a8815319d2559467b4405880a338c6598ce5039e012c680822f0072010c2bf85830e721d4c3be8cc71a7e56323beccb319ca039c02780a12446329c3be8341199233ba6cdccf5195630f406d8c851a02106c2028ce3045e00e402780430c2a187c30693dd0cee6644148888f1b36488c653857f0b0634fc69e4d9b911e30f46428cc72d8a1d240cf873d2cf25ba2655cc850afe160c65581531b3e33da655c04f0b0616140218099006203e46428cf51a021014671822f195603846738cb319ca073c6cd811d0eae1db40f3826d2ae9366e1dd965e995732ac02785830b0a010c04c803101f232146808cf508361014671822f0afe35be1f5849d0e7d32ae2bf8583009a527467944059b36343c6cd8cab19d23404cd8857f0b0a53a42028cf70dd635bcaae81a29b3734046558ce9336215fc2c1967919ee1bac6b796b115f935be30a860d27ba19dc1544cab9a0266c467a841b0afe16142c182412cc65ab41008311190a00dc6d08cf702a6343c655955d07d60f9c673849d083e5b8c070823319e60134a774cab806e09b420d861f0c1a30f414980db2b2e32946558ce49a23092495f4b038b025a5cb5d4673818e032404682990e42159c62b8d1917ce352a055c2dd015619cc16e8d1107d2109c2c085b10b0615fcbab8d9d011202ec16e8d590c2a18341de97870c2a187c2bf85810b0a0efc1db96050592080cb7a96bb105a2c0c5828a4d08c218e4afc4d1185ba02ec6cd8d590d4e15fc2c186931b42133c0c6819907ce02241df8d11019e03546284d118b0a15fc306861f052608042c085b1043634442278cd71a5a35146b98c51012e35ae1128275053a583a688c047189e36ac64b8d2b1a2235ac6b780350832054c18d827726ed36862bf85831b3f10a41f34d9d9b86113c6d94d9bb3620b726c3c387274935de07d8c91867a576a339c5810b6233cc227867281570b742c080ab192216c46794c9185ba15fc2c196731921335618b812499230b7469480bb1ab232440cc8d0e96bb281c1c38b5c992302ec6698c971ad6035402380430afe160c627808f07ce343c03a8089085236ac0a9818d278a3354bd580f907d61274ac68c910eae09b43a580b09ad7160453bc5b11b5102ae16e80ab14ee19ca6acc19719e129de69499b107de185405d861f0b020edc6c48a77135e66bc69682cd054229e253bcd891b8602ec30a861f0afe18342c086771a8a0b2414f8a7714f2170453d4d538afe160c69fc49d07d534f60a392e8876706e41d98c4a87eb15fc2c083f48ce715fc2c1967319e90fd633993d881570b74cca80ab05ba0fbc694857f0b0216142c183e701120fd469e8bb687eb0b740558cf90992321424e96791a52340467b80d5008e0fd269ec21b33550fd60a98037081a1ae4a34859110a608bcb90806b0022040407f87b907ea6174ba44d298afe160cb0340ab81560b72693cdc509b632fa055c61d0176035402380430c3e1aa42bf860d0b0a160c3498d3d19e259e40c6819701564c8c1f583e700ea0224215803101f23244b778d3f0525324624e86a90afe16042c282012af232446938d152e42086c9c74d279a5235dc6c2822f2e41324661b8c91190e09dc693838513e134fe1dc83309a7b06640ca8d0e9a530c6c693cac1070e272a687c6a70afe160c34983eb07ce10a42674cf18afe160c1f583e700ea4cec474c12911d1334e2c085b0996f1ae4aa24cb582ba550a64ac051021e354a423c42332010b7616e8c950f32211a644c69b0d4e31ce02880550a11211e65a8da105ba32540cb884719e1313602794f8985f19d4add48a982ce5cda423c2dd192a06a40d78cd3080a31ca3cec10726251dce3b9879e8e9b19bc2f84405809e22a21d7c5810b06621216ec2dd075e356408d8231045a34fc57e8d0e85bb1d346ce83af1ab2054416e8cb501f6322408e8757080a1db465b440581f601246ce83af1ab2054401b85810b061d443ab875d25a61024b5c840d1b36101426b813b067a0d3469442dd8e9a36741d78d5902a200dc028879d185e1d5c693884718e6011c39c876905ba343c18c9715023a334c07c800f03ce354c69e8c4c9aa716142c1803d27310b763a68d9d1a4e1e741d7884718e6046c354869306620ebc08d8afd1a7e011c6ac8151006e15fc2c283372cfe08146948da704da0b72423cc2f0eae01441d78d5902a2354c68780412446334c07e88470239354e61787571aa634fc3a68d9d1a4e1e7402883af1ab2054401b83192e2a04746698003001e488c39c803d0ed2313413981e69aa701441d78d5902a2046c57e8d0f06325c5408e8cd301f2488c03c813c9a4f)) (q (ReplayFast.packedGroup 6 0x336a057c19900c231f2032c327198d018601e85850b063132007c1cf00220f4c353861f0c1a1a4c15780d9075a0fa419283af001e35046738cad1a8e136c9288d49032e53d414980af141d003e1f483ad064a0ebc15780cf039e033400883d30afe16041fa8767001e26bc1dc8ca718c633dc6808ce5335633cc1a084db19de2ff415a968d28465ab40ce400f8ece0abc06781cf001e32cc1dc8c62801f1d9c1f483f5075a0c941d781cf00c2019403180110ede0ee467b8ce5335633cc1e284db07ee1d7c3e2800f2e151dbe3b381cf0772329a3b3c3e907ea0eb419283af039e26bc3b383bf19d2160467b8d0133561bac5a64767935e0efc4d543258d361a9c192850887d30fa415743ad855e0eb41f4c0db039e33d406c83bf1a890eb6b9583ac876700441e9858b311e59b419e8ca8875b10b415780d9039e0334673867508ed0c962109686855f0abc6278c39039e30f41928c3b031a3152192c0cd036e06d46258c351956314406480e1056a310a157c2af18720eb461a832518a203846218cb3188230dc07d81cf187a018c1dc8afd188a5bd46484325839e30f41d68c35055e019461c8c3701f60fbc00883d30d361a9c34997a52e5610bcc098c5309a2142462d84db179e0c921d6cc55039e30f40698c43031a0ecc61d42af839e30f40cb8c54839f035c06881cf2d6e30d41578c392f7e32da157c0d7039e2624b5b83f518b6034461a8cb3188232ac62785a9075a013c91182ae875b00442bf8581008225e42c58c3e855f035c0e78c3b039e035c4c480d1186a5adc15781ad18950abe15a93ea839f262406f80cd055e0fa40278099196635cc69681cf075a335c64d81ad1b110eb62c2857f2aba344cb2d8c992db609b405c41cf81be0abc2c289890afe557468983e9196634b40e7804f007a026498980f900c2018c06687670eda1d5c3ce8cb92ba21dbc19e8d89075a356a3cecd73007a1e746928c988edf018c06683412ba10abe2c2898901a21604abf876f055e31c462f8c95035a318262fcc710362317a3b7c0d12afe5cf46558c75002226241fa8c830b0a15fcaae8c650b16319c2d483bb18f6320c2bf858118d61bac6114211839e019403187750ede1ec41089707069e177a655c5810b0656e264dc2b501890fd621783f487e70f141f949899a1e55fc4c4474d844208cc11787c685bb15fc2c0874c80230b746d0801089b3103496940ab88224b4a008c2dd1a52136400880ab1b9a08a4cd28d2e8efb15fc2c296a72aba4e3a055c0110efa08a416e99b10156326c2b58d2c9937669426c47c78c3e15fc3068585331a34123bec2dd33625aac05543eb81ce3322008c77d05ba32accd8956b015615fc2c08dc90f8e314c008924b2c9213f424e84c9197a5734b51401189b20d2c3e38c9b0efa314c16e99b12ad620346d580ab05ba32accd88db701be15fc2c183eb07ce127426480872dae5a8c03595cd14ee1ee439f8cbd2df20044aa184d708ba5d223e3c0ab05ba32accd8877d1b6e037c26c956b0afe160cb5896d72d460fac1f3849d083e203453b81932df11df626c82dd336202ac2b5877d01ba0eec6a2477d815615ac26c82dd195666c4ab5877d101a055c2bf858319a600dc39c806b0ea61ee41f5849d0f8e29dcb7c8d2703263142693cda92fb65734092801119720c441fb95d3335d334e05582dd195666c42bf85832d625a8a64dc037007200d46958c36901b66944e947c789ae02ac0ab82dd336236a402684db1972057caa18cd714ee349c64c477d99a60b72292c0f9027d136616e99b101565aac16e80ab33625bdc65582dd0f8e132424e877d0a4a02ac40699b12ad615fc2c199ad07ce107c6a984d91b6e326c62980df03261cfc07e8cd889b31aa434986eb0ad65a8c6288da903265be46b9833101fa0c5c57b832509b24b8a6a9c2dd0afe160c1f3841f336202ac0268dab0ad636a253bc0fd0e7d1f1ecca82dc8efb187c2bf860d0b021614110877d046a08bc1148d071a425b4c100477d844216042c28d63044e086c69a45258156203416e99b12ad615fc2c08dc92d561df4b5185251aba08d43e38dab2496592427e849d2b9a32f23e3c2350156035c01a82dd0afe161402695ab0e721d243a99995093a5f6c09297b700120c4468a977d0161149605582dd195666c4b55877d2d46372406b8035101a55ac2b58d5b0dd608d453b85491ade36a4026806b0f8e354c29284d70ac535be05582dd0afe1604925964909fa1274ae68cb894ef02ac16e99b101ae1604b7c8a7701fa15fc2c1804d1add1df616e877d19553566119822b04623474b568d629a7f09249b44d2b987e5ab46224d2789ae136cb9d8cb88f3b01443ce4d1f8446347a655c2dd336232aa687c0dd01ae310a678c157029232f265bc1a9187532aeb4180aa93a701340258d2a933b349c6d6480d82ae19ce0aa8d5c880b0884995938e87d3037cb7941bf9b9a20346d940ab85ba101465580ab13a60ef465b8d0f032a33c430686150afe16141f48205077e0edc339899d256e109c33b857f0b026614b4881bf146e17045184cf18d4e15fc2c196ef29420faa1f4c6a70d5215fc2c2869329420cbc1f48089040119ce6878195196e1a9c30f857f0c1a16141df82930ce60804102808929420fa2339c3bf0d361a4c687819502c6010c027936b01ca) (q (ReplayFast.packedGroup 6 0xae4367866d10a620c42e387a912fe250c47c864b05d6074c1628263121d20c62a087cb0d9e632441847a98af2010402185bf0b8e16842d1862904ae23f44a288df07121ea2418c8530fea215440885410f964ccc35886cf0dde20c419c88f2857319b444082b910fd220649782b90a821f2c36793490302512c440492f8f96150415c887732aa21ca3e5c7cb057222423e5c66d12921aec2a0899911fe1b6c3e5891b125e1cdc4b7492f91fe19b44a4892f0a8126661c4838711c6536448d4975a4ca1bf41c388c292a70b2496d82c288eb10e423a431d869e0bfc18e46ff80924ffa336c6ff12ea254c33689750a8252e4426923d134623cca6c9955120919b62a08c410b9e1504a5c885510a621344048791247a268c4cc838924b223cc33682ff2cc1310646389adaa32268a4a9c54112ea1bfc15c96c7134621ec4a9938104ae07944634999926a4e4c43d497592ea117449c49758a821bfc4cc896f28d2215c3998974933349b449c46ff8a821c1437f899913091bfe2a087050dfe266661c872292a71b3c01f80430d6252e4429884d0fea365437685d70a1e134423d848b09124f7c4a9498b88ce585a37fd4b9109a48f42a089a312591ace2e3897888971ac418d8319089515064c585410dfe1acc4d389ad0d62310437d88530fea266436a8900933323ac12b803f00861bb4377850f069613443558998988301e403b8041008601ec03e85bf0b9e5d744c7498b8a821bfc35989ad0d62010402186fb10a61fd44c5975d0b7e5414480498b935a1ac44d386fb10aa201c4c5986312791ace2a086ff1872262c62088eb332626b4359890129b2646c48f4c418a821bfc4d68c3913161acccc9890118770bfc1a794de9873010402186c50c5216924bac03f008615b42878974986f09d488b4c358a2e1b4c37849758ab61332494c03f00864e2a37fc6ff12ea00fc02184cd00f200f400b8015003601f415c948b0e4214cc244855f09a61a4c362862f088262b40c381a48dff00fc01e8017002a010c2ad89290dfe06740c383a9280a1a5c35584d10a1e0de4c5282b90e4230dc15186b12fe2231c1c4887a8dff156c4948c350752501401f80430d561a5c268850f0dfe30de390896f0552119c51d46ff8ab624a461a83a9280a1a7ca8b803f00861aac34b84d10a1e01e400b813d314a01dc00a807b0d620d8437f872110ae0a8c06387332fe215bc3368ee4986b00fc01e8017002a634a5e7c1ad03563c02494c55b057206349a48bcf2972215c399884d24fa36540e18571125230d429c94db070e21ca61ac45d120924a622e89288a7314e430392a2979f246c448896f141f05dc1288387250e58bc90049ab836a3f4a4c4d09f063643124c0c6ab09a525d601f8043129f1a3c34e84d2910f1aac26847cfa0a23ad47e446c3882e5732333c6bb24e115062a086c30ccd1e760aa8f7c8ebf1b94ab946c38a821b0c3af891b11fe24e439082a900f201dc03e84610a6a11dc1d38391007e010c8f591f5094a3e3a3b7d20f245212947cf475f8e421504361875f122e074c47e475f8a821b0c28d86b52fe223cc0e989048d87252435886fb109a49f448488f70572535c43f45418a824d240c0855d269201dc01f803d034e4fe4bc7466d91e624e41a788c68a83253c9a4818112ea05c44d686b529b22404475834f05fe1b542a088431835199e480894f135a074c48f45b586021b0c3e742b985c6613a0f3c2b92b8a079c31485b50cce26ac81e466780963fcc50782b903ce18a495c8fdd0ebe3834ae284210cda199ccb59003209240bc139858b110d079e0238e8f2b8a079c81e80e9253d079e3b7904903ce26023b7c79d0ebe383415c85930edd26063ce8a0f0ebe383415c888f088a40bc2cc8fdd04ee406a3ceca0f0ebe38340258ff32b8a4ae44c48fdd2092079c4c0858b0f3a65ac8174a0f8ebe3834ae2879d057218b431580471d1e5714cb5902f135640f4074847293571d7c2228e0c8ebf1d7c02396cf1d1d262611e84250b6617d23cec421083e40f43b7c445205d1d7e80d804b1fe6011c74782b120061d7c0238e8f04da09d4aba8e0c8ebf011c747804b1fe60ac4801829900020174b07957f1c1916d681782bf883e65aa15cc0471d1e012c7f995c5198633043af808301ce03a481e85b505720af415f90270c4e5c3c9de90490cee570c0f38b17073e26a22dac0471d1e1d7c074903d01c6383407390030102012c7f995c5042e0874aff81db0b6a16cc7ee8291209219dc13981e7111d1d9e05280ca8ebf011c747804b1fe65714661875f0ecd015e02b8007000a000c000805906361ca4ac841e783ce19548014767818a00a401380a3014a4af4c3c84028ebf011c747804b1fe6330c66097c1018d079e0258ff3008e3a3c6608cc32b8a1d7c329804b1fe6011c74782b10472039c17d81e7077640420f3c2891c1a011c747826d0002016402e959300963fccae28005198633043af826d050e406c7ee831503cd1d7e15897030b6a5e721f4d5832e290ebe14e82da875b4b6ca90821680cb48342279206801f073c0078065194e066465f43259a92034c63e42afad8231a406a8d4480cb003c0e78065032a066c67c40af939a0e144f94065801e073c032818b032633e2032c00f039e1a9c354811900c2019435386a90232003c0cc80af036a) (ReplayFast.packedGroup 6 0xce00a801b03a201e403b803f007a0064020804300f601f413e8033290a263cc27821711f20cb441782cf071e0d2cbf4897f30ae18e41528978806709f400a8041008600ccae38885070e23e49ae87ad10b2490c4c24033802a095c01f8041008600cc44285a310e616fc44886b10daa0cb41a599590ddd00ce1c3827d03a2006403d821708e620ac019806d26ba1eb442c86fd0d62110c4c2406d91f218a447e4033802a095c00d807900ee01ec03e86530c720b4432c80330b7e263c4c2985700d911ce92f935926ba1bf435888fe84fb00540e88043115a5214436827d070e074444e85af070e074492188b28887010402180152b8e18a435882a8802f19b400ac513002e07440208043002a228449a86bd0c7224e423386fb0886215443d88070cae16fc2e7986f1259110e0e880151142005c49a86390a261af403b807d08e600f4021807b04da093c1c482d105f638e48c68d4308864c9a00ac6c10e12074400b80151162117c31b8513003201eca858855100e195c2df821730ad1c260e88017002a22c422f8637115e07445e288b2802b117400b851300ee01f4239801503a2031401f8709017e39bc18d8ef48e13005c03b807d08e600540e880c5008202fc76146df807a01041dd828c8d83144c00b801b03a222e44d3893d0c721af423086fb10aa201c32d801b03a222e416782d1309e225a359c38f2fc115060d981bb1f850a9636f82a48a27005c46f81d11136006c4758077002a01f441880c508ee231c23080bf27ce144c78e88d10abe233a289c83128e2238a251c08f2705128600d81d1117216fc2e19857115d0d6619d9162802f00f4020882f03a201e400b801900f60d644718891071220c410b836111fe0bfc250898503ca04f488544a183a222cc01f8041008630e431487a90b4225244ca85bf0dbe082c3a1915509463d8a1acc01b06b21c8447543598e4200f4020882f06b10f561ca991c86b3006c44b801b0712074445c807900ee0064020807b00fa085c4808361069e446c8a481e50416263c3d4899a80db01b4359431f8d82546a13ec1d104a60944436406580ca3c32036c5cf0b862642019c0410086600c2d1401baf32006c15486b10df6213491e89a31269006e18f81d11196006c46c80330b0e30e44138949114a21fc1c486cf0c8651141ce88f680670c7c00d88d911960744019806d114a09f4453926d114109f601f803d0ab606040d2406d919601b444296c70f962242036c01b063e01b44139265109a48f4b0c86cf130901b612786430aee01b41c4827d248a217c99b88be84fb10dc463406d849e190c9cf932510aa10dc404806d08864964463406da73e213491e933710aa1de4127827d03ca22fa019c03306b221dc036890e86b321bc9d0406d8aee190c12789750a26215446188090ef220641c481e524b2110c13e403383a200cc433889b10da22b444f88d3071249940f2825109420c0442a885310121de43c887f524b254c413c98f52a1e0c841ea823502a265441ac401b9196074400d866d00da2204436406d9196006c336864300da2214487824f070e1c22036c31f1196006c336806d0a821ae42bb82570a2623c449486db073a491c486406d83a2229443f89431b0e242200dc06d002e005400d8c392ed1236635c86bd104d234e0e886cf1165232e01e8041105d150601e8041105e15044394709872e1c22440c8ad113e227435c84a090d30e1c38448318d621af44714827919630e4469431f863e209a3d4c6290f51209e0e8889d11fe1b3c5ca96188f971b3cb0c431f83a20c7c5c088b0863f074436d8b811166655444f81d111661aec03c803d0082010c03d882710da19b41b0889b24ca0e241a78853063e53523d4c0410086660a336c2572729150612b803f007a01042a0995524e621dc41789168a8300f402082a9105e224228fcf551f3a15ac7d044a18db6631a15cc0491a7907462a0866d0f961ac415c84a103a223dccaa890929b230ec46541d189420ae42a081d10a3e23c412898df10aa15dccae88f28a3f074425082b929b222fc0f286be83a312842bb82b90a821f2c36799550a3e0744461934903021ea20e8d4d90f961504caa89050a821f2c36782b9094215dc28f99550532190426a81d110a91ea6a2588d08a3f49941c4834f05fe62a2250c2b90a821f2c35886cf0cda01e4021807b1062214c3fa851f06c212844a188f911a60d3c1c4831f0de1128628f8831109a49f415c85410f961284caa98ef117d128628f8831109a48f42a087cb0cda010402187a90b46168434b86291102128443488be894320c442987f50a821f2c35886cf11b21bc41a784a091b30ae41c4807b00f2147c1b0883110a615043e586b10d9e010c18f84a1a8aa23c218fc791069e0bfc250831f094a355a440d8f312891ea641888530fea1f2c35885410d9e16fc377884d247a1ea4440834f11f6178cc7988fc910320c43e585410a3e213491e87a9117e23642f1886991be0e7cb2a451f9062214c3fa8855100e0ae42a087cb0d621b3c336804100860c4412b94d91102571c2d186290b7e1bbc376851f122e18d432b845f1209147e0ac803332aa23dc43488fd0a3e18d45f086589103250c47c81d3121d20c6a5c87ca8f531f2c35894290f961ac437d85410f964ccc1c6807700f601e403e85a72516)))) (q (q (ReplayFast.packedGroup 6 0x19b45fc48c98cf21b645fc88af8d06514a2d5c4b709121aac23d855b11922fe45a086d90b56304435c88af108a0c0c54d9455170916ae2448bf90d2a638c2df85e3182e16ac5d948c98d3a11ec34a868328a64c0c35c936d0e0e18c459888c9195a49dc0f987bb171932b65a487bb16992cc6c3d89968f77178cc7144df8ab612246568b312a321ac423d924f0f761ac4367851709be513ca01870a966352e4426923d2a5e2cc2656c47b28d532a6c9f84ce9937512464ac3b1259532466c88393073a290a394c25932d90016003800500060004394959099070104183821698e303ecb704c6b819e5b125c0c181170131a602981d50931319e01b814f01ba1caa632c16709865d2a62fc4392c4a1bea255c4ab0de2046c1a58330989f5c9405c4c4d85a260a2622d0f30ad648622d5c5ab25f24f523c7c0ed05f517862f087e70f1d006e01d80370a36006a620c3050032502261dc68d27f12dae5b594b89873156c49e4c2fadb60c6c3b687571069005600a97aa985b00549b54c0d802a4e225f0c01530c91d8e00a876297030054c034b51802a64f2502c015313d269e00a990e93370054b1a4999802a617a4cac0152ff9264600a949e89f3005427c498f802a619a4c2c015303925fe00a98268933005424c4979802a4c724bac0152ff125be00a97f2929300549bd4945802a534a4a1c01526e924f600a943e92730054b2b4935802a4a0a498c0152c4d24be00a95ea925b0054a304929802a517a48fc01526350dfe00a837e92370054ab14917802a4f1a487c01527e9060e00a8182921b00549e44909802a4f0a482c0152795240600a93c491ff00549e048fd802a4df247dc0152471214600a885091f300549b948f7802a4ce2479c015262520fe00a883e91e3005495348eb802a4ab2018c0150061022e00a808a91c738ec8ca8445231d23862228e0a91bf034c06c8de891b309d49b348d384ea09c471548d1b14e0e741cb8b18888302a422048cf8d4e64ec0084841802a5eac44b4741aa0a1d0442048cb8dea6312464c01528c21aaca2f925502e20e3493d48c78d4e1a7435186952c8d230e328864d043122fe00a842d268d1a36073868c8e5300dc39444d9809a13621d7c0d3075d22e61828c2c91670e14c3a47a78d561e9a3b0c3950ec1129e01c84a691631af4a6f48af8d72531a01fc04d007d22b635e950e8b5b1ac42d648a784ae4a5a41ac1471069229607e96e087e7102c1f948a1860a010202bc27700ad227e11197768ebf157c3af489d874e4c5a436c3a710d9226e12b9494912f095ca3b489184ae57ba19ac25706690cc612b83308d97095c36541e78092079a442c55f16a122063718a0490ff095cc16487d84ae600243dc257252921de28d997090e718a4be647418d6e1d02437d69d002121b612c88e090cf0054218824726f920d607d811c89b3037c26c4831a6b2579a417c0150302589cc03482783563a3236fc6e730f50ee61dc86df127d1f2e0d981bb1f990ee636f83b88e130894a0383ae87730ee449896c70e110ee61dc86df11921af4a148709aa5e23d236fc04f00a2117481d8f1b00aa1f2a1dcc6df0e12015402780510772117481d8f1b0f971f2c48843b9920e0e6441381712f2218941dc887d070e303438043b9804661240fe95fb02660cb41dc81a0904f497443e990511ea20d44514811873e0e6452a47cb80aa013c0288811089e1f2c819481180aa013c028903b0f9706ec1db82a48dbf0c142bf870900a21b7c3e58569124e411409c88f48f97095c95d88f50d9a0e7ca8486b112751b7e38486df0ad21244c4e47098ace1c223d4d035089e40f23a1c1b303623a3a384c04f00a23c8c82281af037644141db92028de7015402790fd1d7e113c87a46df80aa013c5cb46c1a7c24fa42f9466da5f661b232cc10f2c2a508a199c257066516be27694aa8b1b057c09e814109fe5792289c275199512be00a9746807f104401f44a98b16129457143ad83aa590caff82e3075912861e2840b07b5127e01a80db0e7511ce26181673161114637c83052c59110e04180810bf10f5635886bb17b90cbe35886bd26b50a968f78f05089e47da13ec42d185d09e6209841b2411074601b80351bdd01f631b88070faa117c228407b8fea1e5c36a834f2a0a0d0c2df984a80f30a7c14e915e80ef3b7c768829b1e0901b6171952105864b5c97a4043849e0b4413c404184ae0cba01fc0392aad00f612b8309066900ce28d851116f5006e257867d095100661d8947a802f00540289386802b005412b801705fa62f200bc0330d72074400b8019113a094c1ea8019002e00f41c386df10e5006600b801b070e006200dc01b002e074c01e801500661ae412b803f008662f435586df10fe1344287943710f5006e00b803d00661ae40e888b311fe094c1c7991d070e1b7c4484019802e00cc9cf884d24fa006c42987f5007a0d2c03d81d10032085c35c935d0daa1284377401b83a222cc9ae88fe802f005ca348032802f005400b88f112361b540e8889f0036247c01e834b00f6006410b80330d7215dc12b803f00862154429880910221fd441c97e708f607ccc2b85bf0b1a1bcc24f850f09a2242201ed507002900ce00b80331236005c0e88033113e010c00a890f290a21dc02095c70c52245c168863904ae168c2df86b12615) (q (ReplayFast.packedGroup 6 0x407c2229020907b0c5c1c543ada59e08e41d6821705d60ba410d92db00a620f4736812d121e3bf449a8fc91e0215ac7814efd8dc61c8a41ec239259e0eb410b94d904ae0c4417192b902aa0d2c0e192db2b4626bc01b811b107a1a7c7ee8e83009220d43ab81a91d3a3c1c7f185990b2a3bf478482352ef13f8e313854f2a253f7611c821705c64b3c1d6834b023620f401b831125720ba410d85a725b6568c4d780531fba189c6278909033a152c22083cd2c7e3bfc2f2804d206a243c0b08f029fbb1aac34f80370b0e169c2cc85951dfa3c242db84171fba3c0ca2e84a50dd6252c7f150358b0e103c7f18f090b2e3bf42528125206756bc2504fe3846a1bacb3b400d808e113c206800c9fbb05843b14fc98ec610c4a214935811624d421085b69f6308e410b4e47b0d60d943ac878d071537e66fc83171c8d3e8609e815f02ba0f0272ece611c4615ac72e4f97a2f646e432a91c49f2b145c9b14f85861a1e9a7bed0df1e0606bc8114f638dce1422772d70507825f1c123859e9da35834a824ebb869e082c59847418af2171c3a04eb39d66413c0da8fc69d6b3ec482881af1d393a9e75381b9035a06dc73b4ea78f9e06ac0d48e82935739444d581a91d1d394682d89ab1d7d39360a481471e8938ee11282311fc538b6c8980b094373e5c7ca8a1b1ecd38ae818900b1e6640ac026840b1c53054439f4687849e10ec322868710321fbc709c8551c174d0c9e746878d0e19ecb114dc9a852268a6d3c5f1084a16c4c08468187c2168a297c641070e094429787010d02657442a44af870e0944931836682d305a407984ae9b4709646d0c57f0c5a189a434c25110d1367e0be8269267a0edc0d14d9d884e56ea6cdc1d703fd36460a9815702b23d1a6c4c0a1014e0b226c3c0372d6935be2cb97a72b410ace0ea82b30856165c95c972932453576af296289ab7117405f846f21f651bc78d4c83abfe08f46414d57962e0d3c15449ab835626aa4dbc085301520de74b904b035e3eaa3eec3f1106e1f74972430f804e0c3a1cbc397136d354e0ee821a826f04dc82c81a9035e3a9a6a3ceb9215e0a7485e4d4582a205547944d439ffa40c48158f3301ba01342058a769a8341e479e831920bd34f61808303157d34be8fd912f0b1647aa696c1dd0b7934ae8409083088a384a4dbc9b71401349e073808a9a4b34946fb80d91edd349606d80e11be50c3e012830e9a1f1fdc2b74cf380a608f40454cad83b20812469c8d31959339631c86370c6629e2669ce51186f30dc13882771c7930de61b8e2c999709dc664c58b11113306041808905f532de2339538995b44a41398e4c89530c6c2544be1873e0e8452049f997f62f821cbc39713f1306e01d8039006a38a25fdc39b072a0e8458d4a5594e20e7c52a4be187060e441cf8a70870729044da838314a92cc636d834294671854a814a3181fa03ec7d84a25805a00bc1874a1b88161c22509cfbd035e3aa2503cb1b05fe2b4215dc2bb277e189a4dbc3a1136d27e64f7838f13890e5e1cb839313691e0e35e83850f05279e89391a106323e124dec43d087e00c2444ca1b1466279c44489bd1426281c512855b127a27e4caa8a30945f11bc8fb49bd943628cc4f38a3132aa27e435d8a1b14661b6ca258a250e6e21144de4a2d860e0802503ca1b146649b45034a1b94621ac459889f90df621346ca927d14360e9c38d89bd13ce536c0e98821144a284c0b8995294371c8451886b10df621544038a2f17f6286c50398610b8e28b4326961f27ce2892598cbe1144a0e9451886b10e4228bc37d8855100e2fec50d855f2b862cc25fdca310d621c8451785172fe2281a5f0ca310d621c8451793e7140d2cc6503940b14592bae06580c9004e020410b4929887a2f82396c5710e5a1c02464c6ad099622be1e980108fdb1ad460d47bb9f160c6489646e1869e1b54378466d88b202e2321c4e90a5516ae7b283b71e85137e043946c89734ae43dd928e88eb070c2b84345868a16ac23a855b09721af426f93ed170d137e2ad84750b5612e435e84df08f60c041c292810e0621346ca93e107222d0a25cc3450b56137c23a855b09721aac3218c1f161a2e6c9f087f110ae51a43808c2b070e46dc51f4643a9721ac428b8853109a1fd46ca86f127c20d2ca448af88bfb119ccbc43458b5611d4355855b068a25dc9f087ef28aa1f5445e94bd127d0d1649685ab09be11d42ad84b1096e122425c86ab0aca231c4949255031a0e341a28b430272410428b8c1e868b4f843f8885729721fb43ef879703ce17f45aa81392c3a4d8c9b08f35203640bc1a2814f038e089cb8083172d9117f69f087f110ae19fc37d45ab891211d42ad8bfb08f616ac4268d9527bd16ae24494b91815137e23a84890ab6137c3418bfa89bf11d42ad86e10d062d0a23ac4890ab616ac2fe84750db21a0c57544758bfa16ac26f84b7091211ec34a855b08e918d64e88387158d11d65778af7115e11d4af886b90c760aa457f87bb160917f626f855b09121aac23d86bd119222bc37d950910a621341c6923d0e0e17f4321883915360c04a028b848b57137c25b848909721aac23d855b0b560aa431a88c9066a19b435c8b31290a07d46568973145223dc2978387170a05f44944cad8ab616ac154847b09122324af84b31abe23042336d4530df6) (ReplayFast.packedGroup 6 0x1aac6cb8133094606740e58d1b076e38d47358ddbae32376a735cf3b036e3e3a71ac1cb02663ccc71a8ddb88f2109ca2e4d978266095c0cc8fa31ea1128e167823302660c440c681931ea20f047a48def03a2365c13a8f290092052c2d58f5309765c647a680e9082e128c73345ab883a5b2a1aac2cf001619541a494890d5604cc12b86532942134c7368ddb034e072c73586530266002c32a823329121aaca50834904ae134c7368ddb034e072c68d820d1c6a052c18883b70b560d543cf878b1ed637dc7b38f8f05360b6c13a8f869ed704cc0d381cb04ae52243558ca90ca611da736c13329121aac12b84d30342069468d966f1e663cec0db83b71f1d39aeb8c8d248b570cec19e85aa9c6b5c647994ddb831659bc7a8434982aa03740e1800b0466195409982570622127432994890d560d246fd8ddb033a3e8c0d48f3a9bf7049415c87590bb25d9a6edc891289204cca8f8dfb0ab6064c1198187011a02840d78e711cd6376c38d82752d36583a6fdc6530caa522435581c30e12070c09981a7035e55fc7374dd9836239b21a4d4890d56070c0058655059e04cc12b8653069206747d18dd91f6e06b481e90210e361c8a6ecc65303861ba644894890d3e04cc1968723078229dc38d87192bfe16e46ec4349a9120bf40aa80dd0386002c11982cf062212746fd8037024a31643ac87530f420d6c36a86e90bb232941e0838d0692509c3ca4dfb8266002c32a86532a3e365c2378f329b4b4dfc00080b09b2f522435586a90d4a04cc196889128924b9caf4818700521c8c6e587192f591c260998257034e59bc26943af857a06d4760400b801651243298891075e433c3849013035206bc8e2907b1de202840c3854923851c26973813d237e137c2b591ba875f2244a44800b289204cc188849d0462365c38483af1b4a316419e90b50352419a6d2cda51ead0ebe1188133062212743298f830ab6064c1d78c592b3a0cf43ab90b522b638d43a580dd04ea02c40468186875f052c02482310ca63dac7ab8f8d1bf60cf406e8275006a4a94b86879f081211b43c58f9f075e11e40748e729f07052c11886ab0266095c188849d034e134c501966f1f4e00dc62c959d067a1d5c85a916b09b245c2384cd970016194c3848f829f4756dcb378f93885a13427c1c133033a522444882cf078229dc39198570e365b3c6ec8e911f7e06ac7ea4dd98d564b9c0a1945d0b621e9a384c00b059e194c3848dd89c93029c1634dd98266069c2ad94890d561aa434f86a5065a2244a24825707821c8c38c871b030e544c01490491b975c2409e945d010e5ea2384c3110462002c3298d970e12054424e81250eae00dca4486ab0266095c0c994a109a6280cb848fd5206e1364b37903e9b831c6c24c98d6940701545014709a9121aac448944902663dac79b8f571f1a012c06e8155027a4b9c043807f294257a47d1819308f2061c6fd8f9f014200d413a84190e1239ca6d2c1a91e7d365e0058133065a365caff4a038266069c50181a09b2f0b3c3298a769a6713f40a14a7787820e9c3914a038d5604cc12b81930136134c1e3894480170834005479b8266095c0cc8ca92ebe5282106c0530266072c0e49489065a4a3c34f86ab25ae08dc2db808b0ec6107ca2e400b94ee0b3c7e48133093a1e6c7c191512352002c1db91b0801756743a8876506820a6c10681b7001641ec0c58e4904ea0364716479b94ee0b3c7e48311093a1e6c62c833b067a0edc8b1479b826629dc1678fc906223dac7c6879b076e3e4a3cdc14b067a4a943cd87650536280c00581b71e7e062ccaf8dfa94ef04cc53b8f371a370574448813c82471d243aa812298b30544aec812494ef12740e48891027a3fd4809901d076e5cbc19c90288e8f3d5c15c8fd4897312e43a386f71b8232842b58dcb2156374a25cc747097229dc6e0856b1b961fac1d88cc30362365a53bcd6114ee1d1c6e0856b1b96374c08d86a506623164a558cc298b3360418b814f0c46183c63881b1035e06a43ac8d971902337c3d083eb032635341498c5904ea653c9524a778e8e053c25c86f50df2135c6e0856b1b9613c466180fb1b025b843a8875d036206bc09d8d9719020cf41d582bd1a651d1e8628cfe8d47058429944b98e8e43d486286f70dea33fc6e08db1009a10346e984b9077635840aa86171bb208d46d246178ce21c8a25ccdc11b62103402686f50d461a6431186170c1e1a446a690ad1ac205b439185352d8614cc33b84bb19421f5c124814f011629dc112822b1a66346c9bc84b8a15b36c4206804d0dee08c40aa8da58aba29de06f849d097e12ec6508da514ee111466f819318b11d1e87a86170dea183c2188747215933561d583c08e8f43d43a3852721e51d1e86290f5077610c4214874719fe37046d28dd90076374c6b08155046a13643ab83bb1ac214ac24e84bf1b02335465050f5a18a33fc6e0856b1b9543161df83b7077a36046e9818d0332065c86250f39ba61bdc2ae50c598b235346b08cdf1942365c13a831702a2391a856c6770e4542ae25f855c8b37166c26383eca0a30a14c2150358096011c7564fdd809a012c8564fc99f923f74119822522a13f767e4913f045245f27e4c227046a08c48a34efd845208d48554e1ba16a089c8674e179c2e089c70d4935862e0c6c88e490f9c0a))) (q (ReplayFast.packedGroup 6 0xd741d883490caa31140a7898d0f6a038caba876304da475c8f68e4721191ed67538ea30ebb06bc7db43498692013c0719575011650d4b67889d0ea3354c947833489470ebc25184b10016194c16783b10e46095c7d08309295616bc27988cb0c2a1c7a3a7c365196d128e09d926e86471bd409f87152bc904ee1d7976f001604cc24e865302765c2419181a709761c8c8768d248647002cbb783af02765c240998311093a0c8c32a8233034e12ec1d890ab1e7e105c81581b123d512860d88f8e86470ebc005976f07625c2423382d5a07e06c48fd413b875e002c0b6976f026612740c9809b06461d3c32a8f5114063f340a380fb2b3a1d443ae82d50a66135c09d8e1f1f9a1f2c1a08eb9094642ba16ac49d0caa3d44ace87570f6a1d443b2823304ae01d42048423085232a415c90ef21d2123424788f705aa12847b581cd0b82083c8574a03ae120eba3a7c193220d128e07188f08647095c0998193119e0ebc005816d2ede0c4424e80dd09461954119874f1c4a263465d82b9081214cc0d881af14060c8c1d891ed1b1613d48fc4a0382660cd4501957f1e2132ee12b8133119e32ec8188a03084614cc27795349c4b04cc7998133036238927e0c257119e05b402981d511ee32a419485330dce4a3a712c3b11f1d1d3ea0e800a8947064c005941d0762411c0d89204875f0ebc099819d0ca6002c391874f075e5dbc099849d09464b0c692cd250caa08cc7e68e211ea2036415c4d2584ae0c4424e907b1eae3f043a38e25009e02849558323251e075447b92988947194c3918311093a349432a823309463cfc20e903903620ec48fa4f3f829e04943ab803701ba0ae496990171c0e09d400244a39e6606c42518f8e9a4b119c81f81b1245e1c6c8fd474f80160ebc280c133283a06721d7c74f2bd25dbc00582cf0266095c188849d0ca60ebc32a82330e461bd42808f3f1a4a1224372945d0a0e14241e9871b057e00442d8957f11960ca4c2b83070b3e08ecb2982169e7f3f349618f5121a641540a38f3785720b647238e1f87624372692c2330622127406e8c45029e04943ab8d25211e06a481c4d25829e00dc2b18f92988b3cec0d48f328a031c8c37a82570a010ebe3a7976f001604cc12b849d0ca61c8c37a83af0a03057cb0d84890dca51741e980110a010ebe83d8311188a349486c92c320ba3f5470f874704564aac16b90a71c8e57fc1d790e49a4b053c1d88349208655d42b5826d2126477c72391fa988b3d5c79f81a91e6d1d3e099819301365284246848f1ed6349432a94a1091204ccbb7800b0e9e56cc26694390b760c4424e83b1215a31144c68fcd215e43e486e85a909b60d0459a498d806e08cc06e814f1319311662292169a4b5dbc83d94a1091204cc2669439001612743a78d250762410c2b5922ca15b3d44855cf8f03623cca7b5c0531ed541ee06e80e121fd419e0238e86a03b09cc6644e259c4a036480e503781a603646ef501da14e3f54712822b04e6563c15c501388220ae27f7c3bd00153fa613a8d869f833f5486c8ec11c4a034c13a8fa3811e38b27c9c41d03ce4b4a7c6c047035e4b4c20e90409e4f3c9c7c1c1af20913dae4a2803103aa0cd27b3c1af1e6938d60d78e0c9c3f054c0a38fce9c0306bc0d98f309083061c59088f710813496955910321ee103c3a34709835e06cc8144355afee02d447b43499d4e3ad40d98eaa842703ccb8c813301e664342664123824605b421695f70e11048e09981a70342026ca5084cd0d56123421397af236e0f9a005c13304ae0c4424e8653001619541a4821306aa06340cc94890d5639b47bd90751c82468c07e81230a250d56109834900161954329976f093a04cc7bd83112192053c09287570e964f4c2ad9449059e22448d183550326061c720808d1a490d5686490750dd206a48054213801619541a483551c02387c0b5813304ae522419686ab1952084c06680d301b23bac720804f18ba5c6c0fb80b88427387c099800b0caa0d241aa8f7b046612741db8d1b041a46ac805914b2b3a0ae41a0829b0ea217243b282129c3f04cc005865506920d547bd803704660c4424e90c927a6053c0928757015646d4501948881570134055435586aa03cc32997191c033804a5043558ca60d52700c6ab2911365e6ff8e1f1477105c15c44a38e363e721aad4890d561c221a4c349001608cc32a82cf0266095c188849d0ca6522419686ab06aa05440928c590eb21e841ad85c70dd6128c2ad8007019a0b5451d8d1b041a38d46ed4a3b94ee1c8caff985714762a5a003c31102a2127409287590f420d6c2ec86eb0b9e1d5c3da8753006e04cc19688910ca637ec9698ca5000e0f6c6cb8d1b041a3fbc25d8fe89b2f29dcaff8fc125ce42c2251c00b062208cc1aa849d18b2522435583490caa0b3c09982570ca632a425180cd01a611dc0998d971a3608346edcddb06760cf41db915c9bb73fb419c83b72041365e0d08eb914ee508a251c00b06920d54a4486ab0266095c26983110466054424e81250eb21e841ad85d90eae1d2c3a980370caa194c6fd92d3194a013400084a30e1259bc68d820d1c023f94692c2750161128ea4484a31a3608347f644a3940643ba1aad4890d560d240058655059e04cc32983551b2e128c0668ddb1a4939b60e58e3588f264347c944a3a912) (q (ReplayFast.packedGroup 6 0x95c188849d04420d746928de3065a1aac0fd84d31ee6033c01a8e030eae0afc771917702a202aa771c46505724002735cedb1dc639ac73e40cf819e036c76d4f3f883608d415c4f3bab3a04940a98ffe9c7f06d47fe4e39847e09141964e03ab3a04940a88ff69bc737cc6f18e3f1c72380c06a8e6a9e6f048c07581c91e6e0ef4099825729121aac654973101713cde0998257011234941ae86ab065a134c0fd97c89c33386406b80df1c71386670c80db2179320e6418eaf019e38626efcf371bbe3cea726ce4d1d71377e06d80d51bbd3cee71080cf1d713cde06b80df01a237a2091cf3702453ce68bb833b230d3cde04081331211048e0998123034d02ae8cc80ab232139e685e90c31f8639ae20d82b89c9b1f2c86e4e41835e3b8241ac0371d623ae473b8ec102a2012441a82350836521a712c15502923cba708c2cb121126fe02780e3011517964d58836824755d44df81330342026c6c489750bca04cc4df800b0ca60ec41dd81230f0a376637a8e01093a3dcc6ec8eaf1f8642f486180471c9a03ec236873f255208a47e090a89c0355bcab68eda9bb3335476f4d898266351eb8481a0900b3abc7e181bb100917960998257065a5224355830709a608041f085e5121134a67008dd91cc934961ae9488807f39e4748803f1d0d33562a081af1ff5320e06b80d11bc52c1e7538836937f52843558133099a069c0d0833501362c1c4df808312112c1e0998cd4937f123447b81f507cd2636834906f20c23ce48368fab1c22012c11380fb28ad25d6329897519062634a99816d290a2d44259806f137d25d6583865306be320c21895f71906258ca99835f049204cc12b84d32b3225d40e589be92eb04cc19a897f12e92c1e329898c8dbf268432686df0061270e3588b06931b04cc12b9489065a1aac4c649bf849204cc12b94a109a632a4a99896307c256249b48c45077125d6099825709a6069c1f0869f12ea01bc692497588564da4b98987b25ea02e23dac3070612251439ac98507a11b7eb9297ad033d1796037894485b33d4479d81ab1cdd0b4e7bd8e411dd63e8c805413b8462054465d40c3867a5cba005c00b0f6a09242f282cf0266194c061813b086205b439183bd188a11bc0ce940f01ed04ee32982cf001617943da80c30266095c39183bd033a114426886ab0d3a0cd4aff813b0be2553c39a413b8ca60b3c00585e50f6a030c09982570e460ef40ce845109a21aac19a95ff091a1a9cab885010dea0ec4188849d236e16540fa86df2522505c03a840911ee0284bd6863102760b5c1698467059e42b479f8d4685af270c4df8467178904ee16b82d908ce42b415c813a8dbf1bd432697ad12e9114637a8249026634a4215959924a65fa419a89a10c9a164c1f097ad1289030e09980c3091211440d38c83086256b2228c48b091e12340998345314a19441d883bd033a63ec6c48f6b0585030e124813304ae3894218896302da193c29986df08a21c8c1d883bd01164a64c5d819d01860c240c34e25849204cca2e842b2b32494c39197e9066a2684326835f07620f844a280c326d1362e2c9862e9a870544aeb835a940709949e682c68f6b51242f2800b0266095c3299489065a1a9434f86a90d56090c501855b0f6a10c42fd85f90e4616543269513033a05ac0e58c448f6b194c0058133065a52243558a030ab6090c44894490bca5174ad0802300521ed40e598d28f6b10ac3da808a9977543416d49a79cd63cca3dac1c931a5179600589a704920b3c12b865319761c8c37a835f07621794218953312c612ec258853310b6311437195c3253213a40718329060e5f44b2985a48bcb269c329800b06be1c8c09982571b160cd4acc84d10f6a119c2f247b5810601bc05997e903ea23da2f2c653134e0b3c0058cbb02661c8c1af8d8b066a5664ab8825709a2122409f83b103260664124929d1026311403a85e5016a07c447b45e5881204cc19a800b059e1274aba80b9004e55e42f2928f215a1ed46a180dd1c3f034c75c47b5844a1ed48574d4385723f347db814f1a85362e12486ab28ba10ac92997e9188a26841f08d258166251265dcc83086254cc4b1816d197657dc5014cd580de242265dc13304ae0cd401e869f0d560c1c26983bd07c2068404d803100de61ec97a8908990704cca5084cd0d56566419a4c458bf2268404545f582665224448832d0d4a1aa435583070486280c0cc85f508621c8c2fd85f907820e9c32681fd0b2a5f446279725130a0b2a2fac133065a52243558a030332090c35486a5289217d24d3c00b059e04cc329948911220cb4352869f0d521aac18382431406066462284310bf617e439181fd0b2a0f041d3864d19065c9462789a705953116329800b02660cb4a4486ab1406066435282430d52512416785f5a8ba165c2158d6f2e5217d4141828b0c4e19343278cd4940704cc12b898dab32134a457c62f189d128e12b945d115e1ab21d7c40d24410d2602a841f0115002e7f7800a8277381c13a9016801704cc09d819d02760ebc005976f02660c4424e84a30692263432a82331ea241547e681470342434c25d90ed1e6d26361a484a302760ebc005976f02660c4424e907b1eae41747ea81470342436425d90ed07620ae487282d71c8d0d26251813b00160ebc0b6976f02660c4424e86530e46) (ReplayFast.packedGroup 6 0x11441a4479b87620e9c5b644b78b7604cc0ce800d0016380424e8653096e0f0428084511466119c3a544b78dea16ec099819d07a6004405584b700160034700855b04ae0c4424e865307621c5438c83a511220cb4a8981872b321664014808d1f9218bc6e58de304da02c43a487551c06119c7b743498692120c3a8474b99aa3b6a374d1970ad6466a2face49030d16ee05584b70016003432981930e460f4c00885bb06be0ec42f282570f3a3e822ddc5f50dd21792006c3bb0019165e1ee803085670f744a2428785722c1c0238e7683a30ae458380471d1100361df86530156001409996051c72522419683070d5651744208d9d0ab65124448819d31f6377c3528311076a0a1c00686c303a25684014818683a3119c6fb8f9b1cde3dec7cf8035008e16aa006cddf03a23d44a888e671ea63d1c0238d910b563d5c21582b30b2e4f647a182bf0b4e089c150800d1e9d0a1e01b81330ca602ac00296051c72522419683070d565174420819d1b3a1a7c35288912892156c12b8311093a377c3cd826d29e20b8c14382bf2bfe31bc0a781252a26061c3ab8029011a1d2c1f396070162021c2dd813d0e461c5c79385cb08ce3e4c72d4c6f9bbe4b047ee8c6f024a2c1c3ab8e170e9602c40478ead044e3ac2637cd9102a2432a583c0372d651e6e32980ab000a04ccb028e3929120cb418386ab28ba21046ce8ddf006e067434f86a5112251242ad8257062212741008d6f07c21664391879b029e0494a8987570ca21c5c4db813d1e4e60dc11a8dfb1f1a3e4c745479b9bbe00dc0ce869f0d4a0cb44488e392c0a095c188865325862c1caff82fb136e40d403789452f5a04f438b814722121e6c77e9486960f1944a8948418d4a03b4142955d05f6166462786510e4516ae11a85aa8f3b050418488ca8d8736443ce40099f7206c484240058ca611bc00280ab0016002423386c3160e0ef400580ab000a002423386c3160e04cc85e819d2e123ff40d88840960f04cc2ad9449112220d40c68d1b20da3ff40db83b7230d21061d891868f8f210412b803d2b3e078c3e34a339e8a42a486182291cf120d6c7d819c8d8755fc004c005026602ac005846714660d7436183bd1db603dc85e819d001220d2361c6c31db528ce76d88911466063468d8e3f20d928ce85e92e7106b06bc7fe46c38332064c6c490bc8c2f28cc38f45958862311439140058ca65b741dd80048803009c1d6c02b030d027e113970c800b5224183869f0d4a04cc19688912c0a512471c80ab0ab6095c32983bf076a027c0ce98fb077e04cc329831104ae02ac71c9605065a5224352869f060e0ed404f819d289212ec2ad800505e208041d680c10802182cb91871f0e450eb60419293075a185a200c2e9042e0efc1da8c6f077e377c1da849d006e051c09287530802243c2338f0103623a22200d0ed206a25d439c4005877e194c12b8133015638e4b02832d29121a9434f8307076a027c0ce94490ab6002400284312526185c2fd83ad8c9a1654a89400980a20584aa18527011500161df86530622095c09980ab1c72581419694890d4a1a7c18383b5013e067444894490976156c24e8b070802149c3918c6f077e377c1da8653028e1b0c41a83ad05f609b400280091dd5051e0a8814f028e3f12583c3bf0ca60c4412b8133015638e4b02832d29121a9434f8307076a027c0ce8891289212ec2ad849d0a521c8c5838c6f9a520d52583c145077e377c1da8653024a1d5c3a586c3106a061c04683ad136e09b405880051bd10eb60c380a70ca20b341d681b108ce3a221d6c3ad1dcd1b0e361890f835e06cc48746c3808e04943a9803721da1ce4361821712eb3bf470d46c38ac6522a200d731030d027e25d82852aba4144aba80ed05f600a404f809d080210c494986170b2a6342200c0c10c160b34947932d08461d8c29484008bcb2c1c38d85e48ba73dbc8cc918d22ee31bc7fe45cb8bb6174c2e58c228013055409287570e960024058808f1e3e3c2c74482350d85002672f8e5718de381a002c14f024a1d5c3a58975000a02c42228009011e1194787873f046a3ba2693c04f1a4d36260d5906c9a4b00dc20d82b9194a3f8264dc053011531be11a8a3a92eb25d46f68ddd1e7e37924bac1af0366383438d8e048f3756740928d451f890d567a88def088a3d32109cea71d6a06cc0d88e74815704cc4ba80ab29ca084ca5083550d563b8c0d342138ca6084c21693f70f3531761c88a648f37084c09980ab0ca6069c05b9718842704cc05581f712ea5394109813304ae0ef46929489034a1aac2698ca92f661e6a109c0ab026625d4a7281a7016e07dc10981f118de095c3298c9b18ba32a44df816d2892370264dc00b015625d4a72813303ee069c05b8c6f04260a0c0f880b50ca6326c6e083b11b1237643914dc18266095ca44889107821aac2698ca907ce008c6e0872283ef07dc1ae832c98bb013c62e88f698df04cc142821286ab02d409994a1099a12342478f6b07ce01d41aa421384ae0cd419686ab02da048e2698ca92f66022a055c123015603940998c6e8157048c329821301553cde0e597188157048c79b83bf015652843558ee3877a5222055c133034a5c240558d25839607240998257077a0edca24948911221aac654808b2e620ee40c398ed2b5902ae4ba800b0266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce1e48a32801b06a40d89086800f001c1e98011098210a425984bb09861bd4002849d0ca659bc00680b7016a068405980c30a661b94c7684652b3e60fc38b84e9030e55fc97e92af2f6a048c1448221049211442f287090366195481042498292092401b959d036206bc3ab8eff09b23c02124c4670941030e00284c3097612cc21484c1001a194c05980b5016e09b4b37800707a6004437a849d028a05b41e086df05c60a1414082890b3e0f9cb9486270e221c5c35680c5144a0d8c06181cd1b161d64c1c878d107a119c80b41cd88ce3cca061c0c32b3a1d64c1c983b0f1a20f2061c4671f3902ce0d083d300220ed438c8d450e8e65f4b94400d8ca659bc00380052aea02cc1678249265e1164002808107a6004426084b30596232ca2084290976130c24e86530e360dcc3a383b10bf607340ee8d890b0e030c3cd8e3b001a3d9c732400d81ba0034583846d2b0a44da6c5c00d0249030ec1c81af30763b4c0618e7088cb1b94ae184649b13053c71245e59d12195474844658b621432059d5750ca6001c1e98011098210a425986f508ca34b4040806f01da02cc16584430bf61b94465864d07c2164c2f2959f0062077c1858fe31adf39048014d2d87a6004421486f52f92164c4618c4e88cb130425984bb0986001412480ed059611641b9c6e507a6004437a81a12b3e232c38d83730a1a0afcb9984a70b3d092625d84c31211001e00382cf07a6004426084b30976130c32984652b3234b405b95a903424bd46a283c102da09242ca4d458dea1c6c1d28715094e1544a894d2d800a1bd41e980110ca611946c584b30982230c6279927000e59bc16783c10e36349623390fc91871c4432687172b82369c2864465800e0b3c214800508ca08cc11592ab258a429c0b69643016e23c2232c6532cde001c16783d30022130421484b30976130c002849d08ca02dc05a81a12baa1d1c1e0816d11e22274c2b80c50b62018c1e4c3c921de3f347a8901321fd1d1e37a83a50e2a6532232c6532cde001c25d84c32aea24241e98011098212cc25d84c3000a127404082cb08ca1b9446584e9057e129ca20859e894f1bd430586110e3e15441d281a12b3e635a232c2cb0dca018c286871b1c9a0f2632a874684335ccc356406381c2387a003c0050ca6086421484c3093a59bc00380632b32427411697d7216d018e031822114664b14232805302da02dc045400784420f4c00884290976130c37a80ed07761b7c00395d5034225fc4ba807101360b8c14082891186561c31383c90061119603190c31466590c9544357848e3112143c2b91e8d02ae0558f29001a351414340ab82960ae47a080ab094e3d0a10cc35709861274329966f04323d147e190bd08ca0ae210cc6532cde130421484bb098603b436f89092baa09b417182ed050a0a242cf82bf286608642338d4286af0d5c32980cd2e32349436fc3d30022130421484b30976130c37a9293048e1b8c4d0864d2532068448485fb26d2567c140828907c214a46d086df256634b26a1cfcd1ea2434c8518c2f215d0d5e32980cd2e320d5c692c46b21790d5e1dd8429019a575426084b30976130c24e865312120b8c17682850512167c15f8123286614a410c846b06ad346e119822b046229dc8924cd594ee28ea3a3c747081a43da64dd7ad006131be656820516db16143564a778442593c7e44a3b845a08d488c498d84e222224c4cfdb227228ec89848419e8a19547ab483588b61d1c32a8e7890170c5c6a14805861e061a0f5c22d06325edc3ab876d03d6557c2c591648f8f43b415c8fcc86af50e4b3790ef1f9a3d4486490ff214642bc208959d05720c6419e83570eb11e76026804b1fd51e6e02580471cf5140628085978692433c117909e8a0311ac22d90ed0e8e0d546cb82b9094711147e54349845a08d485342b3aaf608fcc669752841b014c11c808a801b00347eb831b200d07c64c4831706324282055c80b1e8e0c547a04099845a08d47ef81af1d89003618b83191fb1002e77381b11cfd001e1108c9b12e9001600283490156156c3cd957f0a0207c2002c6530e4611bc00680050156002c0998311093a194c04c81c3033206341de9489065a1aaca2e9599041a3f244c680071ede45dc07e8ddb2bb5001e099800d000a002c188846b000e3dc46f98f2d1eda3ddc01a8049029a16aa003c00d1f9200140058311093a3cec3a980070832054c15c8d252009001e00680050156002c8bc8007233902660998349001a0014055855b001612743298099032638640f8835d07620acc34f869d0e261b8c19a945d0ea256643748a32856707c41ae80a102661bd402787c683e304cca2488911069026609986f5009e067407180992aea07dc2dd835f011607c4b67889d0ea2085447b945d0566128a0f8c1330d3e1a7419a945d023207c42cb45bb94ee5b3a25bc4b720d606ec7d54349869216ec3cdc3bd1a3516ee0558349031a06640068005001604cc12b849d0ca60edc1de9489065a1aaca2e8e6d2b3208347e480cf131a12dc7358e68896f06e40da8ffa819f018c0678de28693194c237834888a3335473e8e4103621c6c76c4349826600141a4957104ae134424486ab29120d7c09f800b001a0ec4402874b19aa15ac76e43498ca61c8c2dd8133033a003407b8653096e1e6c1e095a706be) (ReplayFast.packedGroup 6 0x42020a3c1471e52052c7a3496392c63edc0d69020930326040d681a91ff5260683581b11f55258e0d881a921051d2e21885fb2f6a02140e6459f8abe061a0e8c007000a127432981d10156167cae189632eba0eec1468981097e365c1bc9927294a5c641b580c319ca119c3a588d311120b5c697829b053e3b32061d09b0185260632995c312c600140d38d9d06f2649cb8c836b1a8a3c9c4c08f1b036647e251bc5cf146d3516329846f1a87119c87d459f87620742061c1e121da167c0614c438ca617c46214d3b87a60044b94943c99ab088410e8fc89887346c2e5917d1847346c66a483d8ca616042f893dc8e33037470c41e19c32038406c8e2083a3078400386530e32570c2f887cf107a12fc25d83c104fa308c0e883c10ca6570c2f8890f05aa4fec78784451bd90746ae183c1093a071c2e486530be2119c85593fb03a1308e24e850121f920f63298719107a2edeb6e83c095af00dc01c80351be1260632a919e91d700a4c23483d8e3220f23a0c4670e82372c2e085cf169920f66929203036241123e7c0070f9e12fc0ce47cf800e068a3ced099035241223a3c6550f391c6638a871903c2001c37a80050ca60ed41d283a7051a1f3c25f81a30e8e10c42fd8081253a508c69298391ade119c56b88d3111220f418a8ec3035e3f6a41ec9cb136626044ec4747896a131441e858130ae4a640ee8746907b130c37a83a50e2a12d4262884102ce12fc475842d107a22a24c4c011051a310c69d8d4f19963412475cc1b076a0a341d383a50e2a201404180890846508c10e82871f9223ac2048ddf1a4a119cc1c88d31a8a222439d87770f420b6c4c48ad7062a44d256bd83b202d26264e5835b130320a44e448eb9ade42fa402c83d0a651f3e0d3819d0ab612f431795130b025bd42f8846b9606375a0f0c0070ca60784055840dab861b14bae85a52b82182ca4941e1800e00140f087150d8a15fc37a83a506e612d409496510d590dce362857f034e0dccade41e18e2a1b142bf80070dea00141ab975d0b4a10c43088613074a10342998167034e06741b984b103c21d1a206c6c50afe1bd424488cb061e0dccb61812903465e2c0c343738d8a15fc0d3819d0ab6567c4024357800e02ae26184bb034d001e00280ab02da001c124c24106c107ae760840d1fa9073621193e4816717243018d28800f194c0f580ab02da1f3c1dd800706e602dc05988eb11e2102429394352afe5d74ad4871b093a07340c7824908d507460a781d0849311b46948451029e074438485e503623c220e8c4670b96074415c89890636405a0e6d7450ac502ce05583bb06e602d432981eb0e3605b43e787170e26001c002849d113a0d5cb67975d30ae1c444c085332c3e13a4109818f03261284a3d8361030e088407c80b3049211b40e6814f08a21cfc2f285c90e1126060b685d181120d82235c467130110360dd90e486e702ac0f5800506e6063c0c9992712110dceaba837286af05b44b1975509d216f2055d57f015509e620682788157350c2948085010e07ac38d8713000e2b5c0c7819309420f0446787170dea00143298da704da0a14140828905c651ec13e86270a9e4acc055821d28661b141ab40ab831e064c32985bd25265d74055846b0b921c245db840d1e2d02ae87680aa8b9317442ec85c91845369e0c7819312fe0f026a1d57f0ca607ac38d87cf15ae0f040768007031e064c25088cf0e2e1bd46d38ddb04da0a14140828905da51ec31387630b2a153c24192891bba1024055846baeba071c6c48711093a635c07c8d290e7e172c3848f2481575d740c9818f093a362c6a18fd108d602aa6eed73531ad376e0c7819312fd369e0f5871b15ae0f040c7819305c625fa5dbc7091e3d2ebeb678212919f1a4c4674ba989a6122c2b14ad7aafe369a3a0cdd91b96118456b8ba9175e2eec5db84850e81372e6e591ab20420cf48ae4dd9968a2e245a44dcb9b96402c19c8fec9b970cec1a0914a9b830cec1a0914c9b4f07ac1b9c71b0427084c1b9435781da289401380b52f8e33044db83570b452896c219051290507ae0038005144a063c0c9894f03d605b41dd83b10e3e649c1b09919121126060318f51217a43fc11987c683d7001c512818f032612844a7948b0136194c6d395c307821c7c076861b0c32031492a8a3309a61544362818700565574b8c84a1251249544bf826d03d5128634b898083d712743298a3309a61a5c36281e10be2119c6a198391a52071c250823503d626226d3c6530f9e369a1d6c3ad04d5369e32983b50b76119c87e8f1d035e40f2250c5f1043e1282519c48f0916635a512ca33076228926cbc4b1097a365a6cec4b5098a365eae1816d0dea0d8404485330dca365a519c6531b3a16ec3e78a329b3b0ed4512d57f1449365eb8e88410805362e32985f10692172c8674d45829205548054a3394663942617c11911e528ce233879c944b084c72848418b064e6a41ec4032e3920d666089b70a651f3e21695b68f9706dc827479da12206a481e479bac8665a419b478dab3a362a388c0490f351b7e74f81af1f65167e41a87c689b33a243e5902089433e0c76a8e731d223b146178efa850f01243ce40ab831e02ac143446d81ba380222cd5c307931944a0943738f9e3a9c74981bb1f51030e4208f50816702cc031c0631c01)) (q (ReplayFast.packedGroup 6 0x50d414695ff03a21c4c2338741019e372c8ee8f972e5e3e7a253c00708a2143cad697d9076e21b421494350386129a256c5010959129e044821d094251ec00284671b9615cc25393d70ff1174e8368e3f1db5172627495c28b773ce47fe45b3a00e46841a09148819f033c2e942d391be0a1c13c82d31c56052c4058a1b1cdd08660d2828d2dde12d40948218896712cc42083e68b4b2af455c8ab3156a20a452044518b5e11421a8c65306a2173c57d4451800e1fac1db94e3039613cca45871f0c2a1e64ae1805102d6149c045865308ee12241df84510be21b14a81440d85ae10344e54451a9c613cc38f861b2b861fac0b58005093a114434b86af0d8a49542d2813d0056087a066c0c3019a3e7c8dd972f23bd169623382210a1e092c0f191dd095a14047cb834f23f20e6c1c88a428a03030c6ec85cf1f3e5cbc8dd44ad894e12b457f8a5110022c12256c4ad070a29ba256c38503e620045c644a796322af4c6a8a6288a31c7c30a84892a05103616889c90ec227421b9c37307120b5e67282d686e7194c16883851ab627c21abc389055f0e144ff40c39ede46048bb831718b1001e00382af0186001c3f581610f320504b8483b10342122427984bd0c2d0b6e01888f707a1030e00380c3055f13b4b91973b0ac6156c0d041e1b12a196a061c0070f32001c00281e1081a13cca4585270fd61bd424e865301860d5c1da8d4705b65c24aff8fc9033a4b9c25e95b70b7603e4af296b9007e4f741578603193d0d5e0618007000a078420684f30a4e058402886532b860d5c38f83730c164ff4102802b0279030e003800503c2103427985270912058402886f507a612ec26080c300220d5cad284a718de07647729440881b0584baa8533011210a4191802b027d0c8eba986c504050b6e38a81610dea10c4b3f82430bf61b1419195e509120b6a159d733119507860038799056610c40f08715000e1bd432987eb1a8e4b9cbda84bd0afe5792159c0070f32001c3f580050ca6351c25e84b12956540cb7a846f1606119c6e141e183c2194cae182b3081a17c2159c00702c20acc094813c8567194c23782b283e307c47a08f47062a3d22159c00702c20acc372814085670784bae80050e3e18c4159846707820b3c32d882b26b21beca3486b115fd0ace23380ab856602ac7c3831922510d5e47f83c0856702ac18b83151eb5078600383d3002213042598161028213c4a8140cd819a0b4444485cf13b1033652585cf14a1030e1e9801109821bd438a91d88157447c7bd831b234500fe026804b008e3b2a003c005007e001c0b68248800f00fc00386f5000a194c066871b0e2602ac06184c5096a059c1e0957b047e0acc356859505e25102061c653000a1bd4003803f019a1c6c38980ab0186156c25e84b1078255ec11f82b30d5a10c42fc9441134223fc2948562819b07841e0845103c212b425f84b5098a00141ab803f0ca6570c1b980070dea08fc15996dd2ea6081c372802705960b8c69280c5019912b62288167098a07840028357007e194cae183730f361674b26860b0c261c7c372853301125d4c01383c10ca648ec41a445183c2570c1ab803f000e1f3c0d383c1097a194c0028373047e5d4c0d3802700562c842ad818686e710c49b24355818a084a1a4c6c52b86253c269871f0912182cae0859c83c300fc003800503c2131425a81290e2a1bd416d8c6f074a5bbc10c42db8e2a1bd42bf86ad074a5cca13cc037007600d46fa41e18e2a0d5c01f80070dea001432980c3097a12c41d283a710820dccaff81e108622ef20f0c6f530ae0744044808510090746ba9959b16d9030e00381a6807f194c2378005007e001c0f084bf033a0b540f084bb03a200fc0b681cd0ca600141a49533000e030c256827883c3030c0038005007e05b40e881cd0ca607841a4953303460d54293827905ab649c9fc4279890609e41dd871b01ee23c4143846707760d8411082d5051a306c04c81c508a21cec469877711120b6c69785c1073627a2256c16d000a1742061c005007e05b41dd81d1039a1c4c00386f5093a194c6a284bf097a12c425d83492a6620f424180c30d5a08ec6a9435582da00142e8853286935f5cbae41e18986069a04cc71903c100fe0e8871b0ca62edc0e8871b000e00fc26184bf034602641e0871b27f6033213cc5c904f24874205920e819b03344878e8c819b243c0d88f04816706c40d78f00813300fc25f8d42807f074438b87130e36001c37a8653034e067425e84bb078200fc2189293333a1d2cacf94830b4a184c04c84e90b660b2cc2988348133069c25d84bd0b4a1844258929913421bd40ce80050b7a0f440ee803102fa0dca01fc005033a069c25e84b109760f040668349093a5d7401f84e92e7e069a01fcd8907821bd43298483007e039cbdc93bb05c60ac43178287055a2a94b7a938f16062c1c651403f807e243c04c800a807f36244878d2901661e3401f87568693194c6c584e9039a0b2c9fc83490e965c44a4185a5095a20d21a4c49d0a020d5486483490f8d362e37a849d0ca6362c2189293333a1d2c4d085bd2532567c2d281dd0c220d541e8803108ce02348698e2121463f3413b8e2c9b171274bae850109060d546c587c6819b03349fc8dde9b3b013483340b39a5201240d881af01f602cc7844d978352) (q (ReplayFast.packedGroup 6 0x1dde7c48f7f062a3d723b0c9bd2e851d762c982068e973c9c8844747a3aa111472947419ade4302236c46d19050dce1b990c08e773fe485c4599928a0cd22a6cd9b0b32189a24dc54d30190f3e1e7849a87970f2c24d4327864e662a236c0dd206d018e236806288a3114439d81ab0eb91cee75181a91d111c66113915a80f301e47db8ea30376420a03cc71900f23a2238cc1b9036a408236fc07500e214ca317ceb70dbe06ac0d48e848c2f20dc30b81ab035239f230bceaf036a3f0a228cfcd1d7206d482a413788a204dc41390588a031ae4a1b4079836e3c0203bc07900ee14048c445e7836206cc7404217abba085a2e9cfd103763af22e4d0dd1f9a06dc82a45bba17606dc82545a5800e14aa04dc09b017116562a4855c8b270cc4516832c8a030a848a144ad8d521a9c61744a7928a0cc2232c6d30daa1b4459a445980923672143cfc9050e1cf2228c1371f7510363ce874706e50e0ebfd88ea86e7400c0d490708693308c68d9111045e45f2191c0892b7d0c3e8738ce91c52321216bc2471a4d01e603c807685a7055496a42c98472354a14ac60d0c3e0a52159c48b2ff6652a140c2810512189a145c60d0c3e0a4a10cc6112961051e30598e4819f23dc22c40cd9b12051a061d5c30ca263fa04ec1d70409001e00383bd000e05ac0e180050ca6114406784890a4e02742ad84bf097a12ec0cc818d1cda0efc1db81cb0186129c6798c450486179cb1d828d0c16184c99e82c508ce032405586170ba5030e37284890dea001424e828b018608641bd9349267a4c0430993fd18de033210cc28b0dca149c24486f50a1e001410c964318de15fc9fe88cb0c16184c18782c5018a119c2e98dcb07060dca10cc49d08ce16ea061c28b0dca149c24486f50a1e001424e826d2c9a5bbc926828d1886232c3cd889d2e662104064846701f2100c2e98dcb06e61404169409d800e0edc003809d09861314067852702d6070c2878653018616fc25383bf039633cc62285e72c76182c30982c519ca119c32b88330e6615ca061c0cf000e02740c481950252130c26286e5091211440e186f5000a194c14580c3077e072cb8c821906f64d2499e836b2602184c30d93fd0e3e31bc274834908ce372c2e988d310e9086637284890dea0864637857f0565086614598ed0dca1bd4329975d0c5e119c8ed82190ca2522c27482c9018e4eec051862706460042164c2c30592014c312826104ca0b6a10cc0c90ba6234c16b88891a5e0a7c20683570b9e3c7a061c6f5249a0efc10c409d819e1b94293848908a2001c0b586f50ca6233c1df83b7039663b423b809d19e6165412182210186129c36288cb09a634b42c981a511865eb423283772a25129e3a5984c85071b14a0f40c38396127444e828d0192062c2338dcb015616944d3409d8ca6001c067852702d611440e583b708ee63b41df88cf0912070c37a800505060a2c23380c3034a55fc2e9809d2c86372c16183730b920e0e0028382813b194c0e58477000a02ac25380b9004e027410f86510591030e329847702d6070c2878005093a062c9fc85bb2c863f246e582c301860dcc256838387060b4420698d513b916ee05584a700a6022c11080c311a627545c489d8818716ec061461791a610322e4d33d0c26186c62744ad82fa05e459081ff040a01cc22cc6c5283e00c2145c5c909050a0e3298007019e149c22881cb076e11dcc7683bf0dca143c2338617050651ec926817d02f20c2c250817103164fe49d783d32f26182c31695ff140a372c672828b2bf23762145cb41292e2d22141c00708a2033c29383bf076e119c30b81e30ca6072c23b98ed119e12242878005093a11640d2957f016a0a2c141886d095a119637a8465307e1c5c313445988ce185c0f186530a4e072c23b88cf0912143c002849d03164fe4bc98459095b65a4269879b0d5e3f24c2b8dcb095a0dca30bc6530a4e072c23b86e502d61bd4002849d25ea56a414680ab0e3e062cabf84e910da120c4d384a700a6022c11085a5043e096c1478da106fa0d4430b91fa8b4b31648058eeb036a41d2253c24b1b96230404544598dca1bd426095a52b3e5cca10bd833042d0dce80b8ef503764722191cdc31a26332c62840cf819e001c16583b7077e56b4a1a80890192031c3288027014659aa067c00702d60edc1df95ad286a10a4211808900ea5f64191975508a2070c00280cf032e131425a8129032a062447483492eaa143c1e486f5043a119c6e584592eba4ff4a2086110d5a5d0c38991dd232e0e0c1b982d1081911662d291db0ae61fe49ac94b906ad0d266cf8b21267a189416d40cfab5a50d421480892fb2001424e83490ab606640c6856308b20874253975d28820dec2338dcb019e47741c182d1138e17ee1c289dc894f081c0664349ab5a50d421480892fb2194c1a483c9000a081c24e821d019b119c7e48dcb015603321a4c6c517520d22191c00702d65d5425384c332d206240ca84b5098a065c22886f50a1e001416595ad2fb20efc1db8089286a0a343cd832303a222740138713018a5ce423387411e3a47ec0dc9092894f001c25395ad011250d407285fa8c2f46ec19d903e8bf70324063889d004e086a253c00702d65d5425384bb32d2194c25e84b11cda06642ad84510dea143c002849d2b5a0efc1db886d0112) (ReplayFast.packedGroup 6 0x9a408c80309c073a9484281bb1f7138060dc8df489f709d427d8512999f03f46674dfb914a554c2894df78c22186433b45e1801a17826facf07210e06d48134df3a12e41140db92029be347fc82081b7212937be0a6815302b23cba6f3c0d901a6379a6cfc14d02a63cc2155c40f083a47ca0edc1db055609aa5c8cd9f172137b679081ab212937a602580471da5333e18b8cce9bb7376c0d698889bb7421c0d98ea8801b376c0064de585d65ee2006c00d1f79378e0a397ba9bc3184c30d86769bbb414414280272f8d376e0d681a9204d37660d581a91d01374e0768281189d0026a6780089b8f3d9c73840039b8e000c2b28dd09b8f30b40014dbb84ba66026adce231c6a37aa69ecf07204e06bc871497992f20cc267dd01b20fe06a486b45d3985e174cc514c5d8cd60f02628d095220206a48204755829a1d52519c87717b91d560ac8fc48b0f05540a4900c8007161c001973b0341043667d810d1b75161e00181a32afe161a2f0d05b036e3f4a2c3c0030bc226aa086c56b1b8d000e00185e11a3631a40d3810d02fa5dac2c3410d8bc2000c68d8c69034e042408698fb0bc2000c68d8c69034e161eb9d8b348007043469e846f021a34f41798a330b0e17843aa977300051d560d3810918b9000e33782f30ca609b40c79235233e441491892151f4a08cc0ab80dd083a00ec25282e126ce1e240018755023d178608685608b0f043431585650cc2161c95793411ab5161e08685650cde0bcc329826d18a2161c6ec91c1246a467c8829231321608c420e85e098a304342b286610cde28cc179862b0ca609b4c5091c11ba648d48cf9105246248540aa823118a2037420e803b03ce4d9a519c10d146634f2265c69d099528ce237810d146634f62b08d1a94670434179862b14660974149818f1a7937668e092350dd648c2519c62b05e6376c3628dd91466133a6edc2f30cc2376a69ecd3d034d376e31588eb1a5e13346ecc18f02120a4c12f81869b97372c6ec4d8993de0e44500410d821a36226ecd4af162d372e1cf8b169b6727f41c48acc9033171c0f940958822485a049c095012620626d3ce431c120cf47184d9f836206cc745410d821a11ba6ced101036241026b7d045068245ca62ec1a72b960a3252acc5d14a932465f08c91157d2cee59d81d3181516ae0ac85aa98d303bc04d4ae382963f3a540ca810a3614445494a819512145c5404ac38d761ae435e8ae292df3304add410d927a0432428c26307465e220efc96504d6077c02045538a36656a163c42708420f420f7c1ef008109261c38389158504366c48d6f0492068c37b8ce52e2618ac179866110a20434a2d896e821b068409a810d0aa509266c4824902fe05ec6b786f7058e15a4b8997fb23ce19d433486610cde33940d395cb026a334cbb495b12c123984908913b199648ca163c24902fe05ec6b786f72c7215a4b8997fb093219d43308ce5034e04d44a2804118d2075c62c93bf058d09261248d889b1702dc07b42499b160bcc31585692e261264a2d825b04920a3a6c5cd8905e619841e0862b02fe05ec2b4849904b64ad414793bf18d20b1a3fdd8810ff536262b48d1a9adf35bc67f42c7858e0eaa6b7c17b0ad2346cb89813f0916154468d8d5ba77e2cd26a3d1fd23ee15ac8704d458d6254da6a1c613058d34f6bb984cc9a5f581cb39867698a35cec62881a09a5b46145ea85170a222fca257d25f26b212ba692d1e121aa15ac8ed4d1b9a364412672c66119c9346e915856b246133fe24585538ad2154a672c66901de313a66fc5112f090bbe9f087f12a7504c6095813100620bbca2d4cdd9d7e06ec7e94c598cc2316264fd95503a62fc263fccdd19fa06ac63f4c9b8dce58f2641c45d178d20de41b829b053e378241bc8371bcd3206640829b053e3a52640ce9d053a418a637c4451b713166334862698a31004475810f1935310e7d68e99035e41322f5c431085a19da2dbc6470bd616da3d1c2510f4530be61781b1035e3c12617d02503663a32611d03d036247e2606c0dd01ae38f2604c42d2f492f160088417081636ca5dec5c327012ede36786b72a5e0d3cb1942f580a2013c10942ef85de0bd40454ba997062a649ae8b3e971b117439642ada7760ab215bc2b724fd2db629385292e612cd68829045035e3c8a469d7970e0112de25b88d295f72614b8e4a77878a102c1fb4a4b8f820fda509ca131d4206bc7da4a13835606a474349ab9356284c7284a4399fe337c0d58c80947712ecc58422f845e08d47e48337222128b63299892881b10343e74a1ba12206b48fc4a07b07a435a361c14f0d8526ae0b889aa940b34f4503448d84465602141c48d050527fe1188a3a8d031b1434049e9910a30324e5c1fd30092206322888089f300ac27c46c980721b224dec03729dd269e35e8c08931f18cc5e2490f8dce2812474c257131d237e5a8982a91a73b6473e81b71d2d1506c5b85411cfa06c475748d187420e6452a48c3b1b6441243ac68f315d0d2653b834890830cec19c8ff0906f0a74717483580aa00c447b83c709a520ce9158e63088a4852414c8d110522e6c1c78b54905323445584827b2aa2cf2402c15502924042400c60b0c260b123e7d1092182195487e47c78f8e037c06e91968f8f430407090fc81a3037c0688f1c8f3b460c8f4865523b9)))) (q (q (ReplayFast.packedGroup 6 0x31845804c8b833a0ec416e861f0c1a59fc638c28f2aea26f45804c619c8e345466349bd9c3606b40d98c6093035a8c64249139302347c68243338d520cccb2f89bc91bb15fc2c0891311b930967238cee93f735cc1984879802221e46e148dd8afe16044fd45c5870e171243dc8d71afd12a600886a90afe1614aae819510f6345c2548c9c91af00442bf8dd718ae332c68c42918c3e15fc306829132f62222460cd491a620a7463e43b380aa014c02886a90afe160457e83332dea230446b88dd076630946b18d8518e2328a46dc8db046a08a469048db9ac6089c69a48d58afe160446a955911b5263630f860d051e00441e9857f1af635246ea8d1726aa2632301c0110076073c441860326ce322a65ec13f064d32ce1388275187d3236008840b082636a263ac011007633f46a596891107053c0aa8c8c90f3111462d40b180220f4c0e78d0b016208b4b47474998ea32cc4e940b19d8a004401d96f91a1606a40488277197202c496c87490ab61cf4441817710f132e665c856b1979163e76280110076073cb5196f91a1603f408e87570ea61db42c7822d2ded163e2c78738937b389467b8c85198e3b0446689bc9a2b06b4b7c4ce399c661fcccc88889a0f01446834d13852a00442bf8d369a1734542b58d12989300442bf8c491a1640746c24ce780ea01bc2384c3d839e339c06c8c3c99af13f40a04c7b80225b142228cd698f35bfc61e4c6398c631e42b58c7a9ae700441e9860d0b0a09040604cf5839e33d40708ce69a0f013c1934119823201841934d039b560042678c0111ae611146244ce99a0665d41158d06994f33c4653467399d219cc67b4c75809a011c63a4ec58022104c20a8db69d875b5cb754ec180220f4cb3e4d3799c633b461e8ccb1a0133a60ac815719d1340ecba8d36994f33dc0a68ca6930308ac1128d0288f301d403784788c5f284c30b8c430c5e08c44c0803b28193af629580029d7316a44ac4eb7a4fe084a364c2730d913ad6045992104351a8e30a860d0d453ab603a807310b532be6578ce90296329a657c14902aa32ba753c48b28ea39aa27fd23d269d13de27f84f7112d2dde3588b769d4b012c02390351d9a15ac7674ea3a9522c5a750c62925713a7e11a8227045a443a74ec4bf0a55284e31784150816284c878498182aa2602351c4ed0d453a6e37b92a09d33393432a81ea8ecf1d9c3134e9394c6145c52d4e918c524c4273fc41926cd26060a581591f9d16ee4c085bb1f851a8e2f586a29887310c73f8eb1036a3f1273fc1ab035239fa3e5ce911d261f2c7e347099e121c2487245d1810e1742365c4bd0d953a567d781af1d353a4e0d881ad1f5d3a468689015035241f2746c71b078136ae20584151b552b8e7799015036a41f21d7c41b08320eba3aac52902dd161e3aa858715c6432a745c3232eb539a63248566853f0a7c7344e8989125c74742c7630a0d390e7218b86969f1b545a745b39d0a16cc80a833d22a53a1e34b848932624b2271ace3514cd1c6611a87189d0b16cc19d83391fc9370624484d290833704420900e89df1b3c36d84ee9077124428285070dce20ea1a0cf2f1ec20d047bc4e818d56142273ec4890a1133268f4912d23a6334c6644b4f8da22d3a14fc29b053d39e68a9917f053a3bca348ce2509a21a44b924e579cae478a73ac2c708e139be28285070dce100a48dc50500aa246a36bc68f0d2a141a277c6d71699139627784e4956f2adc57b4afb95f639bc9148417241536464c2821e95f7106473a46c38d86364473c475582ae1d524b4c96916c927363738afa939327244e689d903a6271a73cd0cb1cef05440aa8f529ceb104c20d92129ce757fc96b92fe9cdf105420e920e926b24d47ac83151ef10a7e14f8ec6953f171c2e78a9e9cdb455c8e682a11ded39ae24584ce9cd3450476b4e65ad2a0aa272fc29f1501343e22e8bb083c307842b84baba89a343a563c45d08ce2eaa55bcae1158e074c55b46e18a2e1b825bbc5c716ed396e98498609caf47742b590d69ca70d3c8d34c218d6e1b823edc5c70fb518fe2bc863f184138f636c8e3c9ca31ac435e8aee9c7b1b6c71e4e498d621af45864e43a22a307a720cbdd32aa2c9a71fca0b32aa277a376c6b10dd938f63678b389c771aec3588b70904f209c6084969979225a45d34e398d9e62ca71aca7f14fa655452b4e318c9e08542de4441886e4c621e6c3cd088101ee17f807a8fb749ac3ed8c4c9c5f171ca82492da59624b444b4e218fb6195a1a3d85704120d1a464c69b119132ee2e389c293ff08c465d47bb8f76469a3a8c6ab1c411d1e14f82a1228917863a391de845f27fc1179125045645f2006c5e1001a438a1b0c23b0ea20d826b5c08f1ad538b601b9487114938ae11880d31c51389634986a732ce0042117c233045d38864968380926324c42ab449b822e126a464c6930d521a9c4644ac395861bea70fc24103fd2d9e0f8856b01550eb633a990c814f029c1d6496396e2145c5b345c992c6172270dccc71c3306e46314e179c2e146c2888aee9c2f2b7c28b8ae6813f0c5c19c809e8013002482b90df036e3f3a701ce031c2e408c0da8f029c2f06dc0dc8e8a9c0338046fa81b71d1d368e6d182592ccd3826118960e91b308c446c4e0781b208c427d45ef8bde17b404541d783ae528a1b8d5dd06e2) (q (ReplayFast.packedGroup 6 0x4d402b8193045a08f4076834d1c4a55d4c21802505ee2db4c0b8326847b15fc2c2955d155e1aa419a83bb2dea11aa116c05705e604d402b869b0c2a0746a48872280af004401d861f0afe183411e81d1052630f4202828b13123124659888900ae105c3a683330b16194c61f8c8705c2053c3c38da52d11015e65980111a3a328c62d955b0456015c0a78d8707ae563a0e8c23d026a00441e9869b0d4e1aa4350857f0d2610941988349045a10140e8833704da02240c980b52afa157447984ad1c4a03e44238bc513a60c3c3298c74861f2f14712849d00220f4c39195b7000e33d4301830e845b08f434984250d5204d434d86150d4e18340c9957d045a19dc077855d10363892116d6f50c3e183414786a9066200441e996f11606353c6c28d1d045a09c44384425847a04d434d86150d4e1aa43068693032655f42898405048202d405b855d095a389400b85eb0849144e35486930d4e04d434d81932afa08f430a861f0c1a0a3c289867701de02e4aba80250aba389497383268a2704d434d8615084b1c8c1d8871e847b04d416e84250d5216142bf861f0c1a0a4ca5383350b0217c43298011007608f467896f519d21c841e08121071a33f46a58dbf186e235444184132d11109609a869b0d4e1aa42bf85810d26064cabe8425048617dc2ae84311c49109630f860d051e04d40c9957518fd0d3635486930d4e04d434d81932afa157211ec01107a6160434995c92d4904d611e96e7047a0efc00a823d084a04640cd8191026a55ecccd889105e20b8c0648900826b08f400a8425023206440cd8aaf0d5201040588e9d2d86059c25f84ed010604d401280c7064d02c614a8d130d5201046788673016231e208ccaaf00220f4c5528afd2c0a5bd41da8119033a344c2ca81cf1106127471296752e461d244d788db10f22c1c5818de51a51046657e96052dea0ed400883d3154a064c1a696750e9208b458192ed02320584276813f06cb0094c2141198d4e1aa408c422d9b0a34046b18d1d194633840e78883045a38b21a6cafd2dea00441e9857f069a5d8c58083651a2a61fc5644425877608f21a6d6f9198d0a5e07a842d128508f611e8197052d0cce2bf8581111220b451b8a34852f08f430a861d0c1a064414b8e9d2d8612fc2f5855d31821c8a14bc23d033630f430f860d0526064400a857f0b0a0ccc14b8cab1a060d34339858f0ca610941028201024e0224bd28900884b187c3068293002200ec1e9857f131233a46248cb311124d9c026925a869b08f40cd801503220ccc14b8cab1a0630f430f860d0526004401d857f2d5a203414589891ab23124659846f0ca60b849b3878702ae4dfc66c851318a50a5e30a860d0cee163c30686150cee187c149857f2d5a0a2c4c48cf11ab232cc391871b069a0a5c0ab8cd91b6e1d3c6c7434d8b02012c447888b0b5a224a199c57f0b0217c4337861f0c1a066c14985850afe529c2c085f10b7e064435483330ce60104674829700960f04390838d0242621c46a81f31116200c4bd43338b0215fc306861f03360a4c2c294a703220cac212880d06660a5c3cc8ca6866716142bf94a7069a244a14bcec5187a004401d873926fe5d8c63c99a118f50a2e30f860d051e00441e9857f19c508f6199967500220f4c34d86150d4e187c35486a10afe18342c085850d260a2c0b58015031a066414985fd0bd61a8c14b800f2d162414abc80e5181208140458677191a5724110823d076e1c84b7a8cf1058a32446498cd11aaa216e0a88e2c8bfb187c30681990526070c28786a90afe16042f88405066a26246248cb30ade0ef43fe96f5100e2c0c4eb85fd13a91016354857f0b0a27ec102428b86660a2c3068615080a19dc2f59665119a0672145c333080a163c42d8d73051602d40c985af0959216e199846f080a187c2bf860d051e216c0ce898919e232cc2bf88890a9205c43918595000e525c513485b8326187c306828f0666163c0b6885b09da0b2caba80b9004a32f242dc1932aea0c9a202c3332cea004401d857f0b0210c42f8885b06561a8c11083232986090c0078caf2d16135c24e96f505ba32343958b070f82326464b845d2ef50cce00a83330332187c306829303863894354857f0b0a0ef419882052dea10141db898108b615c43fc93591c4a15fc56149818c2a183433b872316061574b0f8e171b9910162c2861f0c1a0a4c2bf86a906620814b7a858105ba17c467883b70e4204841a68e2500220f4c30a861f058a27245f0969f04910cce202858f066623362a498ce8667183430a8333080a163c33b819d01de2334aba80b9004a0c9cb89813c919b10142c7819d0c1a185419986770d520cc42bf858525da080c04496648b1f3a3439144059c4a16541998ec3033a0ec42c78cab1a06203423784051ae6598c13683112daa55fcb5388cd19da32146128cc6880b187c306828f2aea4dbc20288cd198e386467748cd9d86004401d83d3039e1ce44de875319263344b4f97268b1f0ccc0ce83b11c4a1854354860d0cee1c8c2c783351ae602d42ae84ad2c3e586a2c7c60d033a0ec430f966318e10cce7618e2500220f4c35482dd1d8a33d42ca8c61066259fcb7a8ce90666163cb5e8d0b13025be413880fd29ea233439f4c618afe0ec416e8ec30d5216146458311066a529c13697631302) (ReplayFast.packedGroup 6 0xc9e112822b22190c96320863b14f10c3e1cf8a5c85c3307459f995517050b7621c86fb18be531442a42ad8236269a14ac13926823f4a148d05320aa1114707428b9bfe128c7e6427f9f6611146fe427d9ed65fda11ecdc71ea9039e93f800f01ce0ab211bcb2b193e2dba116d48f220108a63a587411d32195461141d78e0a23420e8c32f0df5073e1199668837f1c3c591415982b2376c82d81b91d7d05666ed90e282a705c4700413b9262155200ac2ff002904aec8f887c81eb03d41d641218d9e2d3a08cc1591ced03fe13f81d6816310a425940578d561ed200ac39d1d75004618b813a801f015c00a807500e202c429a88cf0dbe135c7568055178a01440078053008a004401d83d30afe160465f8d311b5a375411483c50b5225f41fb93550f825ab4395814b1abd02c608c8015802a015c05880ff1baa04843298153031206540958cda82a702c402b8121002a05ac30a860d119e14d41df85ea8243015c07f8015002204840ca8c551e6e31ba090c0571baa00540b5857f119e14d42168db910de119c22e8bb881ff00540b580570afe16042f8999f08625d943298d490656233c6af8189032a35ec66d8e0718a902c602b8c2d1b8a1a844648015024237540588189032a336c07f865302570efc02b8c551af635243a6813481ff15fc46e886f0a3651f460840b18b021a8402b88c90afe30b40908dd50022371420a803b0aea327405884a502a604ac62a84451b7219d46a4874d01b206fcb48894b17d62f945ee954b0e7e162436e80ff284906fe1de80148257015c6e28c9d02a6004425280b11baa105435088c9002a00ec2bf818b01d604ac66d898d01fa101408f80b50ea65b546988ca5064a0ef40628a39076e5f92090c057002a00440908189032a336c62a8c6f00ae35ec2c0857f0be2194c1fa8d8d1a92088409ac0d909f5048602b80110242315416e8c6e8243015c64e85810afe17c400a818b19b635ecb6c8d49077a0edc3908d5f1b2604841cf8cce8257005402b84a91af5005602b8cf9002a046409584d70dbd04ae7568055178a01440078053008a015c008803b197e34c46d68dd5029208a41e285a900c3292c395401580ae04d40df88cf02ce07442bf85850b06005413e8061025204cc018898d016a0812030c05718aa00540088135037e233c0b381d11baa105c67c81cf0076352403096ad1abe05540958081046e5c646988653009623646bd412b80ae233c2bf860d0b0a160c1018201025624ba030c05700220f4c9aa8290802b004402b8135037e233c0b381d11baa0f4c2bf85850b0636e4094813300623744b3a8dad088a315403080b51af6005463e8205089e4d545ae41d180ae33e40e78011007615fc2c0999f0be2661c21899891a92194c1958cf30442090c6af8d3102aa012c0e89367281a65ec14c96cf1181074602b80110816104c6d68cab1b7106fe02b8cf9039e04d429594812986135ccc481bf01161d8c2168dad1b7237445c58cbf0292013400880571baa105c01d85810b0a117422283f318aa1f04395821b0ef906fe00880573312375420b803b0b0216140a2816702da058464e8d5f197e03ec11a86ff067a086c698413580ae15fc6e28011026a146c1ec947d185a304209ac01100ae1a8446481352d0a33e46e28cab1b5a0f140268157039e105c01d88dd0cea3524119806b0f721ecc1ed81bf09ae552c2e183f6837f04d400880570d422324b428cf91b8a32ac6d683c5082e01340e781570076237433a8d49046601ac3d983db0b125abc9f68c2d146504d609a80571ba904d616e80572d0904666448ead00aa014c02880570b0237546988dad133a3ae2058c5810afe17c43508057119200446e28dd5193a129446e405780ae02c408c818d032e3ab403986150c3e1aa42bf860d0b0a4c8c0cc83bf077a0edc9dc82930bfa5814390820105165bd4648411980ae32240588ead00aa014c039801107a61a9c30f857f0c1a16042c28693033249441df8293040226246248cb3111a56c4ab440b180ae01bc03a84710c1a185402b8ead037e02c403a96c3026a19dc1dd85d5023104d603880750a6a143c2bf8723000e260c28089368163015c05881350e4211e209ac057037e322409a85490ac104d668380568163015c75680730c2a187c354857f0c1a161409a867703a2066c0c8932305e60eec10080b083a3183430a80571d5a04d433b8051194e06fc02a8bc5001e014c0228011007638942ca819d0efa4b4c3ab83bb076504d602b81bf009e014430f86a90e4604d438d925503a20eec08c8191064d0746028804f0afe20f465c81af18c506fe756805500a21a6c353857f0b021f5c36f8daf12c2255c4ac85c31bad04d66448ead00aa01442bf858112b6260c4c9882d037d015e09a869b045a18540e88057032e08f2145c0110afe36646258d0d1996359a0e8c67503a108b602b8197045a015c09a869b0d4e187c354857f0c1a16143498191052655f41458295040a55e42ae42958c3e1834149887a85170b7411ec6a90d261a9c09a869b00ae0644abe855d097e5a92116c19b00af08b41df8056845b04d430f857f0c1a08b4149823d080a262446b8c48847b08b409a82dd051508b60cc8057845a04d402b823d05c22bf414a887a85c30eec02b428b802236fc2228c56847b667c1fa96a4845b))) (q (ReplayFast.packedGroup 6 0x282422e87f9108645bc90d8571089e034437f86ee8a5b268402a804f16125e1428b86c1132d019648880650fae2c54027805500a21ea424293cf0fde1fc4986885728d214b424e93ef08ba65fc55687e5243514b626b807100aa013c03a852d19be25423ebc0651222244c4b387d70a1e2ab2489c06524da2442032c07100ea01943eb85350fae143c488891312e6136e358943680cb019426d490587321c3a26dc911009e01540288905122625dc4aa87a927aa1174432921b0e66136c92b490580e20154027805100ea250429697850f52136c9f84065922201540278b97093a01c4011807507ca241403a8071093a14b402a804f00a20194356c1970d59244649f801f003a00840288911124a244c495892d124e2734499930326d924b65f7893a9227156c1dc491180e2013c0288075093a2444296892728b21444a474911893a01c403a89058a6a1f5a227c053009e16a4769844f22dd24060388075000e14d2479c95b110a25aa1acc5c700a60144105983506b23fd2473c7e10e012376af984d491b7122c26c879910fb56cca4c887d0999235e0d193a3034d233e8669011035241e2466d3e10872093c97740338066258a41cc89b27191ed61c384468dfb095c4a284248b8336d441c45758c6e10dc22f84548a17190405f87b4886b1bec42a884d10ae1f5491e873328f1096e12d97cf0c9655fc0eac62b05ca64ac0ea828e86fb1e640d2432f870e271a054c435161a02a44ec86fd159e0cbc57b837d11ce1c841d287fd055251ec9268b2114a20c340b8863925c22b9c0be80311412119ca4b882b0cae2bfc2df83e127f910d6197850a815302a4154832f15ee1c8499f8b0c8153194c391826d0dfa2b3c1978af706fa233432885750752626cc19843501522c8434b869f02e2119cc1f853f15b64c443f7863715fe201c03e86570b822c12466ca51065e2bdc3438ada8dfb0cbc57b94b5065e2bdc0bb86fd2a5a2c3237ec6fd070e27641978af706fa1ff45289527109619fc92747fd8ca20e9c42e46fd865e2bdc1ebc701109a365493e8538865f0cbc2ad88cf11ce2b6c1eb8b0d0ad2190461c8acf07321c344318865247a4c3439988cd32fe1bf492b43d795b61174197855b119e157c46b87fd10aa15c42b686fb0386143c35787211cd6511c154846f2e760f4ca1c8637207624441eb48d7919e157c57787170e261f542f98b0511ab01f4468c72105510cbe4678ae7065e135442a884d10ae1f5491e873315b650dca3c8e170abe2c32467c8cf161a234457384d510aa213442b87d5247a1ccca3c8ada91a3233c586872311ce156c9f98c391b9e10d456d8acf0c821174297839929e648ac901870d038a071c33a83b110c6467c8e0994913fd233e467855b15b61174915872108dd233e57384d510aa1f544678aef0dca522c52894bd15b5233e26a88530fbe52ec55e48cd8d5e493a465d0eb1e1a06bc81744d98a0a1b5c2449933286102ce72680b309b120f60418087011220f2464c1d70d41230681481b51e1122be85d8ed9035641aa2e1c6150b86031a456ca311c51225e8399009036a3b9a37ec489328512ce25984f32955111e22386fc9127157c2d2488f8d8a00c41f08e90911b226c0c494be89cf041c09f97c309cd132e34784ca823f40cc08f46ff844e0cf437f488b857a0754a174883896a109243ec5030d8a0afa43dc15d276521e614681470432368a273c4e702c921c62178cf285a72c1c28d82d28f531ea4747486f8ad646f2424c30d02f25062327c6390b8e3884935406580ca3e6425297848b63193c2d8484788621204045483d827a3a22413c58d03451d560978754903706bc859480d93b2001450b44b389664b9a401c315270118d631a8389070a27da3ebc05127691ee625981428f6b11543ea95408f0f09443588ba08efb078c4564767908654123a9c39f25ba4a123a7c399070a203c418884d24cd1d362b183788c2b519430a474983460684b6781378f3204da39fc4671a1d1ce635e926507124f4236fc6df105a2a9c2e78aa88dbf2a8c54f8aa08d5b06444d546a98d625882353c3872c011a8ec21819c847708ecc0c46a197f6295223cc25d2832064c9b8430f8c5611e2124c3a1061d02be12480ae8127024cb07461f8c3e2ac234dc0bf1e39101631b863908091a4e36a953e8ce739045b446279c7e27c211bc2370551187e5458a7103a62992160c6bb0d722f9215dd3eb05820aea30ec82716fd003e0078e9a89ef003c27b4615801e1d9a272c00f09c91836007892c8c07003c6e94281801e0a022fec00f18b117ae0078ce48a9b003c2a645d5801e22ba2e1c00f14050aee00782ba8b1f003c6ae458d801e313a2c5c00f0b19162600788ca8b0b003c95d4583801e544a2c0c00f2a0513e600784f88aff003cbd64575801e62b22aac00f2fc5144e00797c08a03003cbce44fb801e225a27ac00f2b3d0ca6007832882cb003c0b244bf801e54d2259c00f2bc912b600788488217003c08544a9801e13d2251c00f258d11e600792ae88d7003c3134425801e1ab2202ca6714fa295c0e98a7285c30b8415443f5878a0fda1f9c6b10d762fca1ebc43730d2117c3e492f108a90ece0a18141004a01fc06343ad8c9665ca100c3e104010e76014802f087a20fa1a6c1b320110cce7738ec9067a3a0a195c5bf29c1) (q (ReplayFast.packedGroup 6 0x346a22fc47d0af21b743ee44478a2e48ca1acc029004a02d41ac43df8f3206721a8c35101510e3e14695a90316155a029c05321990d1e0e98b16868704ac1ef902284f70e64434420993c2655450b4015964e08245ef855d002a2da41a1872117ba0f545ed827b15060e441d38bdb173e1184517427b802a2da4181838f0c72111c1c38a110df6119c42a88070cae16fc2e794e517ad082600a867280f7096423d4015802a20fc13d401584f601ec541801517be1c8422f8bda802b01ec5418ae1164e0e6c17f8bdd1c720d3c43087970fea1a4c00a8b312a0a04e45ec82090b7e2f2c27094e084f701ec5418a11049e2f742418bdb0c720b4427a8ae1071249944e18cbb10aa16fc2ed85d917b21de4403827b0cb6036c5939265109a48f4429879700f62a0c36a82ff069e4cdc39c8bdf05720d1a27ac07b15062c9c2eb87db17be13d45ec448397ba0f5403d8a83164e0e6c3908bdf285238e222bc3bd076e223203dc45729b22f7c3908bdb00f6120a22bd4d907461be422b44e18c8e2f6c5cf80bf09c24a1227ad4d9060a095c37c83a50dc64a64a5f863f09ea0f3a2ebd4d915060b441278753173d117e5cf80bf074a0a64329924d164e503c22f839b08de3c02270c8630faa15d222bcb2715c21af4bef838914220b8c03683efaafe21e203dc3a516422f7457086bd173e18dc2308b27069e01ec541826326925154328811502fa48ec104980f17b22614b0585bf1da2195a03dcb270c6e0a6405f839b0c9e2f64be8807b07de1f4c22b448387aa2f7437d88530fea1f7c5e588770da6175c5c485bf17b2120c59383ef09c10d0e5b483430ce62f7a1a1cae107220d0cbf08a8286871af41c2830317ba1b541a788310f2a0d0c104889d3186284241fd47f17be31045eb96c72a5e2c9a417cc0d2182036471147cf8ad61f3a40dc419083a4872256c61b0c2603a425646fd8abe236a00ec01d0df91fbe00e88468fd3007461c47e5803a223a1cec01d07391f5e00e8978852f007414b4169803a05a23dac01d1d791eae00e8eb48c1b00743064371803a0dc23a8c01d0ea117be00e85ee8277007409d4131803a04c2001c01d00051d8600e8760894f00742534599803a166216dc01d05b5033e00e80ce80af007402b47a9803a2e02397c01d1a7d1bfe00e882e8de7007445f46d1803a219a360c01d1a21192600e89288c7f00745ce462f803a2d422d4c01d2ed1167e00e899a8aa700744cc452d803a2652285c01d1321126600e88e888f7007446f444f803a126221dc01d12890fc600e89428773007449e437f803a24e21acc01d125d0bee00e891e85eb00741bf4295803a4da20c3c01d122d060e00e8182824300744864105803a23fa045c01d11f901d600e88fa80e7007447c4071803a23da037c01d107d019600e92be806300740184063803a022a02ac01d1171014e43791b880a347fc2b591f8809f1184396404583763ef2011c64908d5008635d8552803f49e4383401d99ce019400e801f0552008438d802312e624ec333894d000a64e405440239342265c02a804f00a2157c49d896108c20fc48f6903103763c42010c723003f00740278721136224ec21b845d003e2474428850b1169007e21b86410a5e225421a86790cf61ae435e8707130e02a44318c77329222d200ec065008a01c4037807300ea1c8c622871b13420154029801f003a0084011810500c6264c3d5845d245a48642d4916c80c71c8c4d0871b020a01c4037807300ea3114480846700c6157c090898f12650486358812128e22562090c04f00a2171c8fd8f1f037640fa082c6b1009e014408284670df6215c3998571038602ca082c01f003a0084011804f00a21eac151845d087601e2031c56309ae01bc03987230e261c6c3588053003e0074027818718e611ec244810500c61bec0b8859f109a5014a3d8d9505f614f403b88aa820b013c02888f3128e30bc3f44063809e014417a835908c201e2022c065008a0484390829500c6041214ac3b900e2015400f8075052a0dec34f86ab0ace15a40ebc55b0e5d0486029804f31d1041635888c91a8a0482031c7210d6201c40298075326a0ee4c67855b0a6a075c082806283af075c6a2443b803e00749a54045808a0192090c923117a240c44c83030f69041628d8923117a254428b82532972156c08288550c7e25da031d437127d01161d883b5076e1c8409083b9009e018c329807100aa0114011805100ea0eac14c85670ab6152429a83e50c5d048602a8021009e214421d86cd2c7a048221dc295071a1ac4a84804f0d620144039890318860d3c47786fb04ae5124182889b29ce010442989512fd6046c309851b31010a56c3e83b8830f0154028869f1d01041602a8051133e259c2448f6280cb01944d0804f00a60144082893306b2061c48388f506f2228c1058ed310363fca0c3c051009e26ac038801f003a01d41b18187110a249c47a8139052a40f42b5853304590d664d0893300e201bc029804f00e601d41db83bf0e420b0c49d8c45126e23d445186b106b10416032810513420154027843b1e2a3c74230872111e60fc44c9443b809e015402887a9035e06ec37983b7274d04160328055009e04145849784820b0194296804f00aa01443d4843b1342014c287814d0a0a21ac4ac857912c21ac429086d1020a) (ReplayFast.packedGroup 6 0x104c20b8d751ae2360c0248c8f00ce03a40d78c6c8093004c65880490afa15ec07d8725035e0234bb58c6c80cf004c658857d0af2059c3608cf31aa21e946914061807a33ac3d9803b002632c40248067035206bc0d88ccd18da35941f58d3901ba01ac11282330456348c6c1888b1a1100f63db803b00c2022c6ba84a5007a323a045c08f1ae2022c0758445188d022e0478d7102d61ef43ba808b00c212743db87c1007615e404b8d6d2ec229da04bc7b30f7a004c658804900ce15e42bb84230ec6088403580d501c231b469c82d7041a0fc411f8d831a4635441088d08811f05ac030849d184d022e0098cb10af210542098417081635d46b88d831ada05ac079887102d2204c6918d51091a3422030c7b30eb6004c65880612b3a323a030c7b7007600f60098cb1009215f42bd81950312311c666809102061c92009c08b007a21ec66680fd002635a4033857929c6135c03087c314ee35b42788d75094a56d41ed4061807a21ec66680fd002635a401d857d0af61dc41ed8d7509e235b40268d790e4e02440cc8c46807b33ac3cc8c8f002635a42bc803d1aea1054252814f1afa1edc3d987c10eb65c9cbed8ccd01f24d0469984d707ea35b201ec799191e00f46b880131ad2019c2bb8161085a4b9ca5584f101f235b408f849d0a69004e0308d71002633ac01ec56b1aea16bc6be4013811e33343cc8c8f002634e4619815d29c65234016802b004a03c46c1803d01be3544253876d2f7a1d5c04b40f1a9c6135c0ae80131a7201846b8857b0af215dc119841b0caa177440a87c11afa0fdc66b8d6c81bf0094015802d191e30cc01e8d51094e08c40f497bd1a11025eb8a8d08807b1254a8e803d06521b9ca80408f80c235c443d9709011e33aa030c0611aea30cc97384b3005a1304cb14061884e004c69c806701e233ac04b80df0f32323c083815f1aa201846b683c72b1635f2030c23101ba0134207806125a6135c3ab8511028603e4bed40618af615e42078060820f1e6403193b301de067206fc037006a323c623815b01de018a04bc221010a02040788ceb084e004c69c857d0af64ecc09e81410f32333401280f90222323c06f80371aa21cbc4788d831a46107402580c718ce31b404b872481e3109c0098d3900ce15f42bd815d129221ec0798221199a538ca468799004a03e40888c8f006e037c6a8872f11e2360c691841d0096031c63680d3012e48da06fcc8f004a08842bc857701be360c12188711a12348c18c8c0305320a740628c6c81bf323c01284d7084e30cc2bd8579083a055c40a88170f821da41fb81e91ada35e4684859b09f1022e3cc8c8e802703d4045801319d635c4047c56b1ae9004e0458ceb077635446b880670afa15ec0b0842901be360c12382d7052a31b40768047188e00d404780f1027e5cec07c8c8f0026127429840f189da35f206fc16101be019c2be857b046a106c0788d09047e018c69380ed18da311c02380352b9e023c0a285250e4903c611a8039028a5c7cb9d8ccd191e0fa40f4408b877635440788d7508521b4404581491b061c6411f8d231a1252ac01c85790aee041c0a282110f8903c6078815d077635446b880670afa15e420c8411041a018c6918221048e08fc0258d831a12055c01c88150fce1ec40358765093e03541078c4718da0a64b544411883205742bd85790856107c6c18d6d02ae5d3c40a43db882a053a0f4c57d0aee0c640f441578af215dc3758235083a177a0a7c57b0aee12941ed41498472022a0a2c4f11ada0134033810708225dc2083c57b0af2135c2788d6d08220fda033c5f319d60524658814f191e041c0aa8d5102ae35d40338145186615ec2bc85772e76139caca84d7093a130c6b697171ad117ce1de8d5102a2052c6478799196114367c88f3d036e3cd2283cd291e95100e24485070a1a149c20145db874a18322abc01f0cf250da29fce5b09a9004e00996d0891f123c186842489eb09a40be933c89b74d24c92933c88731c8426d86510aae119c21c8b7b2972263c42a81f30dc613d45ac44398dca2f342ab843916c62e1433393e70bae2dc221cc6e50aae119c32894b910aa214c426885709ea1e5c6ca873316b648fc2b8843916ae14fc00281ad03522b043498b0e8aaf136c14c8b79123224541d398bb055232dc2378b6117061ac4a5c8aad0d06282442685210a461f443fc88431b2a15c4cab81c3038e05c45e781ad035665442e493b1230e18f415897cb03e5138624898e10039136e27087210552176c26b84db0bae155a2edcb71150a2d8a2ecc7e12971175e35e86b101520014154455796f64fb45c244cfae7652ac0a18141118e133c266802d010e526a27ac80700fa2064c3044db89b62d8c2ab855b09b613d432883a70bae02a435e86fb286e2154287930d0faa65fc2f983d303e6132c46a45d78ab6095c0998ea70256069cabf85d28aaf156c26d8b7b09eb122c372978b0c9202a45b186fd0d7a120a26dc4e109b61f345ac44db89c252e442a8807261a156ccbf83d309b6143ca2386c50dfa2dd4c31872116f11386a5c88570e66145c2b68721196d137e53784df14d2145c358943714cd137e53784df14da52e42338855109a263c91e81f30dce299c4d18a710c9a01f226fc4df0e4229c226fca6f2a3229bc4d18a668907143ca1b447b89be))))) (q (q (q (ReplayFast.packedGroup 6 0x137a217c6e52ff60892181c303072210ba223c8310f2a1a4a217c4851046150c24287f2884f289c3178c0e853f0a7c73c431d8c7218dc5224153852e0c72022c1531bea0114754434d8ca24bfa0d7c1b3035a3a5a005c00b035e0d32208d0791dde06ac86643f18f3200ec2674375a51e17a42f1811b066d036e32586772f763a8424a40d581aa11bc06d8ebf01a619d486040dbaafe388c06d90fd105e19d471180db08de43f206ac0d506ea0b8c3e3437581a243f406d95751c45035687e80db1c465b3c068c0d121fa035475f4353831a0e0a19ac56b0caa48ca161c6e92181099e1cf8399162105960848164848f4224841865520d507be18381ee84032ddc53041fb990241841508e9682cf4ae4161414f82ce053c5a5416782ce1c845a34183890a2eaa0b3c14f16962d2435881830b4a059c2af8b1f27ce2cf20b3c14f1696060c2d286e52916059c52f4183829e2d2c5a4865302ce297c1d381832916570c3728b450be22ccc2e384468307053c5a58b490d622c7c9f38b3d0abe51cc5994167963e2dac5a4414f829e1af435d8ab916522c7c990864108ba2cf42ab850f2bd1053e21a8b1e824f286c87e41218cbe199423540ef83f6041c031406f860a1ffc12b86f906f64c8caee859f0c4a01bc38e842481b303647f440c1a77e03a49a280c88093115c39080c10092000c090889b01de0484b1c87210092030400186690cc2049c2cf854b0305049e39080c10ad1048639080490182000c334866f060a00641d8835d259652fc590826931560c14077855d066a05e401ec03d0061046e1af835d00c503ce0c4841081831c8418280c126464b2c0a780490df253649d986610cde19a41d885fd008257fcc2297d50a0a154c2b340c18cea03cc1db83050c2609741338257024203cc060826306ea1b9c13481870c4a093402486f92f5e068c0ce80ef02361e640998127107600c425483d107a662841c686cd08b6095c10086bb02ce542446e8bc884030804a848d450cf62a245d28247142d08065d38a8b165e18245f640c1811210bc21380c106a503ce0a794bf2766098c100826704d2061c312804907e206040bc8031058e018c07985670a0a0f1ca2e84a58aba174a1f8d4bf060a569c0c488a704820cc214bc7471da60a6c770403d807a03020b3c51b0ff5053e1af812d113503be099855c809310b41828167066205b419a824100c603bc14b82570df2309cb9685330946012427283f1094a18941348267095a053c0188179297d12b601e83d0894b0c1464a8330893f1894134826705b5059e0b38133184d125e1369642892b182c6a1448f990241aa11dc08104750a4e12c82930c1e21e2246d1f122420c6c8d2441f87e209740c583b7267910660c0859e88273e9418b91c082af00d40ab44118322000a207c231044e4512205caf916860d3c60f43fd8b5608b21fbd81f098a220a1f8c25d26e21c8c0a383a507e10d461a88e6487eb21ec3cc81a687e362d4a3d43eba67a52fc6cd43e995622a749f78a9487c7390c00a408f85ee059c37982f900e6023c1ed87210cd615a433183e305e612e42c684291065023e1f1816700e60bdc17c82eb05e60efc1dd83b50cc61c84335852b02ce1d8c04786210c4a0fa427584e30ace19242c688d687d3480c4648f8524a9023e218842902ce1bcc3b183e909721e64235858d10ea235cc71889101fe023c02043e982ce13ac271856727561bdcbc8817f003a61521f1c191077e1e641da821280471bd401143db8a52149c039405180a2438a1b8d4cd07150d068e6901903763bda19ed0db1b2e407a19dd287109a365429c4339ae76550c0ce432f8b7a5d442dc406f8a8a01ba104c20913e50c768b0918b053a3c1a18cc49707a10b5e21b8253297a191440f4247886e52f4322985b0fa1090e0d5907e84574c1c74f91b0844b1bdc27041d58c960752083c6c5020d03ae04480ea84231adc18e420f8dfe641a106c40f1035080631184ac83d31be4247416982da28ea0aec28d1991027e025809e82af036446c40b1898202c2098c62b0261053e1ba83708293011c71541458a9a081a0a1c17d006105060ce8595034d047e0c08566822304441c485fa82230cbc559410787c617bcc7141038912149c1fe8f6281bf21ec06f40fd94a60e244e240fb868203ec7b2833d1e6103ee19d83391e55019e420806681e30e841cd8b5481d71b141f197532eb9038634b888681bf0dec186948c812f24d44f3408f8d561a7c74287a6811b406c83f81b7239d022e09e8141092a04442c4406b856249fa033d15f1082409419e91ac80c30ce4b6f8773113d012627984be807b00bc100403b891221f2009c013007635a4213803d2c9633aa009c013196201246758d7d00c235e42a481b12eda3592030c04919d6004c0308cb0809301246ba803b1ad2019c25d8d7880cf00ec6b480491aea05acc584049809233ac0338ccd031a35e2033c013196206dc1db8d64809315ac6b8403b8076019c6ba83db191e01240338d75007635e41ed8c8f032e00f4675406780ce35c4035972b19d501ae033803d1ae1019e2228c471af2019c0cc8cea80cf11146238d79002632c40c9806183523332024cd71088a311c0cd8d78807b004c65881a9035e3334bdf8c6c807700ec0098cb10f7a1edc3ba803d19d601842048069082a) (q (ReplayFast.packedGroup 6 0x20943bd8043189a0a9cc3991cb202a196c11180bd029a6082288ce510b5d013e02782a887df28841f782a9000a2f4c5d685ff0a7e616460043ef944214441f78c010d721c842d78c0a8a2328843908c0b0a222f4c3178c010d7216be21a8bac8a230bcc31586bb0a22300436385bf0cee1afc0f192f48a2363f4549884516710fbe33794e4875f4d64380426f90da0b8c1f7420da83a5454a0d4095875e02541069228835f22bc0d7904b115e06bc0dc8eae849b16bc2dc809304de093437186e50d3e16f428b8511169a2cb43f494551682233474945bd8d3e626c37287130e2a47fc1bd94cb208206c40dd91012c6e3c822dcc69f0b3909be37285a504de16be372869f074a0dec0c085630d3e0e941bd86e5049a5154a658b210dc6087c92a87210b4606340c081710b5e175c37d846f0aae21346ca967b0e7e02ca2d7c3a50dca2c8434f837b28aa532c371821f0b4616b60c0855c8b4735bc901459d874a51ea1c0ca93017e2eb2173c557281e0e0216ec08105ce61c2126c6e30dca1a7c1d2947b0e4209340498a21143a287c16e989b13710b7610585ac849b0e9437186e50d3e093459c8c0728aa4954549836f04160e6c3899160849b1c841d286e30dca1a7c358859d180a515492a837b151e09340b881810c720b745fa459d8d621c84372859d0b46296c59b863905a2171c98545a38e4216741d286e30dca1a7c92a837b049a0dbc0b881810b462a441cd820b0b57457c15191608b471ac437286330fb60b74546459d8d3e626a2cdc6bd0d722b222c4c0b7330115fe2b385428afb146c61044d9800e12061f884d8852b04cc0e481cb0fde04cc0e484e10396120414a457b976a02fc54e4269a8c660c499e837b0c3609a4186890e832b06540cb857988e620ca075c1cb01d512d681d88e12059127e24f933c864747448ed84451c9d058e8c59087235e381c72a40ebae7606540c48197076e31940b185332fb25d5429584c5096a04cc0758569106503ae29597d90646143c2d29435077a0efc07543eb87d64fb460a43eb85521b4ca5c884d0d52365441693e1181d03ae39080eb07d62ee45df8ad9105a115440185e087d7175ca1b40eb8e421bd4b2685a301d61674b2183eb2882009c4008425018a3a8c3898df480d301a4290880a8aaf098ca3245138a265d022a9c3ff1ec501861508060848f01e425b8655048e154c75581b70bc9154e0dd81b91f7d091e25b80790caa2304123427d804e00ac13e41658dee62340b2438f877e0e3a09dce231c1a06a470a407580ea518c09d8381087a10fc2a8c30d0061153672b80510a7b14f49c240958836107404a45459a4a152472b415d8ac205722a1c1592afe0f7c00642b7aafe0adc0a34313831e26aa159cc050b9e2ff2011d3eb277e5dac237802304ca1bdc2fe4023a7d64efcbb5846f0ace0994334802283eb5fec24582570b3232a40fa82b28027126c1c2956710a61f7c00994bb070a559c42b873331322c8a009c49b070a559c429847d0a221b4c00983128937151405486b10a86146c2a6849b15991536bf88ac08a8b02a42a1851b0d62074c2a28abb2fe22ad22a2c0a9093712b4390849a8a8702a4256849b0a861b942a2948b148e2dac5694545815212b424d85430d62157c55b8ad327ce1c84572454381522b7ca398ad2895b02a42569551156512b605486cf0d620e64a84449b95a22afc0e98ae8891b12343bb43fd87fa60e20b2c1a3034e126c0b244838cc619ac2bf40938906024c390848393de150c4f284830ab6278435d843513bd120e2a289dd13de277c482885f26b2120c26a89e0890727bc2a289dd095a278c2a189e513be1d3c4e384912942143c24145458a8a217c9ac94b913d915162a189e513de54ac39b89b48a87150c4f744ad89ae1512049c9eb13be118431b8653095a215498687d5100e4d5cc3082330a9a271cc9c89e50a8a157c2378dbd297a024c93a454d800a278435d97f10a3627b2256c4d513c2542c256454593be278ca3989ec8a8749b44ef42778a8609dc71b82711c4d09de13b82752225150e893917f04e6392a29ec39f022114e659d8b7c8217042cb9984248a6b08fcacd4531a45610be38d91f6819f12243f4842f0e0a033c9668551089e00ec0b886110e46143c1ed848316c60e643a7925d0152516c505448388ba19042ab442f8fd210bc35786b90d7a39ac054850f0a4a2f245cd8c2b08ba18bc4738387147d10be37d884d24fa120c5b1842f1791120e37d8855261a65fc1e984830999033e06786fb10aa213442b87d5247a1ccca3c952f1645033e3f486f70d5e19e435c86bd1cd6123c054850f06120c1c3b08acb02fe1c2c0678865325a2eea217c55f31da4b34217838d02e202a41c294108a4b157c217448f894639aa17dc3b9287606042a382fa83f707ec24744f982ee212c42686fb0cfa19fca92853c89e70e4cbe99261269d002e0058fc51d6206ec8634303944e27f41818a1e89e310acbda44559c8a46ca10ad9292c1608544c243f58fea1e44a82982304210db60f1821084a3094421b8855109a1f54c7c927d08aa620c0dc836c80db0e8c0364285850a1e3a1bec3f506f9139e5aa8a3f32362e6a0c3c031030e1cd20f6c28f1b1607b403144e380c6046c0f744e1826651741a284cc89833c742b58f20895b00144e344858872) (ReplayFast.packedGroup 6 0x106c0dc415385d60be406494ab077e0bdcbad808f019a0ed433896390e420bcc17588c9042602cc00581530e1250ac0b88317083608d402f938504a2044456288c5037a071c583413f8e4204fc039812f02d60ed41df80730776532c0b7416b82d6156c01e85650cea0ed41df818385e6153209fc2f3077e021c0c1813f06ca0ce20c1c6710cea0eec179803d010e0be408393db081205ac24e82eb076a0efc0c1802b140e00ac06881e70b0e014c0dc851f032200320dcc317160e165c11a8f26830705ac2ad856082d70efc3908002807b0bcc17b82f9077e0eec33586710cc622440999489065a1a940ec803d0b1a120c0ce415f9e963d0c1508e6681e3226c1d5405f81e2017a09aca07024f60e418b823c82270ee40c082a30b3d01a618b98d8806f0c5c01b851900d100de01b82d28123276c4e389d10db649ea035c6b10a421bec354885708364f8a02fc2af0151017611f828480b708e4087869f03ba3ec46a98d33288501667f3829d1d05013616395ba8097018c110804b03723be47388ee11bd637ec13a80911dde583c4788296809739548c591cf1f2237ec1de91ae805b0e7c1cd89c48057503c2a14025a036473c0d890d68003012c57581e70766079c02582bd00ba0004a46805a8003079c3cc804b057a0a6402e804d0a1e01acabf8001005a00ac012810f0226031cba0808101d2086c09386e7058615ac02984b91c460164704801d092d0176026850f009601acabf81e700ba50740af941b2c362bac016802b004a0af4b2280c72e821b9c0749305024e5d64161856b0f9e388c82d81351cad013602f804b00d655fc0f3800100ba0134575829902d61fac8cd8e6103062f9c89d418383ce013402e8001009655fc035805f15d60a640b587eb23363984b21826d2c1d05ae8c98e592c1e09b413996432265017e025806b2afe079c026825715d60a6402f8db10966487a02fc1e7000201743f5919b1cc2657c8f1405b85620f02025c04b03ce032c06480252c29012e026804b22d255fc719805b00be5d0401480a3077e0b14af085b12b72459c222916e80bf012c859805b22c2017c025957f1c660a64000805d27f64514b07827522b1017e0d6906480b7012c15a91452afe38cc0f3805b20ca4fe403f93b280b70a6402e85cd04ea012c8ac405980b2016c02f8e2321824ea436490a482c7180c336415d95ba1a1c57c4153877e023c283414995b2293c4eb868715e903ee09885f71bc5019e03395ac81d7058c8e740678a56019c3918423085210b4218808900ce0edc0e580eb077e0ef40b5850f038637dc6f0810701f65d1499e856502920664abf894f26de5e0c10e815311920a9471a4149b302164c1038cd302ba4e1431a846d0db2060a07dc1cb02d6041c1df8431085a3784214808900ce0edc07583bd038605c40c5818d330212842c9820724aa03ec13b853d064503ee04980fb238e0e7c6c440fba70a06f42364067ab5a1c842d283b7077e0ef4044943501f6063465a8b172f1a0f2410e806681f716942959435084610a421884090112127437a83b701d60efc1de81490d2a1a74258848b0ea2163c0d2838f0ca203ea0a4c3bd076e14ac21485a5055250d421184310292156c25e81e905665d74b2694e308ca2c5c94785b30d621bec1818853070e1f7c5bc8f9517050ace159814883d309340f4849e85671694a1a852b0552156c28784650d620fac23e82b30d5111f615486b107d62ffc3544149877a0edc075852b08521694a1a842308621024044849d077e0694250837b02921944a7180fa829314ac1db80eb085205241c7c94f0ac61c7a07dcb1719aa5b3c10e8ea308b20ccc25b80fb112e034c4564149876e03ac295842909420dec26986c504ae06941de8431081212742d286f503960efcca987172afe1754436838f29c61e6c58b8ea301f60ccc25b889714620522236c9f5070a273a207d17b1eea400c8c19145081e0c5c6bb4061a10e3cf483c906520be3504754815100c1007e53284ef0c76007a22fca61149a2aa45db8aaa886f2a445538a7b08be2a1a04cc0992f7e11b2203c18126921fa45588bf317262f221f7c47d25010ebe312991687030e1c3d143218392072c031431f87525014070819130650bd67598dd91d290a9e2ad8cfe84f74c7c9ac8e0a84df019c2468a4084bf525c4444251a70a655408841fd877e3ada098d4e5290a07f4afd85ed07c2097c0988598849f262c37d41e583ca1efc3c8953124b20c7c1908235082e38a2111ca9b327229f20a6c4d5002903c61c480a8817b101c0788ab080df09349af98ab0ac5010e05e806f1816010c5bd827b00de302c3208bac817b01bc605804316f60fbc0548783167101be0378a93070223440218b7b072a094cc6a80a907de0e1c15383af0efd01be39082a908ce0e9c37a804316f62eb40378a2107de09ba037c637086e0e1c380825110aa1a24ca24043808653645498b39073602f45fc83b90fd206042cf82f500de2f4c27d8c0b0d761b34a8440bd80862ce4a6c8a93073602f4ca38c0a817b010c12683a50c1a52fcc8a8bd2808739442888c0b074a010c510924d0e6205c4a7b8bf8808714446058721015249944268d9516720aa42d283a512be2574a65804315264d2439b8171272e2fe2021d26510aa201c3c087790712093c1cd863905a2))) (q (ReplayFast.packedGroup 6 0x4d245728171071228543fe862d292e2f8a0adcb1716420514543839b02b62fa4ae197d1027e0a8c321954923f905ae081853702d61d341d2816b0552040c29b98dd0d622c8408193ed1522056c602416b822a05ac15486b1020653f49a4416b874a0aa43588103027e05ac5278389138253f4926416b9642056c0b5413f96425f4413483ff027d05ae5b58bbe82b72c5c1cd85a70416087c2d5415382322e6408c815329fe040a0a9c1450232175c5f84143a69a54aa09fc1790285046658b93530205044e15693ac82071c8c08c811308de040c58b855b099e054c15486b10df6215c399813f16f22b1c1c88530827f145c09c96310ada04fc65b415382321fa4089413f8e360e44812411982062fdc15494731761045612685da8227051408195490a562f441548b170272044c11b8b6f0722111c1a18ae4822705140898014820704fc0a98af50d7a2c5c08195551839040e08c813f02b62a64a2a9349022a0e8c590817d04c62c5c0a98af505fe051400a86510552355c91d82dd0daa490408181ff042a289c2df83890e7211bc39f844b2251056e09f94c10551054e09f8119028a005424484fb29b21b343728a99183a0aa4a8c9618823304fc0a2801502a6056c5c18387144e0e1457a813303ee1bd437284bf06120c1c0818a99084e15dc16b8bb082071b9424483a710da227408c80e504360724a46810300c5056e09f815317062c5c380884d24fa2ea41c883a708de1cfc8e4415385c204fe58b87230dca157ca45815302b605ac1da855b32a605ec292978b089e11bca07883d0c2218941db813f07e21d7a09fc5292e1207b409f8a0682e712f4259416b8ab663b20adc14502a62dbc2af86e529162a1c0ad817113d26354572415b8552054c0a28b6f0abe1b94a458a8710421eb442c94b882a7157c1d287a8828b056c0a28bc711ba05140ad86bb02a605ac5a9991b147a0f4c1ec9485185105ae0ad814502a62c2c1b18dcb02b605140a98301070a26a44d286bb320617143e895670b6a22cc42a817302ea180412a930d178e320cb0893b124ea5e6c1e2874518d5056e0a986bb0732551c58b4153962e05140a997ef28fa30720a9c113028a1aec5cc8dcb2a8d05161548347028a146c35d943716c1051628d849d162e0514295815305460ee42b14153849a0e9435d849d2916570c9af91ff073610dc17f8a4e828b093458b814529160e94089947d26a1051628d86bb0abe51f4af6413f9b660e141c389d682331bd443682e32afe0f041498329051900769fc80a1003a1a32086c0cb15d600a419741098dca1c7c3288543281e435c77c81b3239d029e3a5813506a1023e126941480e70424003981e807b477c8f2856b21b1005e1da80730cea00f438282f305d60be41df836b002e25fc107808f0ace346a00bc07305d60be41da836b002e0bcc1df855d0b5a0614c2180d1033901ce33a8017007a1c1417982eb05f20ed41df807301365ee405385950282023c4648d46814f0bac01e8705119201cc33a80170972120c335866307760bcc17583b5240615740c8854b08d620e44b28097093501ce1da83bf0a8619d400b82f305f20efc086855d1cd225fc03981a3011e19ac053410d802e0bcc17582f9076a0efc37b86630cd614042c6814101a31e64109409f8aba1ed201ec01705d60ed41df803d013e1574c67802b1185029e086858c813f19ac179866305f21bdc2c683b505d60efc053809f0339029e33582f905d61bdc0648663076a0efc053846b001e152c46140a782fe060433582f30cc60be437b858d0ce219d41dd80170e420bac1df81df04d6076c4b29385005e61142a29851011e05042d087bb186247a204fc79903f901ce17983bf2aea04fa01ec72100790196ad88387006500f600b852b05d60ed41df87b51a5a157437b86750cc619ac280856900a23c840d99100802f0ed406883db013e005c032803d2ac20dec053403d876a00f433183bf18ba027c39082f305f2159c37b855b104d00f600b803d0ba1019600b803d0ba20ed433883bf2c72005c04f80d10e420f6c17982eb05f201940d196cf02b213f421992d12e8a159a032c55b0afd005e04f80d107b6122401e82f305ee0be41da83bf00e6019400b815b18ba198c338819d3086377401486912f020f9a032c07305ee0be408c8065013e0ed417583bf175e067208cc0d1077e1d52053c3b5077e00f42e8963901a21c841ed8182813f0bac17c942307760ed4068872107b600f417982eb077e58e404f81810ab615144fc8d46813f1c842b383b50ce2198c1df8c5d2c72051406883db007a0bcc17b8d1b0972014c0c881930906377c1e6846b1b365e0456b82bf02a62bec36b810f077e04641da80511cae0bcc17580a70a3e2c8404f89852cba45bc8b384451c6505163908675077e03441ed803d05e60bac1da816b028a06446a389f91a4905160a287e90acd05ae0a285670a920bcc17c83bf1211051606883db091200f417982eb05ee0efc28285030d1e1a6437397dd043a00fc3318671090602543cc94990ab61b0ca4c849d02a6064c6ef983f028a147c0298e57062e3a7c5834153a86206449d6413f9bca068a068c3b505ee00f409f8721093a0bcc17582f9077e5d6ca5596390ce2054c59087e906d65f1c7d88565011e1c4406880cd047a02cc005874b140e) (q (ReplayFast.packedGroup 6 0x11cc0b181a6803f05b459084f500e200c49d585330a1e0b6c0c387eb198a606c22f867708b6168c00f405d9642097470f84f502f21f940b8808700ba063c03b40879642097470f84f502f21f940b8819300ef159c039ccd304be26ea037c6bd29da0924a84406194a62924b2094ea80bb000c2b3803a80971fa427a8b210396072402c8721009605c40bc818d0312062c01882831b7608141de805d00c256cc26683c707ba018c24685b714a629249248a4c80c30ef45908dbb00620a0c10280670c362c8406f890f06de09ba02ec0590e4213d43f48b2124aa037c34b869f262a20d403385672e39012e1de924d267a016427a8b2106f60c343f2809d0c36184c390865303960efc3f486f9009615942c680eb19a600b601680928097493499e805909ea2c841bd830d0fca027430d869f01be1c840e580c503920efc3f4805b121e149c1b78063049619bc02585670329012e0e581c9164213d41bd869f01be1fa402d8527249a4cf404e83bf00ba06642b3804b00c1017627a80b90349016e2b3891a80b3002c3914055861a0c2c4c28f84801701641d2800b049a040c02d806f0ac6015402e406f8206002c02c805b074a13d4065855f0302119c23794cb00f10176081800b00b2016c1d2856300de04fc358805d148a29e42e386fb26b21d9c52b405d8d622ddc9f38a9680b70e9412681490e3e1ea4ae1808f02e2016cae1806f0d621bec429884d0fea365402e8b7732ae2a5a037c223015101765228e2f2f29016e52b820114c501661d2983100b25e34bc74059874a13d4a6c805931360e9427a804d061a1a5cc18826306f219440368153059a0ba402e97230f32022c699805b010e5ed405c897f02820f8418f405db136194413183a5059a054c16484f5009a60c40c083790206158c0ad80070949016634680c6809b0c2c2a8403faafe0a4a01ed1cd20320d040d8978d21a9002e02c83bb074a0a6412681030016095c27d830528a20014a3f80552596010444883cf19820f2c309981101fd002e01e800b009a01641d284f50b5a01ba01ec00b009a01641d284f516420a647d883bb077e0d8c0d381a12d9e01740bc803112fe1234736826d0b3a0bb4144838b0d2e1ebc3b5803d144a63dcc04403d9f6200f4b6c97c507f65f4201ed85706a23e9c89e96db22e9002e0268059074a13d41df8103000e002c0d381a1262a03b42ce809a801701341d2805900de05e402c83a5009a01bc0c983bb05325ee41df8103000e1b0c24e8b211f620d8c01883c3001609b42ce80e107ba03d41e383e109e204146ef97d1007e025429a816f15ae532c26b8073007a172c1158e9f03663bc201ec0950d86040c39e872b0f5e1f0403b838b06a200f203bc0ab012e2d9c230974903663c4a039c97503e22c1c0af400b874a01645908031009a01bc0c983bb05325ee41df8103000e1b0c24e8fb1136e3304be3896f027a2b5c6ef871100e61b1426397c515f6002c74f92d30eae1e34694815e80e70a6402c8cc107760e94026806f2f722c840388103000e0efc12686f9084a13441bb83c707c213c4be88d3b0e2e029a037c3bf249a1a8a026c059074a0efc14c879900e6013438b8077032201ba03bc3a500b20efc03b924d31e24cf203bc0590f320a64bdc8059077e0e942e9404d8252040c0038059074a2c841df824d0e3e150c30c817d032200c4038804d1a3501ce02c83bf074a040c03b8543032201cc23d985480ef01643cc83a505320efc38b806f2f7206442e9406f8df24cf410986130a01016603783a516420a640e5836b00b2570c047821f035d01661d2806f0532072c1b580df1642040c03b8059042e50bc0448477048d016608180e505a201bc03b83a50532072c1b580df0372024c1de81fb07360ccc0da805880ef0e9414c81cb06d62c840c681c1043e01da0e0c181027e158a0dcc3a505324934b1b818b051a39cc0d7c18d00ed01be1d2806f035e093438f861b041a0f020d7c06f0df20f042c58697283a0dea037c06f04260394126817d030205e459083c1035e1c5c14c81030ac6015448785d1324e087ca0b8477016619540f58709036206cc14d8e7a835f0524ae1810307821744c93941708ee08a2037c299049a0dac346805500dd03961d280e4830b06ac77040e581ca06142a081af283a0f020c2c0e505320614a0785ba830b0b9c064869700fe022a072c299030a03941b54185830a037c25b418590f6063476f9001037646220c1c36304a105d6122823a82d709840ea415b8926154a0a9c3a90699041e0438106829309349af4145887a0c6208cc0011bd104560aa81c0816302c4c4b40e781ce170a081c72302320aa41d2815302060514921884d1b2a04540ad934902e2655c5d1411582a60464154924310a61fd41d281030a6e04540b5817128c649340ba9349027e023c1bd933d162e052410f82a30d2e184ca32950507ea39b436f417582320e940b58171020614dc2b1808e82d7040c0a982a90d62480208cc1530232040c0b58701173221340bb8d9532ae2f1a0b5c16b02ea21543ea8485297a2d820bac1530e0105ae08183d702a7054c1c38385020605dc0a2816b15ca2854a4b8be3320a2c5ca5b8a8682d7054c08194b30fe2215c2eb86fa82a7054c0b5843902a605ac26f82a916d62d820b5c103028a0e940b5815b314a) (ReplayFast.packedGroup 6 0x15940ab855b106e2a0208fd33d0c36184c1bd830d2692493437c811f033a5b3c109813d00fe163208fd33d0f32155c109402d93a2276c0a189b2803f007c0ba838d023e52fc1bd830d005a005c1e0992728360dac109402d871a007c08f924d297e0dec186817500960e34016823b07121f2c09e941b0429047e0ba940f003e05d41c6811f276650741e0801102be005a08fc04b071a007c05ec11f0075007e0ba838d0096037c22b84f504762d7c00f8011030200b41c48567043d007e0ba838d09ea2d7c06f8b2100960dec99e8045061a186c00f836f121e15a200fc04b02ea115c11d838d249a00b41c484f516be037c1de83bf038616cc14f801f017a207452c421582be0f020bac175047e005a0bac38d2692098c0258175042a1e1403b82dc842b2c849a482632f1a254a0bacb212692536413183c105aa05d20f4d3fb078105d61e0817512a5074ec7d988a82ef5cec356414d8a3615ba05fc0bf009e05dc22940bf809e00540e98b1d009e005435a807b8a365fc2027c00b009e2e145b1866727ce07a45b8404f8dea013c12f817725c208541c280a9000a09a4328807b174a091c9f3404f9766013c230897112da0e141c380a91452001400a83d5029a1354bf8885510ae146428e88070e6661842b885bf038e53940e78c11072a094c05f84dd1102305a027c4610c6e1c0402788d311ce215442681c5038e201c93e9861083a09ac51494d7168109ae4b8896d04da073c9ae8b4084d305dc27c92e11511097e0bb92e1042a0e1c1c2880c84bb2ac4bf08b9a80df01bcc954165a97a4bcc37d40a38abe1c4c0b2401980325ec4051817c836b403477681b520ed096e6ce91fe845b08b40328a0684ab4eec4d542518ab6122c324830702665d0c141837e849b5dcc0d3424b834e55fc50340a784ae029a123c6b1058109063c2801683bb1b3c36a8b1a801b0ef400640eb801a480c1df8199077a1e1407541d983e203220bcc04700023aa2060c08901810296ad984cd1cfa0f1c3f1406d97223df202cc247034901561d1940e807708dc69e4019814a5ec2008c011047e0c14bfa825d02f2063c00c889a8023012c01d823f00da0154008873105f60e340ee863100b1054e02d86fa80b31c3442f935902a6218c3ea94bd00b1054ea5c80d389aa2a2202cc85f26b2546426a8ba4802300ec11f815300da57fc12e81fb019205e400b884904da15742b391e7083e05548b9919f1e46092c7d28413053a034c8e08059002100ee11f87e90482159c37c825d03f601b40648179016a005c20f8155007607640c986970d3e013407089ab078e3e143dc403b8076000a125d41b048b08dc1d88d3c84570ec411542418fd2097411f81fb00da03240bc801710924b9c2b3841f1356064c59a406d80e6090202ac05b047e212412e86f9002e05e405a86fb10aa21349868d95048a092c2b3957f083e0554036824d283226ac34b869f0f724b9c02a8e86849b05c40c993970af63c8a125c25d02f202b493a824997862ed2122c05b0df6214c3fa8855261a097411f8179015a101c3f4927515ba2c942be8ba6848301dc1d1885c847f002c3c2423b97c22afc1cd8a528473054440290cc846f1d0c66e410f8f32068408798d683d70cdc0f5421da856179c10e41558f320c4a0a8c155029605447e987991ea908ae77783171ce108a6a91828d31ce1252111d2031e4606ec822421fa39e406c0dd8ef8843b58ac7e34217851a3684101421586761c02107c191225505369ab882b26b209ec0a6420d891657a4ca99745054e13ac324420babd2156c09980671c21081e1c384f282071a2c17e86850955017608380710372018caef823f00b9002e329800a81f703ec0814017802e040a100d781020507f64278102809f194c02741fb8b12040a098c131020507c61d6810283db0dd408140db81b6040a024c04902050486090810283d7194c3c940ef81de040a060c0c10205041e083810283d3194c2eb41df84b6040a0eec30f020505ae0b5810283b71f9408141d988f2040a0eac7ab02050706bc18102837317bc08141af9bee040a0d2cde1020506566dd810283174dbc081417d8bfa040a0bcd981020505be697810282db17ac08141699936040a0b1c6533219057e32989b682a7642408141498ca6110a09fd921020504a6c718102820b5f3c08140ff8ca6272a07ad7e5020503b6578810281cb64d408140ab8b52040a053c873020502762aa8102812f5eec08140958ca6505a047c6530bf1022e3378102811319a408140878cc2040a03bc64b020501ce315810280e318a4081406f85ca040a030c7210205017633b810280b71ac435e80a880b3294c52396e51491012e390800a803f13d437c804b003e49341bd933d061a184c30d8059002e26dc280813d042501661e0992728360d5200fc059164213d40bc803102e2012c3f48721002e0f0400f9255041a1a7c02e805b01e60fa40708e3d07c201bc030405db24e2c8427a8179006205b4bad97d704821a04bf6805d147611cc484405dafda49540b8856700ba12840c7807280bb05c40c98072803f012c00b83c10e422c8427a8179006201c43f486f90c26186c312825d06ee1f9402e93ab02da14cc00f81690d96139416d401f802e0f040b68b2109ea01c401893ab0a661f9439086f900ee0b6c274801e80ef)))) (q (q (ReplayFast.packedGroup 6 0x150c0c880dc806700fc013812b001200cc027805300f20e9c0f4854280f349fc064940f27d60524206405382ee2cd2027c027007e04ac2d28009000a002c32686e32b86522c1da8037021a08b407f828c8067009c002803f02561694004800b06620cb434f948b01ba00cc326810d01fe08b2019c027007e0cb400483310d3e522caff800502561694019804b0fae503c0c9976f007643f46ad916f076a13046b59196807f0024013800504ae0c4400586f50dca522c01f804b092227a42c282250a4a63842c0976f2e9a05eca07819305fa0c1c1a983f903220ffc6c882791bbe013c3af851f1d4a45bca0e93b30d86014c0428227011e2becb8692d3160e0cfc3cf875709aa1aec3b7835b023a214c37581010b81013eb5084b32986033401d88cb0e2208f46ad808f076a465c7e4874b082e036201fc00b004e001401f4009804e00140058009007f013c05f803f0d62005403d8b5a807f52e442987f50fb21ac400293e716ae2c3c28d810308fe1b5429d4033801602fc019804f171207ca004c71b004e157c0958893009600140058009007e0194bb7806da3ea050c0a8403f83860014025976f0ae200fc3fc946f26b2641412386fa807f002c449855f009621b420280790a9248942988f1b1cbe0782004c55f004e04ac449804b000a002c03e83c10012019417882e3019200fa004c06d27f6002203ec027000a157c095804b00fa5dbc0a080a30322172203ed57f007f5dbc0594027815e01f40258147004e00fc0cc81932ede031c2af854708a2586c37a87170e360a041e040c780fa051c013803f2ede064c0cd81990ab6012c005854305b2126c18b83b1082100fe0a3807d007e15242af976f0ab6009c025871b03a201e442b973b0e6611d40ce403f801602bc03e8147007e049cbb7855b004e012c02d81d110aa093c40385bf0cb60b3c14695ff0936615c1c281f309be171c34d8b62804f02bc03e803f0dea5b3c06480cb24fe519415b8081004e10fc10b40b5816a02dc0634147815e00fc0a3946f2859051e0a3976f009610bc02d86fb1e36215c0d9953c828f5dbc025922a80fb119c0a385630b4a002c027976f2972263c9138855109a145c6ca81850c9a1b8c0bc807d16b1051e057800b007e051c0568175032f4c3442a815282eb119c220987714ea2d6cc6a8ad4828f02bc01f86e500161bd4233804f00b6054c4c78855109a201c6ca8175028e0a3410c818503d6049c6d081f9049e1ca4195418583e652cc1c28af282f352cc1c28af300fa2b520bac0af007e002c1679965024f18e418e838509bd02be005805f001602bc0ba8172815f002c057863500161ac437d88570e6621346ca88550f02119c9cb93e7296615c40d681ab090a4c3c4f840af8016049c0258021015d05d6a5c88570e66119cc9b417388da0e241c38ac482c700ecb8f815882bf06440c784c3106505760af829102ba06dc145415f8b92057c0b181ad04fd058e19e84451c09057e0d881a91a55057686d8e1d088a43720aac6fb109a49f442a8807261a119c1c8991b25d652b4300860732ca093c22482330b99054681c934129c60ecc84790f903563c620a1c1b1036e06ec87c908f2f1a3c6209ec5bf040104ee11a9824807f19441d382e3007e5482093c55b00c2157c26c411f8aba4e5c0b8874881bf01c495c40ddaede346a06ac02f04f902f61fe874a81374db40f98399120a55345e0406b87460132034c655059e116c3e783352205015671e98c88097119c0304047827606447314037ad9e0552016c059009a0e8c02a96cf005a3d5411e80bd1ce100b6026805507465b3c02c83b5005a43040c290710326467a016c04d0762015406f83a32d9e016400f804b0df2047c0a88231013657742cf81a1135600b406a8ebf20b6011c452806910b61d643d0835b0daa01aa016c23101ba049c0bc802d006e09c46f6905f02e6530c0ff412781ba08c445280690eb21e841ad86d51a8a23b4035885a8137013402c805507465b3c0c98b350136015208fc4110326470206fc04d07465b3c02c81270456037c18b809b0821037e02c804d07465b3c0938f55017b06ac79e809ba76601fc04d4055809a0ec402c83b50746067402a8659017a08ac6fc80df1eea3e046b583151ed257fc7af40df862e0c6c8bd91231ad657fc8a740bd809a01640ce83a3030205c400f804b005a02f452488e501f902f60ce81810096057400f80919a8a02a202ac059033a06040b8804d076a0ec400f804b00aa356c3a0813504ea024202ac059033a0154026407593b6275402d933480b30edc026c04b04820134025805900ea0f04a0e80bd29b2503a03ac04d18760164026804b0782507405e4059809a012c43d8181031a5e342b38222809b012c9a484f5023e2d7c06f8045009a01d42b3404da69213d408f8b5f077e037c25b81cb267a184c1bd830d0d2e0134a5f9463249a007c02581970332379c02c83c704f24c446568277008a15a46c884e907f21c441938e0308e2367c03c84671cfd016608f80df269213d45af804503920efc99e862506f60c34355869f009a012c1e8813d00b2159c2b4842b03ad04f699e8625269213d408f8b5f01be01141bd86ab009a0f44a31869f09b64c0422c8199032e0efc25b801f15c607240e5804b02c628ec1de929d1c06142444b8def0556) (q (ReplayFast.packedGroup 6 0x651ca8486b90c3903d60138253023e005402d825d04be01cca688605015a02dc37d8855109a4c3491e952f020e03d41c6994704c5041e01386c503f201040978529020e0f4c1f095a10482113212fc05b023e1bec426923d2a5e0444036c80f00d9097602d94290491005600a8267328d047e129806b00b2092442f931f04ba047c00a425d80d6092442f9359009a0ec4a24815284a70974035825307320e7c56596e51625094e129825f04c735145a0425f8d76551a12ecb95049305a4a97824884a7500442f9940828f51a4a5c8146849f2ab422e850f03fe0f4cbd187c9261a3654709424d804e005ca5c94690356054c0988c10849365045a08e3914b9090622d81f0847f066c198423d8c4e032211dc0090ae205043fb8acb09fd082e02d9509035107ee2ad8005041506ae5c28a2931d62a6a08dc2291141041e26881ab0999017601381c90396041c238805c81c304ccc454063804e07ec09981f7002e01cc1ac813f02360c8403183c1291214a407886a501c257a4c1f809c8147028c04a991b030908d6c7d85f482ab03740a898d502a9013e136804f009508b626f94b302050826104810c845702b4a684169874205a2114c3b10099047e29b811e841303fc08186b302090216104808482d3007c4084123a6b2054a07dca0b070e2d8a06ac07304b24ac40124005800a095c099848b09a657a4b95824c800b095c099848b195218bc26995fd2e8a05fc06a817b106a001437b809d2bd2113c1148017008a14a40b48123016e03ea114c13303ed077638695290649001e00381dc844f001c1244225800e0972075c00701d501d60038074841b001c10640f1800e03c210ec007080d0866003865c813f001c04f4217800e187a0c1c0070305085600386a68427001c14a4209800e14e2079c00701e5080600384e683ff001c27041f3800e102a0f5c00707c503f600380fc83d3001c46441e1800e20a20ebc0071c91074600383f2839f001c4b441c5800e1ed20dfc0071c6906de0038bfa8367001c6964003800e000a0d8c007072d06b60038a048357001c1a241a9800e4e120ccc00714d506560038a00830b001c5974179800e2afa0bbc007075505d600388b682c3001c5924155800e29fa0a8c00716c905260038ab0828f001c6154143800e2f220a0c007173504f60038c1e824f001c2b2411d800e159a08bc00714a5044e0038b1a821b001c5c34109800e2482082c00715f1040e0038a9c8203001c60c40ff800e2d0a071c007176903760038adc81b3001c56840d7800e276a065c007147d03260038a0c818f001c51540c3800e288a05fc007171d02ee0038c12815f001c5f940a3800e286204ac00716e5023e0038ba6810b001c5ea407d800e2a2a03dd52f037d01e6035806f90be4d6498194b909aa1bec565807900de2e9471d852f041101e651484af170901be099820b0ab6033a034d52f01260e1c0364061935a0184bef8ab480c30e1c088859b2aa9014e029806100d101b658789a316310186932884d247a215c39988550faa0e24035806080d3001c03580530d7a01a45b2991b164901a6003805324ca2154426927d261a01ac1c486bd062250dc5c6997f0a1e584c1e98b9b28e6146c5be8b7300da2814034406d800e01ac1a78b1a80d3001c1c488b102261b145c740618d7a1d3cbef9479161d014e003804f00d6014c35e8311086a4e14500870310aa1f5403093b10c023624459406180c206cc5c640618d7a1c0c426927d282206ac5c64053800e27c43a78a0c809f1af418882e300a61bec42a930d0faa013c93a8575015a02ec1144053800e0b8c12c86bd062201cc08281fb03be1814abf802525624a3c19b80ed2e26013c02081d5086a34b4a1b404f8d7a1bec429884d0f2248f4027874f2a5e01ac587404f800e0a6435e8a0d164a096403582e316ca0e140aa8073051e0db45e4404b800e012c027805300c200445064061809e1af40b24053800e1af435086fb2fc22154a6e8b64809f001c02586bd14ca29fc17f804f0d42137c41883850fa2014c3d688590df5014e1b383690c022e340d593b0809f001c45b88bb138a1af437d943708ba215442b930d100e1ccc93a997f0ae202b406b8415038a0654c3081cf26ad012e35e955500960e84a149528809710d452b4045800e15a2020c10700c500fe002801702660cb41e081c9039603ba019c04d0762226a013c0070f09009603b806e8017078c09e4009b25e52e2003c061000e009c004800b0e365dbc72b400b80160024bb784670e5a47240d98ef4801700cc00580e327f1002e019800b0dea503c9fc97bf00fe00fcc8888eb31f6045c01286e50039009601380090ac6009201fc0270012012cc5d91c921a60ce40d890168067009c004957f07be1f2a003c007290216943728027001228b4019948b02120ed40648a0702c25d943ce4033800e52042d28027001213b438d87cb27f20872013c46703861cb4004c033076e009c004803f025600cc0208045031a088a020c3bf28de5d04bc683a72916099434f800d01860102019c027000a00fc09585a50012002c019835f009e0914abf819d281e5efc9fd93f9074e0b0c04195c3012a0d84034889d00ca01b2027c033007e009c09585a500120014005804f135608b41dd9840809f013c013803f025616940048079074e) (ReplayFast.packedGroup 6 0x6a402f86cf0415012600480290f320624005855b09224fe473a8d2500920ec42e94049804e001402f81a90d9e005c1e0838d041500de00580290012156c0bf803306fa0292019c0b9031e01fc9d980a4805f03640bc991b01ad00a600c800500a6126a00cc029004e002437b802f00320224043800b002e156c0bb816d00665d1421e803703965cac02e847106fa05bc21084cb1cf900de068819e8067009c01780090dee5c4c0bb855b00324ecc2e981892e560292017c005001200a42ad81e902ee054c8fb884d08ba48f40df952b02a900a6005800503d2015c02c80208017002c0bb802700e6001400486f7002e0274a6881df0c0a55fc05b83af01aa0cdc94781d500375c4c076400b804e07f4002800b03ae05540278165022d002e00284ad04da012a002c0270012002c002801b005e07f40b48028805f009c00886f7076205dc44880368037002c004801b006600bc03794b92a5e01a4036884c80474efc0118558807b18540e5851301cd00ce013801708ae0ee4aee94e702360c1402480330452155c11f80f7034a04b40dc94a6805f2b2c0378021aa9a01ea00dc027001600240bf8181000a01bc04d813f005d0016004855b000a0834af4800b2e1204cc3f480cf1a8a01bc1c680690079002e12b800909221bdc00587e90ab6083409995e9000a05c401080cf0a1e128c358943705fa08f41c081508017006c005800900ae115c0c0841929ce13dc2ab82f480af0744051820100ae073a00dc011039e009c008807303a21bec42a87d5261a52f493a822b042d002e0e8800b043201ac03e8165011d002e013800900c6074437d88570e66214c3fa87d904ae0c4400a8491002e01e4035821d08ae060427d841929ce13dc182850b0452006c28d86cd09d6155c1b78711036a185c11f814d0016045413a8da680f3009c0e886fb10a61fd412b82150282001c28d86ed0de216fcc5c80bf02520f4c46e815080c7074400483b9039e085410c814100af146ca1b4015802a148423185d8802b00540a18009043a015c2ad80cf026602a402981e10449015e0e880af0a3250da00ac0150622015c035801f00b6012c9db8d452a8e298a02bc057002a0c443a7805316c605a438780598246217a02bc6cf002a1d3c02998bf2a321c1a00ac009002a1fa402b820d0959015e02b8059015254bc4d18ab480b354640544057804e00240bf80150ab6124437b8257026657a4002850f0a525c242318021091e13ac0e6825100b2070c10980570ae607040b4926903b901660d389092aea5ebc04080b30762164a02bc13303960ef4bc680ef06590086099817b02fe156c0fa852c802b002400a81810936009c004817b02fe060420486f700420ec40bb802f00b200de24c809c805f009c12b84910dce029c576864907da015a010c463004100562318015009a126c010c04d00522b2c01082668053009c0268d4500f6218c42f806f0faa4d640fe84d501a652f45d2401588120e3400a8091004e0edc231802929ce13dc024855708a100a6013800908121bdc0bb802f005210fc13283e5013a04840be805915f61b9c32181c0805f009c0bb80090762224420486f7006e00bc21e809d00b21b9c05383ed030d0166037809a806f009c1d8889104ae0edc00484090dee10ec1f284a7015600c443f8aed0952128c09681ef09c6284c2fb80e915f500561d88009092263842cf92cd073a126c21d84a7112221fcb618e6e8017146c9ce87ed027615ba004c0150016009c02683b1002201ac00b811d006e57fc08c805928fa282434187d11086018ca5e8aad08ba01f40ba81490a46148400494490d62071c07e99512305018e08e804d0762004411380c902c2050ca2480dd0712394a02cc13d02062dac0714037804e046c008805900d6005c08e806319a65b3c01b802d23ce435c77c81930485018e02580d68017009c0058073002a01e4086813d2972214c3c88063041204140f9877d0c09018e013801500f207ac09e800b00e6005c09880bb012a0964302806303c62ef4080409580f2005409e94b9109a3654358822d02ca038a03cc027002a002c00b807929661fc442b86fb02a6051c09881d080f30054a3e800b0282025435894b910aa2134404930d1b2a01e4116816502a101e60138073002e01dca688605015a02dc0f19877020e116c05f996f012d002e00a80c728fa282403c809510860504089819529720284429884d1b2a4f7c34584870016093c0a840c781fe043409e8787018d02860e38469047501e650794b329f6032a005c0270f221ac4084849d035203640f282112a0a002c05f4015804e005c129811f002a03d409981f9035601e419680a1021e0e3401f8166821f651c6a28b411452081c5c240ef804e005c0e483b701de059a050c02701ea094c08f801500f25224352889102660cb40fc81ab00ee005caba98fb033a07240e583b701de4ae440080e680f3009c08f81f904a6005407a81ab0266095c2448017077a0ec41ae835f021e05640ce840111d6507412080a108761664abc80ef01d203b403c809a835705a4ca38d45035509061de811d048905661d883bd2aea064c08e8158821f043c65481a7137e174a0fcc253023e00540fc81690492651c42f9359049907e6013801701ea094c08f8015026201cc12c860500c613bc94780e5071a))) (q (ReplayFast.packedGroup 6 0x2437b800f0762001c448838d002e1264c48809d048e1bec426923d001650dc0e79529037d002e0138001076e001400181c50012001c1d880173122091c37d884d247a1bdc4488499013a0e340d9952915010026000800500060edc04f400780020edc0028003038a027c00680010006054c426923d00b60e3424d8011035a002c0038009069e1b4c0cc818507de044a008c001000a0e3471e870a801f000c0008005076e027c0e2800d8b5a01142cf4003801a009c00083b1076e0014007812f2e7608e4009800300220b2c454815f2eaa07644d54013804e079c1d883b7000a005c74e81910992066c0238c5106e6233c67d80271c0e055c20a908a80230014b9d83b7000622a4632815f106655d44d5400f800a003c000838d0022004c01681a900be38f4a8c870a802700540098011000a00041db8e5721ae52acaba983c802b009c002801700020edc00987c70022003c24e83b1071a069c0ce855b268200548d3918323ba3e2c80d823108c60ae200ac005005a06a431a82ef02e5004e0138011000a003c00083b1076e02240458015002606749a080cd03ce006406082bb1b02330c088813902e5006601380171ab6232cc1c8741140e1d2c20b8156802b009c1e9808b0112116c0088005001e00041d883b7002e004c0d3819d105e156c25d9341002a1b0c0f380350032030415d98fb1a9a35846c08ca101f2017c0c18275062e0dc200cc1350179004e013816d2aea31a45214011804e003c000801700e600440bb860529a202dc009816b004a0354101928f0036010200ac1970899004e0138073000200440bb80b529a1003e013800107620edc002801704ae2244a24813329120cb40fd86a50d3e003c09580f100ee004c039809d29a2160c05b82548027009c03b81d3135608d406f8582801f00140fd8126801b0014022400b83ae001c00499591869002600380af00260502000c005008a009c0028017009a000400483c129c6002c0f480eb031a5e34111400b804e07f2004c027001201340008073000a0ef4b0d8245001a3a2cc939423001e000a004c027000a005c005801500120f0200ac00500ce0052005c027009a0004039801706b200540138005002e019c16581630782002c0624015804e01340008005025601cc00b8359003204cc0ff801503ee129c1e083dd06410066013804d000200140958073002e0d64a2d8015078222440188353073a15746f94015804e01cc00283bd048a0034001802b001f064ca68400b804e01cc07281f103da1812003c005010900060138005002e00041e094e300ce001c046800b00ca37c2005c027002e00041e0800529c6001c0469953001e04cc005400f804e005c00083c1000a538c00380671be2654c24e80eb036e02342868def001e0c44196803f03fe04940f1875d25720f4c3ab85910442103c3c58889029e0b7c1c380a0801f0014005c17300b64fb431a4007804e005c00083c1000a019ca7181c302e203cc0c6978d043e001c98a948902e606a40de8110800f001403394e300ca3c848ff81bb2081000600283bd000e000429582cb1d164fe40704001800200141de8009800e03a49fc8542800f586c01d4001804e0ef40288e57002e0b0c003800103625b3c13a8e5c800f0ef4002961b046d000614c83bd000a000c72b8051001600241af835d000210244df833904b6145429080428003001400080fb0086001c0a08055162a217c5c293590ab613545b84007870e024c1c980ca8003009c00b83bd05860014000838701260e4c06494730185000601386b1077a0d2c00b80070f8e0004cac8027000a1bc43778c350a4608cc485940c8013017c0c1805b0011002e002831106ae05cc08886b732b21b82004cac11b920362002c00900161fa400f806b000a016c37d8853109a1fd491e8021043a003c0b294370a3601f2007c08f01ba15f40b0400b804e002400b80190052156c00a800f0706113c97b848104c2143cb84800b0316578cbdf8403035e007436685bf0d52033a005c015001200a42ad800f09025c2497b86110016001437b83b700460aec59a4023804e0edcb84850f002e06bc2df801d049606a402f86cf0d5100760c78578802b0024014855b003a0edc00a401d804e00240149745087a184400c8077002e00740b786250ab6124437b818b2afe00f4011819f0f32057200ec0270052002400c855b00ee017400ac1a3034255fc09b400f804e00a400c807700160014004817f02f6005403881db04c2003a00ac027005200cc29481cd09d60024b84854f02f605fc00c855b0532001400a84910dee005c05882db04c238c4090817d003a0e341db83b1005e063c1fb84c50216238c22a84b5013259441a48c1b05be052c1438788805f009c00480190052156c0058005002e069c6e0957f0d5e036c24680a9005e018403a401d804e00242a786f7003205fc01480330a5207340bd84eb000a02c416d8261028a124400b801d031500ce01380090a9e006400286f7002e00cc130817d006e30ec0c54037871a0edc0274033804e002c01480090ab600640bf80330a9e05ec14c8005002a1bdc00b803103b6081401b81890f3202640ad804901060204c93821b0bee0f042c3822f071a013c04482bb0e22012c0138189002e083c39d80392819013e00480290ab6002c0028d250097) (q (ReplayFast.packedGroup 1 0x1400081b30006003c00081d1286e073a000c00700020014001800f071a38f46a295090e161aec71d885f095e285a003c02700020edc0028003038a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39125 : (runProg 6 (evenMask 217) (s39125,get4 s39125 0) p39125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h48 h62 h64 h78 h91 h94 h96 h102 h103 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39125 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z7234 u46 46),(R u1 Z8 1)⟩,⟨Z913,Z5114,Z7789,Z913⟩,⟨(R Z1813 u103 103),(R Z5804 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2729 53),Z6751,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4158,Z7362,(R u68 Z169 68)⟩,⟨Z1105,Z5268,Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z6092 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2920 57),(R Z6907 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4366 u91 91),(R Z7480 u47 47),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6342,Z2235,Z2235⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z7003,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4679,(R Z7646 u94 94),(R u78 Z635 78)⟩,⟨Z1499,Z5561,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6560 u47 47) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R Z7125 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,Z7259,(R u65 Z26 65)⟩,⟨Z970,(R Z5162 u124 124),Z7825,Z970⟩,⟨(R u68 Z1851 68),Z5853,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4210 u103 103),(R Z7401 u94 94),(R u65 Z212 65)⟩,⟨Z1146,Z5299,Z1146,Z1146⟩,⟨Z2140,(R Z6160 u47 47),Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z6925,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z464,Z4419,(R Z7518 u46 46),Z464⟩,⟨Z1313,(R (R Z5460 u91 91) u103 103),Z1313,Z1313⟩,⟨(R u48 Z2259 48),Z6406,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7028 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4710 u124 124),(R Z7688 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1573 15),(R Z5711 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2609,(R Z6614 u46 46),Z2609,Z2609⟩,⟨Z3586,(R Z7164 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R Z7284 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5193 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5978,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2820 53),Z6833,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,(R Z4256 u91 91),(R Z7431 u47 47),Z304⟩,⟨Z1175,(R Z5329 u103 103),Z1175,Z1175⟩,⟨Z2176,(R Z6222 u47 47),Z2176,Z2176⟩,⟨(R u57 Z2955 57),Z6944,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4556,(R Z7568 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,(R (R Z5485 u91 91) u124 124),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6466,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7068,Z3357,Z3357⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5069,(R (R Z7727 u46 46) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5744 u103 103) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2667,(R Z6664 u47 47),Z2667,Z2667⟩,⟨Z3642,Z7189,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,Z7320,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z5217 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u48 Z2038 48),Z6038,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u128 Z2893 128),(R Z6875 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4301 u124 124),(R Z7457 u46 46),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),Z5374,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2214 u47 47),Z6286,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3015 57),(R Z6979 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4612 u124 124),(R Z7602 u47 47),(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5538 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6524 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3462,Z7096,Z3462,Z3462⟩⟩,⟨⟨Z859,(R Z5092 u91 91),(R (R Z7759 u46 46) u94 94),Z859⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨Z2692,Z6718,Z2692,Z2692⟩,⟨Z3722,Z7215,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7239,(R u1 Z12 1)⟩,⟨Z917,(R Z5144 u103 103),Z7801,Z917⟩,⟨Z1818,(R Z5811 u124 124),Z1818,Z1818⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),Z6759,(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩⟩,⟨⟨(R u68 Z173 68),Z4168,Z7368,(R u68 Z173 68)⟩,⟨Z1118,(R Z5274 u124 124),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6118,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),Z6911,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4382,(R Z7486 u47 47),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5412 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z6361 u94 94),Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),Z7007,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4689,(R Z7656 u46 46),(R u78 Z679 78)⟩,⟨(R u62 Z1518 62),Z5572,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2574,Z6578,Z2574,Z2574⟩,⟨Z3547,(R (R Z7133 u46 46) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7263,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5169 u124 124),Z7835,(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5859,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z6798,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4223,Z7411,(R u65 Z219 65)⟩,⟨Z1155,(R Z5304 u124 124),Z1155,Z1155⟩,⟨(R Z2158 u46 46),Z6178,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6929 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4522 u103 103),(R Z7525 u94 94),(R u78 Z473 78)⟩,⟨Z1329,(R Z5467 u91 91),Z1329,Z1329⟩,⟨Z2272,Z6418,Z2272,Z2272⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z706 15),Z4719,(R Z7695 u94 94),(R u15 Z706 15)⟩,⟨Z1594,(R Z5719 u103 103),Z1594,Z1594⟩,⟨Z2623,Z6630,Z2623,Z2623⟩,⟨Z3594,Z7173,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R Z7290 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z5200,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z5990 u94 94),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u117 Z2834 117),Z6837,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4272 u103 103),Z7438,(R (R Z332 u79 79) u103 103)⟩,⟨Z1179,Z5334,Z1179,Z1179⟩,⟨Z2180,Z6242,Z2180,Z2180⟩,⟨(R u121 Z2982 121),Z6962,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4578 u124 124),(R Z7578 u94 94),(R u4 Z551 4)⟩,⟨Z1367,(R (R Z5496 u91 91) u124 124),Z1367,Z1367⟩,⟨Z2325,(R Z6478 u46 46),Z2325,Z2325⟩,⟨Z3375,(R Z7072 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5074,(R Z7735 u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1692 65),(R (R Z5751 u103 103) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R Z6678 u47 47),Z2672,Z2672⟩,⟨Z3671,Z7193,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3915 u91 91),Z7332,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5226,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6054,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u128 Z2899 128),Z6889,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4309,Z7462,(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),Z5381,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,Z6306,Z2220,Z2220⟩,⟨Z3067,Z6984,Z3067,Z3067⟩⟩,⟨⟨(R u68 Z589 68),Z4634,(R Z7615 u47 47),(R u68 Z589 68)⟩,⟨(R Z1470 u61 61),Z5543,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6537 u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3489,(R Z7104 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z888,(R Z5097 u91 91),(R (R Z7766 u47 47) u94 94),Z888⟩,⟨Z1762,Z5779,Z1762,Z1762⟩,⟨Z2698,Z6725,Z2698,Z2698⟩,⟨Z3733,Z7219,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7245 u47 47),(R u1 Z16 1)⟩,⟨Z941,Z5149,(R Z7809 u47 47),Z941⟩,⟨(R u4 Z1828 4),(R Z5825 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6767,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4178 u124 124),(R Z7385 u47 47),(R u1 Z180 1)⟩,⟨Z1125,Z5281,Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z6130 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z6915,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,Z7501,(R u65 Z427 65)⟩,⟨Z1288,(R Z5421 u91 91),Z1288,Z1288⟩,⟨(R u48 Z2243 48),Z6374,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u128 Z3242 128),Z7016,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4694,Z7667,(R u78 Z685 78)⟩,⟨(R u15 Z1565 15),Z5577,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2585 u54 54),(R Z6585 u46 46),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3566,(R Z7142 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7272,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5180 u124 124),(R (R Z7843 u46 46) u47 47),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R Z5870 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z6813,Z2806,Z2806⟩⟩,⟨⟨(R Z249 u14 14),Z4238,Z7418,(R Z249 u14 14)⟩,⟨Z1161,(R Z5311 u124 124),Z1161,Z1161⟩,⟨Z2163,(R Z6193 u94 94),Z2163,Z2163⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6935,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z482,(R Z4532 u103 103),Z7540,Z482⟩,⟨(R Z1337 u94 94),(R Z5473 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2292 u124 124),(R Z6434 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3335,Z7044,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z711 15),(R Z4728 u124 124),Z7703,(R u15 Z711 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5728 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2646,(R Z6644 u47 47),Z2646,Z2646⟩,⟨Z3603,Z7179,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,Z7298,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5205 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),Z6006,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2847 117),(R (R Z6845 u47 47) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4282,(R Z7444 u94 94),(R u4 Z339 4)⟩,⟨Z1186,Z5339,Z1186,Z1186⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u57 Z3001 57),(R Z6967 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4588,Z7586,(R u4 Z560 4)⟩,⟨Z1403,(R (R Z5503 u91 91) u124 124),Z1403,Z1403⟩,⟨Z2342,(R Z6493 u94 94),Z2342,Z2342⟩,⟨Z3412,Z7076,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z817 1),Z5080,(R (R Z7744 u46 46) u94 94),(R u1 Z817 1)⟩,⟨Z1706,Z5757,Z1706,Z1706⟩,⟨Z2678,(R (R Z6690 u46 46) u47 47),Z2678,Z2678⟩,⟨Z3682,(R Z7198 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4127,(R Z7340 u47 47),(R u68 Z161 68)⟩,⟨Z1087,Z5234,Z1087,Z1087⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6066,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u128 Z2903 128),(R Z6898 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4314 u91 91),Z7469,(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),Z5389,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z6318,Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z6990,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,(R Z4639 u124 124),Z7621,Z599⟩,⟨Z1484,(R Z5548 u124 124),Z1484,Z1484⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R Z6545 u94 94),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3498,Z7113,Z3498,Z3498⟩⟩,⟨⟨Z895,(R Z5104 u103 103),(R Z7779 u47 47),Z895⟩,⟨Z1782,Z5785,Z1782,Z1782⟩,⟨(R Z2713 u124 124),Z6734,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3739,(R Z7223 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R (R Z7253 u46 46) u94 94),(R u65 Z22 65)⟩,⟨Z966,Z5156,(R Z7819 u46 46),Z966⟩,⟨(R u4 Z1836 4),Z5831,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4188,(R Z7395 u47 47),(R u65 Z202 65)⟩,⟨Z1129,Z5288,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z6921,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4407,Z7510,Z436⟩,⟨Z1302,(R (R Z5428 u91 91) u124 124),Z1302,Z1302⟩,⟨(R u48 Z2253 48),(R Z6390 u47 47),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u128 Z3246 128),Z7022,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4705,Z7676,(R u78 Z693 78)⟩,⟨(R u15 Z1569 15),Z5583,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2605,Z6594,Z2605,Z2605⟩,⟨Z3577,(R Z7155 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,Z7278,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5186,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5962,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2810 53),Z6823,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4250,(R Z7424 u94 94),(R Z277 u102 102)⟩,⟨Z1167,(R Z5321 u91 91),Z1167,Z1167⟩,⟨Z2169,Z6210,Z2169,Z2169⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6940,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4542 u103 103) u124 124),Z7555,(R u15 Z512 15)⟩,⟨Z1346,(R (R Z5478 u91 91) u124 124),Z1346,Z1346⟩,⟨Z2313,(R Z6453 u94 94),Z2313,Z2313⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z719 15),Z5064,(R Z7720 u47 47),(R u15 Z719 15)⟩,⟨(R u96 Z1649 96),(R Z5739 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,(R Z6658 u46 46),Z2661,Z2661⟩,⟨Z3633,Z7183,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,(R Z7303 u46 46),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z5212 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2003 u47 47),(R Z6020 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2881 u54 54) u64 64),(R Z6866 u47 47),(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,(R Z7451 u94 94),(R u4 Z346 4)⟩,⟨Z1198,(R Z5369 u103 103),Z1198,Z1198⟩,⟨Z2191,Z6274,Z2191,Z2191⟩,⟨(R u57 Z3011 57),Z6973,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4604,(R (R Z7594 u47 47) u94 94),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),(R Z5533 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z6502,Z2347,Z2347⟩,⟨Z3418,Z7086,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R Z5085 u124 124),(R (R Z7750 u46 46) u94 94),(R u65 Z845 65)⟩,⟨(R u38 Z1729 38),Z5763,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2683,(R Z6704 u47 47),Z2683,Z2683⟩,⟨Z3710,(R Z7205 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4135,(R Z7350 u47 47),(R u68 Z165 68)⟩,⟨(R Z1098 u54 54),(R Z5263 u103 103),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6078,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2914 57),Z6903,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R Z4346 u91 91),Z7474,Z387⟩,⟨(R u96 Z1228 96),Z5396,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,(R Z6334 u46 46),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6998 u47 47) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4674,Z7638,(R u78 Z631 78)⟩,⟨(R Z1495 u94 94),Z5555,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6553 u46 46) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7119,Z3531,Z3531⟩⟩,⟨⟨Z903,Z5109,(R Z7784 u47 47),Z903⟩,⟨Z1793,(R Z5793 u124 124),Z1793,Z1793⟩,⟨(R Z2717 u124 124),(R Z6745 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3759,(R Z7228 u94 94),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R Z7235 u47 47),(R u1 Z9 1)⟩,⟨Z914,(R Z5138 u103 103),(R (R Z7791 u46 46) u47 47),Z914⟩,⟨(R Z1814 u103 103),Z5806,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),Z6752,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4159,Z7364,(R u68 Z170 68)⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6094,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),Z6908,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),Z7481,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5408,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),Z7004,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z644,Z4680,(R (R Z7649 u47 47) u94 94),Z644⟩,⟨Z1505,Z5562,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6561 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3542,Z7126,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,Z7260,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5164,(R (R Z7827 u46 46) u47 47),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5854 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6790 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4212 u103 103),Z7405,(R u65 Z213 65)⟩,⟨Z1148,(R Z5300 u124 124),Z1148,Z1148⟩,⟨Z2145,Z6162,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z6926,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4420,(R Z7519 u47 47),(R Z465 u14 14)⟩,⟨Z1316,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1316,Z1316⟩,⟨(R u48 Z2261 48),(R Z6409 u94 94),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R (R Z7031 u46 46) u47 47),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4712 u124 124),(R Z7691 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1581 96),(R Z5713 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2610,(R Z6618 u47 47),Z2610,Z2610⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,Z7285,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5194,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z1931 38),Z5982,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2821 53),Z6834,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z310,Z4258,Z7432,Z310⟩,⟨Z1176,Z5330,Z1176,Z1176⟩,⟨Z2177,(R Z6224 u47 47),Z2177,Z2177⟩,⟨(R u57 Z2956 57),Z6953,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4566,(R Z7574 u46 46),(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,(R Z5487 u91 91),Z1363,Z1363⟩,⟨(R (R Z2321 u47 47) u61 61),Z6469,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3359,Z7069,Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z5070 u124 124),(R Z7728 u46 46),Z758⟩,⟨Z1659,(R Z5746 u103 103),Z1659,Z1659⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,Z7323,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u48 (R u38 Z2041 38) 48),Z6042,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R u128 Z2894 128),(R (R Z6878 u46 46) u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4302 u124 124),(R Z7458 u47 47),(R u68 Z361 68)⟩,⟨(R u96 Z1210 96),Z5376,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨(R u121 Z3036 121),Z6980,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4617,Z7603,(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5539 u103 103) u124 124),Z1447,Z1447⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6526,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3465,(R Z7097 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z864,(R Z5093 u91 91),(R (R Z7760 u47 47) u94 94),Z864⟩,⟨Z1752,Z5775,Z1752,Z1752⟩,⟨Z2693,Z6719,Z2693,Z2693⟩,⟨Z3726,Z7216,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7242,(R u1 Z13 1)⟩,⟨Z935,(R (R Z5145 u103 103) u124 124),Z7803,Z935⟩,⟨(R u4 Z1822 4),(R Z5815 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z6760 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4171,(R Z7374 u47 47),(R u68 Z174 68)⟩,⟨Z1121,Z5276,Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6122,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2928 57),Z6912,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4385,(R Z7491 u94 94),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5414,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z6362 u94 94),Z2240,Z2240⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7010,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4690,(R Z7657 u47 47),(R u78 Z680 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5573,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,⟨Z3548,(R (R Z7134 u47 47) u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7266,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5171,(R (R Z7837 u46 46) u47 47),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5861 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2783 117),Z6800,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,Z4224,Z7412,Z225⟩,⟨Z1156,Z5306,Z1156,Z1156⟩,⟨(R Z2159 u46 46),Z6182,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2944 121),Z6930,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z476,(R Z4524 u103 103),(R (R Z7527 u46 46) u94 94),Z476⟩,⟨Z1330,(R Z5469 u91 91),Z1330,Z1330⟩,⟨(R (R Z2289 u112 112) u124 124),Z6422,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3323,Z7040,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z707 15),(R Z4725 u124 124),Z7699,(R u15 Z707 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5721 u103 103),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2634,Z6634,Z2634,Z2634⟩,⟨Z3595,Z7176,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,Z7295,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z5202,Z1018,Z1018⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5994,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u117 Z2836 117),(R Z6839 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4274,Z7439,(R (R Z333 u79 79) u103 103)⟩,⟨Z1180,Z5335,Z1180,Z1180⟩,⟨Z2183,Z6250,Z2183,Z2183⟩,⟨(R (R Z2998 u124 124) u126 126),Z6964,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4579 u124 124),Z7582,(R u4 Z554 4)⟩,⟨Z1394,(R Z5498 u91 91),Z1394,Z1394⟩,⟨Z2330,(R Z6482 u47 47),Z2330,Z2330⟩,⟨Z3376,Z7073,Z3376,Z3376⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5077 u103 103),(R Z7736 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1694 65),Z5753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,(R Z6680 u47 47),Z2673,Z2673⟩,⟨Z3675,Z7194,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3938,Z7334,(R u4 Z158 4)⟩,⟨Z1070,Z5230,Z1070,Z1070⟩,⟨(R u38 Z2046 38),Z6058,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u128 Z2900 128),(R Z6891 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R Z7465 u47 47),(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),Z5382,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2221,(R Z6309 u94 94),Z2221,Z2221⟩,⟨Z3072,Z6986,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4636,Z7616,(R u68 Z590 68)⟩,⟨(R Z1471 u61 61),Z5545,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u48 Z2472 48),(R Z6538 u94 94),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3491,Z7105,Z3491,Z3491⟩⟩,⟨⟨Z890,(R Z5098 u91 91),Z7770,Z890⟩,⟨(R Z1763 u102 102),(R Z5780 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2699,(R Z6728 u47 47),Z2699,Z2699⟩,⟨Z3735,Z7220,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,Z7246,(R u1 Z18 1)⟩,⟨Z942,Z5151,Z7810,Z942⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6770,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4179 u124 124),Z7386,(R u1 Z181 1)⟩,⟨(R Z1126 u94 94),(R Z5282 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6134,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6917,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,Z7503,(R u65 Z428 65)⟩,⟨Z1291,(R Z5423 u91 91),Z1291,Z1291⟩,⟨Z2245,Z6378,Z2245,Z2245⟩,⟨(R u128 Z3243 128),Z7017,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4696,(R Z7670 u47 47),(R u78 Z687 78)⟩,⟨Z1566,(R Z5578 u124 124),Z1566,Z1566⟩,⟨Z2598,(R Z6586 u46 46),Z2598,Z2598⟩,⟨Z3572,Z7143,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7274 u46 46),Z35⟩,⟨(R u4 Z989 4),Z5182,(R Z7846 u47 47),(R u4 Z989 4)⟩,⟨Z1865,(R Z5914 u94 94),Z1865,Z1865⟩,⟨(R u53 Z2807 53),(R Z6815 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4242 u124 124),(R Z7420 u47 47),(R u78 Z256 78)⟩,⟨Z1162,(R Z5313 u91 91),Z1162,Z1162⟩,⟨Z2164,(R Z6194 u94 94),Z2164,Z2164⟩,⟨(R u57 Z2948 57),(R Z6936 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4536 u103 103),(R Z7549 u47 47),(R u78 Z485 78)⟩,⟨Z1338,(R Z5475 u91 91),Z1338,Z1338⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6440 u47 47),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z713 15),Z5057,(R Z7708 u46 46),(R u15 Z713 15)⟩,⟨(R u96 Z1640 96),(R (R Z5729 u103 103) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,Z6646,Z2649,Z2649⟩,⟨Z3613,Z7180,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,Z7299,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5207,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1999 u47 47),Z6010,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2859,(R Z6846 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R Z7447 u94 94),(R u4 Z340 4)⟩,⟨Z1189,(R Z5363 u103 103),Z1189,Z1189⟩,⟨Z2187,Z6262,Z2187,Z2187⟩,⟨(R u57 Z3002 57),(R Z6968 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4590,(R Z7588 u94 94),(R u4 Z561 4)⟩,⟨Z1404,(R Z5505 u91 91),Z1404,Z1404⟩,⟨Z2344,(R Z6494 u94 94),Z2344,Z2344⟩,⟨Z3413,Z7077,Z3413,Z3413⟩⟩,⟨⟨Z833,Z5082,(R (R Z7745 u47 47) u94 94),Z833⟩,⟨Z1712,(R Z5758 u124 124),Z1712,Z1712⟩,⟨Z2679,(R (R Z6692 u46 46) u47 47),Z2679,Z2679⟩,⟨Z3683,(R Z7199 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4130 u91 91),Z7344,(R u68 Z162 68)⟩,⟨Z1088,(R Z5258 u103 103),Z1088,Z1088⟩,⟨(R (R Z2079 u102 102) u103 103),Z6070,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2904,Z6899,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4326 u91 91) u103 103),(R Z7470 u46 46),(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),Z5392,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z6322,Z2225,Z2225⟩,⟨Z3076,(R Z6992 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z611 15),(R Z4640 u124 124),(R (R Z7627 u46 46) u47 47),(R u15 Z611 15)⟩,⟨Z1485,Z5550,Z1485,Z1485⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6546 u94 94),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3503,(R Z7114 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z897,Z5105,Z7780,Z897⟩,⟨Z1787,(R Z5787 u124 124),Z1787,Z1787⟩,⟨(R Z2714 u124 124),Z6736,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3741,(R Z7224 u47 47),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7254 u47 47) u94 94),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),Z5159,(R Z7820 u47 47),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5832 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6782,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4190,Z7398,(R u65 Z206 65)⟩,⟨Z1134,(R Z5289 u124 124),Z1134,Z1134⟩,⟨Z2131,Z6150,Z2131,Z2131⟩,⟨(R u121 Z2936 121),(R Z6922 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,(R Z4410 u124 124),(R Z7512 u94 94),Z440⟩,⟨Z1305,(R Z5430 u91 91),Z1305,Z1305⟩,⟨(R u48 Z2254 48),(R Z6392 u47 47),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u128 Z3247 128),(R Z7023 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4706,(R Z7679 u47 47),(R u78 Z696 78)⟩,⟨(R u15 Z1570 15),(R Z5585 u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2606,Z6602,Z2606,Z2606⟩,⟨Z3581,Z7158,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R Z7279 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5187 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5966,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z6825 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4251,Z7425,Z281⟩,⟨Z1169,(R Z5323 u91 91),Z1169,Z1169⟩,⟨Z2173,Z6212,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6941,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z517,(R (R Z4544 u103 103) u124 124),(R Z7558 u47 47),Z517⟩,⟨Z1347,(R Z5480 u91 91),Z1347,Z1347⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6454 u94 94),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z722 15),Z5065,Z7721,(R u15 Z722 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5740 u103 103) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2663,(R Z6660 u46 46),Z2663,Z2663⟩,⟨Z3637,(R Z7184 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,(R Z7304 u47 47),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R Z5213 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R (R Z2883 u54 54) u64 64),Z6869,(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4295,Z7453,(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5370 u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R Z6278 u46 46),Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6976,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4608,(R Z7595 u94 94),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z5534 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2381 78),Z6510,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3420,Z7089,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),Z5087,(R (R Z7755 u46 46) u94 94),(R u65 Z849 65)⟩,⟨Z1736,Z5764,Z1736,Z1736⟩,⟨Z2684,Z6713,Z2684,Z2684⟩,⟨Z3716,Z7209,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4146 u103 103),Z7351,(R u68 Z166 68)⟩,⟨(R Z1100 u54 54),(R Z5264 u103 103),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6904,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4350 u91 91),(R Z7475 u46 46),(R u1 Z389 1)⟩,⟨Z1231,Z5403,Z1231,Z1231⟩,⟨Z2232,(R Z6336 u46 46),Z2232,Z2232⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R Z6999 u94 94),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4675,(R Z7640 u47 47),(R u78 Z632 78)⟩,⟨(R Z1496 u94 94),(R Z5556 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6554 u46 46) u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7122,Z3534,Z3534⟩⟩,⟨⟨Z905,Z5110,Z7785,Z905⟩,⟨Z1794,Z5795,Z1794,Z1794⟩,⟨(R Z2718 u124 124),Z6746,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3760,Z7229,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3776,Z7236,(R u1 Z10 1)⟩,⟨Z915,(R Z5140 u103 103),(R Z7792 u46 46),Z915⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6755,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4166,Z7365,(R u68 Z171 68)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z6909,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4378 u103 103),(R (R Z7483 u46 46) u47 47),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),(R Z5409 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨Z3211,(R Z7005 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z645,(R Z4682 u124 124),(R Z7650 u94 94),Z645⟩,⟨(R u62 Z1507 62),(R Z5563 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6562 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,(R Z7128 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R Z7261 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5166,(R Z7833 u46 46),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5856,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6791,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4214,(R Z7408 u47 47),(R u65 Z214 65)⟩,⟨Z1151,Z5302,Z1151,Z1151⟩,⟨Z2151,Z6170,Z2151,Z2151⟩,⟨(R u121 Z2941 121),Z6927,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4516 u103 103),Z7520,(R Z466 u14 14)⟩,⟨Z1317,(R (R Z5463 u91 91) u103 103),Z1317,Z1317⟩,⟨Z2266,(R Z6410 u94 94),Z2266,Z2266⟩,⟨Z3317,(R Z7032 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4717,(R (R Z7693 u46 46) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1583 96),(R (R Z5714 u103 103) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2611,(R Z6620 u47 47),Z2611,Z2611⟩,⟨Z3591,(R (R Z7167 u46 46) u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R (R Z7287 u46 46) u47 47),Z88⟩,⟨(R u68 Z1013 68),(R Z5197 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u38 Z1937 38),Z5986,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2822 53),(R Z6835 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4259,(R Z7434 u94 94),(R Z328 u79 79)⟩,⟨Z1177,Z5331,Z1177,Z1177⟩,⟨Z2178,Z6226,Z2178,Z2178⟩,⟨(R u121 Z2980 121),Z6957,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z546,Z4574,(R Z7575 u47 47),Z546⟩,⟨Z1364,(R Z5494 u91 91),Z1364,Z1364⟩,⟨Z2322,Z6470,Z2322,Z2322⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5072,(R Z7730 u47 47),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u1 Z1663 1),(R (R Z5747 u103 103) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z6674 u46 46),Z2669,Z2669⟩,⟨Z3649,Z7191,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R Z7329 u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5221 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z2042 38),Z6046,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u128 Z2896 128),Z6884,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4303 u124 124),Z7459,(R u68 Z365 68)⟩,⟨Z1212,Z5378,Z1212,Z1212⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z6982 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4619,Z7606,(R u68 Z586 68)⟩,⟨Z1450,(R Z5541 u103 103),Z1450,Z1450⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6533 u94 94),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3481,Z7098,Z3481,Z3481⟩⟩,⟨⟨Z882,(R Z5094 u91 91),(R Z7761 u94 94),Z882⟩,⟨(R Z1760 u102 102),(R Z5776 u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2695,Z6720,Z2695,Z2695⟩,⟨Z3729,(R Z7217 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,Z7243,(R u1 Z14 1)⟩,⟨Z938,(R Z5147 u103 103),(R Z7805 u47 47),Z938⟩,⟨(R u4 Z1825 4),Z5823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z6761 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z4172,Z7377,Z175⟩,⟨(R Z1123 u94 94),Z5277,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6913 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4390,Z7492,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5416 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7013 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4691,Z7661,(R u78 Z682 78)⟩,⟨Z1553,(R Z5574 u124 124),Z1553,Z1553⟩,⟨(R Z2581 u54 54),Z6581,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3550,(R Z7135 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7268 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z5178,(R Z7838 u46 46),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z5863 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),(R Z6803 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z228,Z4230,Z7416,Z228⟩,⟨Z1158,(R Z5307 u124 124),Z1158,Z1158⟩,⟨(R Z2161 u46 46),Z6186,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2945 121),Z6933,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4530 u103 103),(R (R Z7528 u47 47) u94 94),(R u78 Z478 78)⟩,⟨(R Z1335 u94 94),(R (R Z5470 u91 91) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2290 u112 112),Z6426,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3331,Z7041,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z708 15),(R Z4726 u124 124),(R Z7701 u46 46),(R u15 Z708 15)⟩,⟨(R u96 Z1637 96),(R (R Z5722 u103 103) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2635,(R Z6638 u46 46),Z2635,Z2635⟩,⟨Z3596,Z7177,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,Z7296,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5998,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u117 Z2843 117),(R Z6842 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z4275,(R Z7441 u47 47),Z334⟩,⟨Z1181,Z5336,Z1181,Z1181⟩,⟨Z2184,(R Z6253 u94 94),Z2184,Z2184⟩,⟨Z2999,Z6965,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R Z4580 u124 124),(R Z7584 u46 46),(R u4 Z555 4)⟩,⟨Z1396,(R (R Z5500 u91 91) u124 124),Z1396,Z1396⟩,⟨Z2334,(R Z6484 u47 47),Z2334,Z2334⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩,⟨⟨Z811,Z5078,(R (R Z7737 u46 46) u94 94),Z811⟩,⟨(R u65 Z1698 65),Z5755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩,⟨Z3677,Z7196,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4122,Z7337,(R u68 Z159 68)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R u48 Z2047 48),(R Z6061 u94 94),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2901,Z6892,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z372 68),Z4311,Z7466,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),Z5386,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,(R Z6310 u94 94),Z2222,Z2222⟩,⟨(R Z3073 u64 64),Z6987,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4637 u124 124),(R Z7619 u46 46),(R u68 Z592 68)⟩,⟨(R Z1472 u61 61),Z5546,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R Z6541 u94 94),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩,⟨⟨Z891,(R (R Z5099 u91 91) u124 124),Z7776,Z891⟩,⟨(R Z1764 u102 102),Z5782,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2704,Z6729,Z2704,Z2704⟩,⟨Z3737,Z7221,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7248 u94 94),(R u65 Z20 65)⟩,⟨Z956,Z5153,(R (R Z7812 u46 46) u47 47),Z956⟩,⟨(R u4 Z1833 4),Z5828,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z6776 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4180 u124 124),(R Z7389 u47 47),(R u1 Z182 1)⟩,⟨(R Z1127 u94 94),Z5284,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6919,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4405,Z7506,(R u65 Z430 65)⟩,⟨Z1299,(R Z5426 u91 91),Z1299,Z1299⟩,⟨(R u48 Z2247 48),Z6382,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u128 Z3244 128),(R Z7019 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4698 u124 124),(R Z7674 u46 46),(R u78 Z689 78)⟩,⟨(R u15 Z1567 15),Z5580,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2599,(R Z6589 u47 47),Z2599,Z2599⟩,⟨Z3574,Z7146,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R Z7275 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z5183,(R (R Z7849 u46 46) u47 47),(R u4 Z990 4)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z6816,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4244 u124 124),Z7421,(R u78 Z262 78)⟩,⟨Z1163,(R (R Z5316 u91 91) u103 103),Z1163,Z1163⟩,⟨Z2166,Z6202,Z2166,Z2166⟩,⟨(R u57 Z2949 57),Z6937,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z490,(R Z4538 u103 103),(R Z7553 u46 46),Z490⟩,⟨(R Z1339 u94 94),(R Z5476 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6442,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3339,(R Z7050 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z716 15),(R Z5058 u91 91),Z7712,(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5731 u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2658,Z6653,Z2658,Z2658⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,Z7301,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5208 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2001 u47 47),(R Z6014 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R Z6853 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),Z4291,(R (R Z7449 u46 46) u94 94),(R u4 Z341 4)⟩,⟨Z1192,(R Z5365 u103 103),Z1192,Z1192⟩,⟨Z2188,Z6266,Z2188,Z2188⟩,⟨(R u57 Z3003 57),Z6969,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4592,(R Z7589 u94 94),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R (R Z5507 u91 91) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2345,Z6498,Z2345,Z2345⟩,⟨Z3415,(R Z7079 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z5083,(R Z7746 u94 94),(R u65 Z840 65)⟩,⟨(R u38 Z1724 38),Z5760,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2680,(R Z6694 u46 46),Z2680,Z2680⟩,⟨Z3684,Z7200,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4132 u91 91),Z7347,(R u68 Z163 68)⟩,⟨Z1090,(R Z5260 u103 103),Z1090,Z1090⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6074,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u128 Z2905 128),Z6901,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4328 u91 91) u103 103),(R Z7471 u47 47),(R u68 Z379 68)⟩,⟨Z1224,Z5393,Z1224,Z1224⟩,⟨Z2226,Z6326,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6995 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4646,(R Z7628 u46 46),(R u15 Z613 15)⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨Z2507,(R Z6549 u94 94),Z2507,Z2507⟩,⟨Z3505,(R Z7115 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z899,Z5106,Z7782,Z899⟩,⟨Z1788,Z5791,Z1788,Z1788⟩,⟨Z2715,Z6740,Z2715,Z2715⟩,⟨Z3756,Z7225,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R Z7255 u94 94),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),Z5160,Z7821,(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5834,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z6784,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4194 u91 91),Z7399,(R u65 Z207 65)⟩,⟨Z1135,Z5291,Z1135,Z1135⟩,⟨Z2136,(R Z6154 u46 46),Z2136,Z2136⟩,⟨(R u121 Z2937 121),Z6923,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4412 u124 124),Z7513,(R Z461 u14 14)⟩,⟨Z1310,(R (R Z5456 u91 91) u103 103),Z1310,Z1310⟩,⟨(R u48 Z2255 48),Z6394,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3256,(R Z7024 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4707,Z7680,(R (R u78 Z699 78) u94 94)⟩,⟨Z1571,(R Z5708 u103 103),Z1571,Z1571⟩,⟨Z2607,Z6606,Z2607,Z2607⟩,⟨Z3583,(R Z7160 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3840,(R Z7280 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5189,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z5970,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),(R Z6826 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4252,Z7428,(R u15 Z289 15)⟩,⟨Z1172,(R (R Z5324 u91 91) u124 124),Z1172,Z1172⟩,⟨Z2174,Z6214,Z2174,Z2174⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6942 u46 46),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4550 u103 103),(R Z7562 u46 46),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,(R Z5482 u91 91),Z1349,Z1349⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6458,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3353,(R Z7065 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5067,(R Z7724 u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5742 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2665,(R Z6661 u47 47),Z2665,Z2665⟩,⟨Z3639,(R Z7185 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3881,Z7305,(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R Z5214 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6030,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R (R Z2885 u54 54) u64 64),(R Z6871 u47 47),(R (R Z2885 u54 54) u64 64),(R (R Z2885 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4296,Z7455,(R u4 Z351 4)⟩,⟨Z1205,(R Z5372 u103 103),Z1205,Z1205⟩,⟨(R Z2210 u47 47),(R Z6282 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z6977,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4609 u124 124),Z7599,(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R Z5536 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z6514,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3422,(R Z7091 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z5088 u91 91),(R (R Z7756 u47 47) u94 94),(R u65 Z851 65)⟩,⟨Z1740,(R Z5765 u124 124),Z1740,Z1740⟩,⟨Z2689,Z6714,Z2689,Z2689⟩,⟨Z3718,(R Z7212 u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4148 u103 103),(R Z7353 u94 94),(R u68 Z167 68)⟩,⟨(R Z1101 u54 54),(R (R Z5265 u103 103) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2086 57),(R Z6086 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6905,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4354 u91 91),(R Z7476 u47 47),(R u1 Z392 1)⟩,⟨Z1235,Z5404,Z1235,Z1235⟩,⟨Z2233,(R Z6338 u47 47),Z2233,Z2233⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z7001,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4676,Z7641,(R u78 Z633 78)⟩,⟨(R Z1497 u94 94),Z5558,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6557 u47 47) u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3536,Z7123,Z3536,Z3536⟩⟩,⟨⟨Z908,Z5111,(R Z7787 u46 46),Z908⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6748,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3761,Z7232,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R Z7238 u94 94),(R u1 Z11 1)⟩,⟨Z916,(R Z5142 u103 103),(R Z7800 u47 47),Z916⟩,⟨(R Z1817 u103 103),(R Z5808 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),Z6758,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4167,(R Z7367 u47 47),(R u68 Z172 68)⟩,⟨Z1115,Z5273,Z1115,Z1115⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),Z6910,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4380 u103 103),(R Z7484 u46 46),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7006 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4684 u124 124),Z7654,(R Z651 u79 79)⟩,⟨(R u62 Z1509 62),Z5565,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,⟨Z3546,(R Z7131 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7262 u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5168,(R Z7834 u47 47),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5857 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6797,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4222,Z7409,(R u65 Z218 65)⟩,⟨Z1153,Z5303,Z1153,Z1153⟩,⟨(R Z2157 u46 46),Z6174,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6928 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4520 u103 103),(R Z7522 u94 94),(R u78 Z472 78)⟩,⟨Z1328,(R Z5465 u91 91),Z1328,Z1328⟩,⟨Z2270,Z6414,Z2270,Z2270⟩,⟨Z3319,(R Z7034 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4718,(R (R Z7694 u47 47) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1588 96),(R Z5716 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2613,Z6622,Z2613,Z2613⟩,⟨Z3593,(R Z7168 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R Z7288 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z5198,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z5989 u94 94),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u117 Z2833 117),(R Z6836 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4270 u103 103),Z7435,(R (R Z329 u79 79) u103 103)⟩,⟨Z1178,Z5332,Z1178,Z1178⟩,⟨Z2179,Z6234,Z2179,Z2179⟩,⟨(R u121 Z2981 121),(R Z6961 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4576,Z7576,(R u4 Z548 4)⟩,⟨Z1365,(R Z5495 u91 91),Z1365,Z1365⟩,⟨Z2323,Z6474,Z2323,Z2323⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5073 u91 91),(R Z7733 u94 94),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u65 Z1689 65),(R Z5749 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z6676 u46 46),Z2671,Z2671⟩,⟨Z3651,(R Z7192 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3907,Z7330,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5224 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6050,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨Z2897,Z6886,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z366 68),(R Z4304 u124 124),Z7461,(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),(R Z5379 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z6983,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R Z7609 u47 47),(R u68 Z587 68)⟩,⟨(R Z1469 u61 61),Z5542,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6534 u94 94),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨Z885,(R Z5096 u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),Z885⟩,⟨(R Z1761 u102 102),Z5778,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2696,Z6722,Z2696,Z2696⟩,⟨Z3732,Z7218,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7244 u46 46),(R u1 Z15 1)⟩,⟨Z940,Z5148,Z7806,Z940⟩,⟨(R u4 Z1827 4),Z5824,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6764,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4175,Z7383,(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),Z5280,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6129 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2930 121),(R Z6914 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,Z7499,(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R (R Z5420 u91 91) u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R (R Z3237 u47 47) u61 61),Z7014,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u78 Z683 78),Z4692,(R Z7663 u46 46),(R u78 Z683 78)⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨(R Z2582 u54 54),Z6582,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3551,Z7139,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z7269 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z5179,(R Z7840 u47 47),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5867 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2805 u102 102) u126 126),Z6809,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u38 Z244 38),Z4234,Z7417,(R u38 Z244 38)⟩,⟨Z1160,Z5309,Z1160,Z1160⟩,⟨(R Z2162 u46 46),Z6190,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2946,Z6934,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z479 78),(R Z4531 u103 103),Z7533,(R u78 Z479 78)⟩,⟨(R Z1336 u94 94),(R Z5472 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6430,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3333,Z7042,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z710 15),(R Z4727 u124 124),(R Z7702 u47 47),(R u15 Z710 15)⟩,⟨(R u96 Z1638 96),(R Z5726 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,(R Z6642 u47 47),Z2639,Z2639⟩,⟨Z3601,(R Z7178 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R Z7297 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z5204,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6002,Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R (R Z6844 u46 46) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4278,Z7442,(R u4 Z335 4)⟩,⟨Z1182,(R Z5337 u124 124),Z1182,Z1182⟩,⟨Z2185,(R Z6254 u94 94),Z2185,Z2185⟩,⟨(R u57 Z3000 57),Z6966,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4586,(R Z7585 u47 47),(R u4 Z557 4)⟩,⟨Z1398,(R Z5502 u91 91),Z1398,Z1398⟩,⟨Z2336,Z6486,Z2336,Z2336⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),Z5079,(R (R Z7738 u47 47) u94 94),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5756,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R (R Z6689 u46 46) u47 47),Z2677,Z2677⟩,⟨Z3680,Z7197,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4126,Z7338,(R u68 Z160 68)⟩,⟨Z1082,(R Z5232 u124 124),Z1082,Z1082⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z6062 u94 94),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u128 Z2902 128),Z6895,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4312,Z7468,(R u68 Z373 68)⟩,⟨Z1221,(R Z5387 u124 124),Z1221,Z1221⟩,⟨Z2223,Z6314,Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z6989 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z595,(R Z4638 u124 124),(R Z7620 u47 47),Z595⟩,⟨(R Z1473 u61 61),Z5547,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R Z6542 u94 94),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩,⟨⟨Z892,(R Z5101 u91 91),(R Z7778 u46 46),Z892⟩,⟨Z1765,(R Z5783 u124 124),Z1765,Z1765⟩,⟨Z2705,Z6733,Z2705,Z2705⟩,⟨Z3738,Z7222,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7251 u94 94),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R Z5154 u124 124),Z7818,(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5829 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6780,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4186,(R (R Z7392 u46 46) u47 47),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),Z5287,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6920,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R Z7509 u47 47),(R u65 Z431 65)⟩,⟨Z1300,(R Z5427 u91 91),Z1300,Z1300⟩,⟨(R u48 Z2248 48),(R Z6386 u46 46),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u128 Z3245 128),Z7020,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4700 u124 124),(R Z7675 u47 47),(R u78 Z691 78)⟩,⟨Z1568,(R Z5581 u124 124),Z1568,Z1568⟩,⟨Z2602,(R Z6592 u47 47),Z2602,Z2602⟩,⟨Z3575,Z7152,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,Z7276,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5184 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z5958,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2809 53),Z6820,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4249,Z7423,(R u78 Z268 78)⟩,⟨Z1165,(R Z5319 u91 91),Z1165,Z1165⟩,⟨Z2167,Z6206,Z2167,Z2167⟩,⟨(R u57 Z2950 57),Z6938,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R Z4540 u103 103),(R Z7554 u47 47),Z493⟩,⟨(R Z1340 u94 94),(R Z5477 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3341,Z7051,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z717 15),Z5059,(R Z7719 u46 46),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5738 u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2660,Z6654,Z2660,Z2660⟩,⟨Z3632,Z7182,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3878,Z7302,(R u4 Z143 4)⟩,⟨Z1044,(R (R Z5211 u91 91) u103 103),Z1044,Z1044⟩,⟨(R Z2002 u47 47),(R Z6018 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2880 u54 54) u64 64),Z6857,(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4292,(R (R Z7450 u47 47) u94 94),(R u4 Z345 4)⟩,⟨Z1195,(R Z5367 u103 103),Z1195,Z1195⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z6972 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4600,(R (R Z7593 u46 46) u94 94),(R u4 Z564 4)⟩,⟨Z1418,(R Z5532 u103 103),Z1418,Z1418⟩,⟨Z2346,Z6501,Z2346,Z2346⟩,⟨Z3417,Z7080,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z5084,(R Z7748 u94 94),(R u65 Z843 65)⟩,⟨Z1726,Z5762,Z1726,Z1726⟩,⟨Z2681,(R Z6702 u47 47),Z2681,Z2681⟩,⟨Z3686,Z7204,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4134,Z7348,(R u68 Z164 68)⟩,⟨Z1093,(R Z5262 u103 103),Z1093,Z1093⟩,⟨(R (R Z2081 u103 103) u112 112),Z6077,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2908,Z6902,Z2908,Z2908⟩⟩,⟨⟨Z384,(R Z4330 u91 91),Z7472,Z384⟩,⟨(R u96 Z1226 96),(R Z5394 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,Z6330,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6997 u46 46) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4648,Z7637,(R u15 Z615 15)⟩,⟨Z1490,Z5554,Z1490,Z1490⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6550 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3521,Z7116,Z3521,Z3521⟩⟩,⟨⟨Z901,Z5107,(R Z7783 u46 46),Z901⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,⟨(R Z2716 u124 124),Z6742,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3758,Z7227,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,Z7257,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z5161,(R Z7824 u47 47),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5836 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6785,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4198,Z7400,(R u65 Z208 65)⟩,⟨Z1137,Z5298,Z1137,Z1137⟩,⟨Z2138,(R Z6158 u47 47),Z2138,Z2138⟩,⟨(R u121 Z2938 121),Z6924,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4418,Z7516,(R Z462 u14 14)⟩,⟨Z1311,(R (R Z5458 u91 91) u103 103),Z1311,Z1311⟩,⟨Z2256,Z6402,Z2256,Z2256⟩,⟨Z3263,Z7025,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z700 78),Z4708,(R (R Z7682 u46 46) u47 47),(R u78 Z700 78)⟩,⟨(R u15 Z1572 15),(R Z5709 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2608,Z6610,Z2608,Z2608⟩,⟨Z3585,Z7161,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,Z7281,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5191 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z5974,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z6827,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4254 u91 91),(R Z7430 u46 46),(R u15 Z301 15)⟩,⟨Z1174,(R Z5326 u91 91),Z1174,Z1174⟩,⟨Z2175,(R Z6218 u46 46),Z2175,Z2175⟩,⟨(R u57 Z2954 57),(R Z6943 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4552 u103 103),Z7567,(R Z543 u91 91)⟩,⟨Z1350,(R Z5484 u91 91),Z1350,Z1350⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6462,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3355,Z7066,Z3355,Z3355⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5068,Z7725,(R (R u15 Z729 15) u47 47)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5743 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2666,(R Z6662 u47 47),Z2666,Z2666⟩,⟨Z3641,Z7186,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R Z7317 u47 47),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R Z5216 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u38 Z2033 38),Z6034,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u128 Z2890 128),Z6872,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4298,Z7456,(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),Z5373,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u47 47),(R Z6284 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),(R Z6978 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4611 u124 124),(R Z7601 u46 46),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R Z5537 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2439,(R Z6518 u46 46),Z2439,Z2439⟩,⟨Z3430,(R Z7092 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5091 u91 91) u103 103),(R Z7757 u94 94),(R u65 Z854 65)⟩,⟨Z1741,Z5767,Z1741,Z1741⟩,⟨Z2690,Z6716,Z2690,Z2690⟩,⟨Z3719,Z7213,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4150,(R (R Z7359 u47 47) u94 94),(R u68 Z168 68)⟩,⟨Z1103,(R Z5267 u103 103),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6090 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z6906,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4358 u91 91) u124 124),Z7477,(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5405 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R Z6340 u47 47),Z2234,Z2234⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7002,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4678,(R Z7643 u94 94),(R u78 Z634 78)⟩,⟨(R Z1498 u94 94),Z5560,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6558 u47 47) u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3538,(R Z7124 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z911,(R Z5112 u124 124),(R Z7788 u47 47),Z911⟩,⟨Z1805,Z5803,Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6749,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3762,Z7233,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39125 ok39125)
