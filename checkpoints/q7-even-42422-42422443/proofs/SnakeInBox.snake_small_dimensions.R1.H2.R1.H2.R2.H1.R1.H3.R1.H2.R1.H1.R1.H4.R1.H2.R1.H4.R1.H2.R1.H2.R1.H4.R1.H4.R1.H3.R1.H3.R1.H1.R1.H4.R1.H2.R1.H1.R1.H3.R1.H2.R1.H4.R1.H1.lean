import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s31234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 122060556402776) (lf 90117)) (node (lf 6641602578041397330052) (lf 1144039660281692190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 972858890016981012) (lf 4899528773) (lf 4899528773)) (node (lf 134706081079461) (lf 6125012668180596998164) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11476885643) (lf 139649519812615) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 1144046258425298990) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966988999) (lf 124809335144496) (lf 14966988999) (lf 14966988999)) (node (lf 1958125) (lf 6125039693076896153626) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 1080989263820882020) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1117004865827668044) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 999877191997177868) (lf 48934106587207) (lf 48934106587207)) (node (lf 974965) (lf 103364830937120) (lf 974965) (lf 974965))) (node (node (lf 18143888236565) (lf 123151745450012) (lf 18143888236565) (lf 18143888236565)) (node (lf 279255615845777434) (lf 1144046261378089050) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 15034196186) (lf 990906276626694156) (lf 15034196186) (lf 15034196186)) (node (lf 16712016089) (lf 7674674293757002055728) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1116987273641623596) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 1022435873004388378) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 720657308400746516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 139650057412660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 1144034164199866420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065127054) (lf 15235514556) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 925805) (lf 792718200973688858) (lf 925805) (lf 925805))) (node (node (lf 1302681) (lf 783713199668314140) (lf 1302681) (lf 1302681)) (node (lf 31339638579237) (lf 139652338729044) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 6493947545257412608012) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 999907979665391648) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 1035953265466703900) (lf 122606352326811) (lf 122606352326811)) (node (lf 174826577149982) (lf 1144050660229972070) (lf 174826577149982) (lf 174826577149982)) (node (lf 122610245099679) (lf 6125012664882062114830) (lf 122610245099679) (lf 122610245099679)) (node (lf 2040033) (lf 1044956071641022512) (lf 2040033) (lf 2040033)))) (node (node (node (lf 139271) (lf 17046740999) (lf 139271) (lf 139271)) (node (lf 15637749927) (lf 1144046258291081260) (lf 15637749927) (lf 15637749927)) (node (lf 1794251) (lf 1022435873407041568) (lf 1794251) (lf 1794251)) (node (lf 62129454227529) (lf 792714902438805524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 131403384938639) (lf 963872580610719802) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 124809469526084) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 120956614328346) (lf 7584211047) (lf 7584211047))) (node (node (lf 1777817) (lf 981880382318559260) (lf 1777817) (lf 1777817)) (node (lf 9002857885867424759972) (lf 1080990361923141716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 7674566187574735667212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 990893084097576996) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756950164884619280) (lf 1144009973467299870) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 138003474382860) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 999887087736193038) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 118759872987198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 837756396002066439) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 1026916379263664174) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 1044959919126413348) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 1044938477575929876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940557) (lf 1035945570965700694) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 9150593969139103825978) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 124809469689944) (lf 6107619411) (lf 6107619411)) (node (lf 508967238281003088) (lf 999890387479085088) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 50031738707979) (lf 963872580610506780) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 9150611998930776129622) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033282596890) (lf 8560081960708442816524) (lf 50033282596890) (lf 50033282596890)) (node (lf 2023655) (lf 1044957170347343908) (lf 2023655) (lf 2023655))) (node (node (lf 8338730055520019054755) (lf 1116979577060229150) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 124809334865934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8302034753247350751392) (lf 999895883829346318) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227941) (lf 122060286918718) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 1144050655398133790) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 138003474448404) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 693635710636474388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 24740957888523) (lf 139649654046725) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390243469) (lf 1144026467618357300) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966988943) (lf 124806918291512) (lf 14966988943) (lf 14966988943)) (node (lf 1941675) (lf 720660606935629850) (lf 1941675) (lf 1941675))) (node (node (lf 46732801155093) (lf 139653278638180) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 1144031966787190860) (lf 3959840787) (lf 3959840787)) (node (lf 14564384979) (lf 6493920523659648335884) (lf 14564384979) (lf 14564384979)) (node (lf 811091) (lf 122058408460320) (lf 811091) (lf 811091))) (node (node (lf 17594132414484) (lf 136347495596060) (lf 17594132414484) (lf 17594132414484)) (node (lf 1126003273486450858) (lf 9150612004428334268512) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025195735) (lf 122060555780108) (lf 123710025195735) (lf 123710025195735)) (node (lf 9187586568371679461560) (lf 882808892869345328) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 9150548925446248644652) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 138003608715290) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 990879888884105236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961376916589078724614) (lf 102260219002885) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 8486529193584326639668) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 127558584074344) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 828746997992718362) (lf 7315693645) (lf 7315693645))) (node (node (lf 1761427) (lf 1008893184392282140) (lf 1761427) (lf 1761427)) (node (lf 522448346657734676) (lf 1080983764853276756) (lf 522448346657734676) (lf 522448346657734676)) (node (lf 53332287348809) (lf 7305604284502109274124) (lf 53332287348809) (lf 53332287348809)) (node (lf 1728691) (lf 990910676015448096) (lf 1728691) (lf 1728691))) (node (node (lf 14966579355) (lf 1080990361923141660) (lf 14966579355) (lf 14966579355)) (node (lf 1548473) (lf 1022401787203895308) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 693632412101591054) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 120958897029176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 98959536390151) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 837765193840148526) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 138003608764448) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 990888684977258516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 123151745449989) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866318) (lf 1035930175722389562) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16174948497) (lf 124809335324742) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 999913476820959258) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416458905) (lf 1116988373152940060) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 139654083772500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043081) (lf 8560009903114404757516) (lf 136903762043081) (lf 136903762043081)) (node (lf 136355885383860) (lf 936852087592583204) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15100813471) (lf 1144013272002232350) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 1022398488803180558) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 990882087504740366) (lf 15101321433) (lf 15101321433)) (node (lf 3195157) (lf 120960239239248) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 1080950779503951877) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 139649654358062) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022431475763118118) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 122055723302932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 139652338728967) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 1144039662160740410) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 127558584336488) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 7231916398394055458848) (lf 16175194345) (lf 16175194345))) (node (node (lf 120407194820755) (lf 1080966172666970140) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515673) (lf 1144046261109653590) (lf 1515673) (lf 1515673)) (node (lf 121510733439131) (lf 103363488759820) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440164409) (lf 999895885439959078) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528894275619) (lf 8855401012569777553438) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878649892996) (lf 1044959917650018318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 972855590743687182) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 8264952087519248678956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1130491477735243802) (lf 7047094345) (lf 7047094345)) (node (lf 4353927054535982596166) (lf 990876590349172756) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 81000833945388945089052676) (lf 918833285130780677) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1026919677798547508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966939791) (lf 1022435875017654328) (lf 14966939791) (lf 14966939791)) (node (lf 1958059) (lf 990879889286758426) (lf 1958059) (lf 1958059))) (node (node (lf 83418980840616371656237060) (lf 139653412855910) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 1144040762880344140) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 7231790286609372577804) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 120957016981536) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 1080981565829988380) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 9150666047623862812768) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321431) (lf 6051198666989325418510) (lf 15101321431) (lf 15101321431)) (node (lf 17114783967) (lf 120958090723376) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 565253) (lf 3342681) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 8412724198492798189612) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022413883174158368) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498697) (lf 846766899831537684) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10671497359) (lf 1080966172666970117) (lf 10671497359) (lf 10671497359)) (node (lf 4058562945784431853606) (lf 8855473082258443518004) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 62128917192721) (lf 15235514430) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315497005) (lf 103364428283930) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 981879282806915100) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995733) (lf 1035951066443415636) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882073) (lf 999883789067042828) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131109) (lf 1044957170078908448) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 139654083772444) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 1022413881831981068) (lf 1515697) (lf 1515697)) (node (lf 9371954918371161194654) (lf 6051252710184853962766) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211529) (lf 999906881764360248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 131948911755269) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 486432745389113412) (lf 1022418281489170468) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 132506789404901) (lf 7969822183543728963604) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 131948912214021) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 8265105217603160948794) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 972891875365814352) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958119) (lf 1044957169676255258) (lf 1958119) (lf 1958119))) (node (node (lf 32437673631771) (lf 1008905279020367900) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 8486484176279750525014) (lf 1466535) (lf 1466535)) (node (lf 1117015867454570648) (lf 999890386136907788) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986798679) (lf 120957285416996) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 7896125284738862252062) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1022408384407977998) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 7969741115451901263886) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 14899970236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 5033385995) (lf 139648580173829) (lf 5033385995) (lf 5033385995)) (node (lf 26941055131661) (lf 1144031964773924910) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 138003608813606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 999907978860085268) (lf 893003) (lf 893003))) (node (node (lf 1220755) (lf 139652607549530) (lf 1220755) (lf 1220755)) (node (lf 132503030833321) (lf 1144046259230605370) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972369429) (lf 5903597691702104670220) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177961) (lf 999895885037305888) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868947) (lf 963882476215304220) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622825) (lf 9150593986731289870426) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 122058408296460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 545000433883217976) (lf 122058408509478) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 88253503491431971867082756) (lf 8855419026968287068190) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022408384810631188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 990900779202691086) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 122060556238916) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1144026467081486380) (lf 15503532199) (lf 15503532199)) (node (lf 14564270279) (lf 124807187480602) (lf 14564270279) (lf 14564270279)) (node (lf 4353927053985891008550) (lf 6125039689778361270292) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 112711552868493) (lf 1008905279020367877) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 9150548929844295155764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065159878) (lf 1044959920468590648) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056363) (lf 999889287564787738) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 139654083772423) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 1026938369496236116) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 999880490532110348) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 7969876233336327274528) (lf 2056439) (lf 2056439))) (node (node (lf 34636696870927) (lf 1117012562409111580) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058221) (lf 1144040764490956900) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 666610814337318926) (lf 15101321375) (lf 15101321375)) (node (lf 2089209) (lf 999913478297354288) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 8855464070661142249516) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 124805307678752) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 747678906165018644) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745222795) (lf 139650460065850) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 1144046258827952180) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1022425980218163268) (lf 14027432137) (lf 14027432137)) (node (lf 15906676941) (lf 122058408411162) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 139649519812636) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 1035953265466703956) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 6789122472035066576908) (lf 66526426865689) (lf 66526426865689)) (node (lf 958549) (lf 792723698531827748) (lf 958549) (lf 958549))) (node (node (lf 53328528777241) (lf 783713202218582046) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1022425976460066828) (lf 1597507) (lf 1597507)) (node (lf 53332220182560) (lf 846764700405596174) (lf 53332220182560) (lf 53332220182560)) (node (lf 3326217) (lf 999917876880801848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 17046741020) (lf 1253521) (lf 1253521)) (node (lf 11745468587) (lf 1144026467215704110) (lf 11745468587) (lf 11745468587)) (node (lf 486432745389064204) (lf 1022431475628900388) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 136904835915977) (lf 936852086518841364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 136347495596039) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672337) (lf 8265123232001670463546) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 124809469624400) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 846766900636844064) (lf 1958063) (lf 1958063))) (node (node (lf 50031738724379) (lf 1116991671687872540) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119897) (lf 8855446079352376918102) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 7674638245168773726220) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 999913477492047908) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013838499) (lf 1008893184392724510) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1022424877082640398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 846773496498749454) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 122059078811710) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13624254603) (lf 1008900880973791237) (lf 13624254603) (lf 13624254603)) (node (lf 486415151055323148) (lf 1144037462332145710) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 8707854107422429315212) (lf 124807187660848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 999917874464882708) (lf 811083) (lf 811083))) (node (node (lf 1269907) (lf 139653010202720) (lf 1269907) (lf 1269907)) (node (lf 16174686377) (lf 1008918473160163404) (lf 16174686377) (lf 16174686377)) (node (lf 522465940991524884) (lf 846754804666581004) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 16175145137) (lf 7969822190140798730272) (lf 16175145137) (lf 16175145137))) (node (node (lf 981886983952621714) (lf 1117004865827602460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293674) (lf 9150612001129799385178) (lf 34088820293674) (lf 34088820293674)) (node (lf 9224371956382669815962) (lf 122055186432012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 999913477626265638) (lf 16712130793) (lf 16712130793))) (node (node (lf 125906229436579) (lf 1144037461258403870) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 124804502372372) (lf 127008023044291) (lf 127008023044291)) (node (lf 4280131069392286416932) (lf 990910674807488526) (lf 4280131069392286416932) (lf 4280131069392286416932)) (node (lf 3195187) (lf 1044957172629045318) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 1044956074325377112) (lf 90119)) (node (lf 8412490009117514285188) (lf 1144040759793336350) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1022435872601735188) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 6493947549655459119124) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624369291) (lf 837765192095219717) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 1144050656471875630) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 138003474677808) (lf 16040730823) (lf 16040730823)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731))) (node (node (lf 1220629) (lf 1080989262411497479) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 139651667624012) (lf 3557187619) (lf 3557187619)) (node (lf 531473140380483654) (lf 5903624713299868942348) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 958547) (lf 936852087324147744) (lf 958547) (lf 958547))) (node (node (lf 18143888236557) (lf 125351037141020) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648939) (lf 1144050659424665690) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135155916) (lf 999913475881435148) (lf 123160135155916) (lf 123160135155916)) (node (lf 16712016057) (lf 990893084902883376) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487970) (lf 139649520140332) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14564335817) (lf 124809334964250) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 7305631310497920057364) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 139650056749063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 8412724202890844700724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770662473870) (lf 16846127292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194637) (lf 990888685379911706) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429708441) (lf 86867055984668) (lf 14429708441) (lf 14429708441)) (node (lf 31339638579221) (lf 1008926169741606996) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 6789095450437302304780) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 7969930276531855818784) (lf 2056403) (lf 2056403))) (node (node (lf 10805829775) (lf 1080989262411497500) (lf 10805829775) (lf 10805829775)) (node (lf 174826577051678) (lf 1144050660901060720) (lf 174826577051678) (lf 174826577051678)) (node (lf 17114587355) (lf 6493947546356924235790) (lf 17114587355) (lf 17114587355)) (node (lf 1974497) (lf 103366441549880) (lf 1974497) (lf 1974497)))) (node (node (node (lf 204807) (lf 94560953008133) (lf 204807) (lf 204807)) (node (lf 11879653541) (lf 1144050656337657900) (lf 11879653541) (lf 11879653541)) (node (lf 1663115) (lf 124809335013408) (lf 1663115) (lf 1663115)) (node (lf 62129454227497) (lf 7231916391796985692180) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 1080976069681348684) (lf 2214731791) (lf 2214731791)) (node (lf 792729753094504590) (lf 981886979388637242) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16174948553) (lf 1044959921273897028) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 122056125956122) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 1008901980485435420) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 1117019159478976596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 7969714092754625363980) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114405) (lf 999900283352317988) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756950164750401552) (lf 8412526032412612132894) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 124809469067276) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 8560009904213916385294) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 14899707966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 86867055984647) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 1035923578652622894) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1022413883576811558) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 882786895388983316) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 1080981565829988359) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 1144037463137452090) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1044959922616074328) (lf 14698602707) (lf 14698602707)) (node (lf 508967238281003056) (lf 6789194540624220913696) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 85231410240267290920763402) (lf 981886979388424220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515701) (lf 1144039664039788630) (lf 1515701) (lf 1515701)) (node (lf 122610379350227) (lf 846777894411108364) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023639) (lf 6789194543922755797030) (lf 2023639) (lf 2023639))) (node (node (lf 1351717) (lf 139648580616222) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 138003474399246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 828740400922951694) (lf 1859683) (lf 1859683)) (node (lf 3260709) (lf 14899970110) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8486285994806401679404) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 124809469132820) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 7305604288900155785236) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217707533) (lf 139649654759470) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 963869282075836468) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730767) (lf 1022424879901212728) (lf 16040730767) (lf 16040730767)) (node (lf 1958115) (lf 7305631313796454940698) (lf 1958115) (lf 1958115))) (node (node (lf 46732801187861) (lf 139653278367751) (lf 46732801187861) (lf 46732801187861)) (node (lf 11289668610479358230546) (lf 1144034165810479180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 122610110881991) (lf 6789068428839538032652) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 1044938478381236256) (lf 679987) (lf 679987))) (node (node (lf 17594132414476) (lf 17046339612) (lf 17594132414476) (lf 17594132414476)) (node (lf 1126003273486450842) (lf 1144039664710877280) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321435) (lf 1044956069225103372) (lf 15101321435) (lf 15101321435)) (node (lf 2089211) (lf 972880885416919088) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3211609) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 1144031964639707180) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 1044959918455324698) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 999887088138846228) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 981886979388424199) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637904994319) (lf 8855464075059188760628) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395921) (lf 124807723647038) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315693613) (lf 7969822186842263846938) (lf 7315693613) (lf 7315693613))) (node (node (lf 1761439) (lf 1116979577059786780) (lf 1761439) (lf 1761439)) (node (lf 522446697188851732) (lf 1117012562409111636) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 66526963769431) (lf 7674539165976971395084) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056518695862450) (lf 999917875270189088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076303) (lf 1117019159478976540) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 1022405085738827788) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7969687072256372719630) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 122058408656952) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 102258473926661) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 7896044228741662457902) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921925) (lf 1044959918857977888) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 999895884231999508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 123154228576340) (lf 3288473613) (lf 3288473613)) (node (lf 1071953480082833550) (lf 1080966172667183162) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085556937) (lf 124809469542470) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974511) (lf 990910675612794906) (lf 1974511) (lf 1974511))) (node (node (lf 14563942553) (lf 139649654046748) (lf 14563942553) (lf 14563942553)) (node (lf 1515699) (lf 139654620708948) (lf 1515699) (lf 1515699)) (node (lf 136903762043033) (lf 846766899294666764) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 972880884611612708) (lf 2023543) (lf 2023543))) (node (node (lf 1008894837821472912) (lf 8486340030305348829214) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505150531) (lf 1022401787338113038) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179297) (lf 846767998940528654) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 122059750867024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1812045835) (lf 1080950779503951879) (lf 1812045835) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 8265105211006091182126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629957) (lf 1022435873809694758) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 1044916484390240276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 1080983766262743130) (lf 1204243) (lf 1204243)) (node (lf 11879702673) (lf 9150620990736868098106) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 138004280344680) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 7674638256163890004000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008776331) (lf 1116994970222805020) (lf 102815008776331) (lf 102815008776331)) (node (lf 2039993) (lf 1144050659156230230) (lf 2039993) (lf 2039993)) (node (lf 121510733373595) (lf 936852085981970444) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 8560081975002093977638) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29140078370853) (lf 9150548917749667250206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1022401787740766228) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 120955809021966) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 990910678431367236) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 1144013272941756460) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 1022407285701640218) (lf 7047159881) (lf 7047159881)) (node (lf 4353927054535982596134) (lf 999883789603913748) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 81000834017453136398098436) (lf 98961684070405) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 1080962874132299828) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966907023) (lf 124809335210040) (lf 14966907023) (lf 14966907023)) (node (lf 1859787) (lf 999887088541499418) (lf 1859787) (lf 1859787))) (node (node (lf 99516071190675) (lf 139653412601863) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 1144046260438564940) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 7674512144379207122956) (lf 14967038163) (lf 14967038163)) (node (lf 2007267) (lf 122056528609312) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 1117010363385823260) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 1144046261780742240) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 6124985643284297842702) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114718431) (lf 122057602351152) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 8486511174787770613804) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022418281220735008) (lf 6107521035) (lf 6107521035)) (node (lf 57731273498665) (lf 738671706910261268) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11745239183) (lf 1080966172666970119) (lf 11745239183) (lf 11745239183)) (node (lf 4058499894839557275662) (lf 9150620987438333214772) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 12396644407632368042000) (lf 16846127166) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177957) (lf 936852086921494554) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893717) (lf 1035922479140667420) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447589) (lf 1080987063388209236) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 8559982881516640485388) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131093) (lf 846768000416923684) (lf 8121131093) (lf 8121131093))) (node (node (lf 53328528793629) (lf 139654620708892) (lf 53328528793629) (lf 53328528793629)) (node (lf 1515681) (lf 1022418279878557708) (lf 1515681) (lf 1515681)) (node (lf 1843297) (lf 6125039686479826386958) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 999907981276004408) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 131948911755271) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 1144016571610906670) (lf 3154485291) (lf 3154485291)) (node (lf 360330306353922060) (lf 124807187562532) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 136904835916005) (lf 990893083023835156) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 131950321729620) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 8855401027962940342330) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 1022435876628267088) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 6125057710773940551712) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029859676187) (lf 1026919677798285340) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023591) (lf 9150566962934502342742) (lf 2023591) (lf 2023591)) (node (lf 1117012018962432152) (lf 846773496364531724) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130791) (lf 990899681167441956) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422855203) (lf 1144026466141962270) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 1022413881966198798) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 990883187016384526) (lf 15101305049) (lf 15101305049)) (node (lf 3326235) (lf 127558114312296) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9597722763) (lf 139648581017630) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 1144034163797213230) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1044959919260631078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 990906277163565076) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 139652607197191) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1144050657277182010) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 6051171644292049518604) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177937) (lf 8560081971703559094304) (lf 16175177937) (lf 16175177937))) (node (node (lf 120409073868939) (lf 1026932871938015260) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622809) (lf 1144037465284935770) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1044938477039058956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 4464643554372395663416) (lf 120957419634726) (lf 4464643554372395663416) (lf 4464643554372395663416))) (node (node (lf 88255274378863047984037892) (lf 9150566932148176764958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 1022413882368851988) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 999907978457432078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 990910678565584966) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 963864884029325356) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 138001327013914) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 774698310208405636) (lf 1008905279020367879) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 1144031965176578100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999913480043151502) (lf 124807724630084) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1663147) (lf 747682204699901978) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 139654620708869) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824099) (lf 1035945568885194836) (lf 12550824099) (lf 12550824099)) (node (lf 16577716439) (lf 8559955859918876213260) (lf 16577716439) (lf 16577716439)) (node (lf 2023651) (lf 990899680899006496) (lf 2023651) (lf 2023651))) (node (node (lf 17594266632206) (lf 139652607197212) (lf 17594266632206) (lf 17594266632206)) (node (lf 103916332548268) (lf 1144046262049177700) (lf 103916332548268) (lf 103916332548268)) (node (lf 140202833862815) (lf 990873291411587086) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089201) (lf 990910677089189936) (lf 2089201) (lf 2089201)))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 9150611975841031946284) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 1022424878290599968) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755017) (lf 999890386673778708) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745353871) (lf 139650459451399) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221927) (lf 1144050656874528820) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 1022431477776384068) (lf 15101206733) (lf 15101206733)) (node (lf 15906676909) (lf 1044938477978583066) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253525) (lf 837765192095219740) (lf 1253525) (lf 1253525)) (node (lf 103915996881045) (lf 1080989262411497556) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 846764700271378444) (lf 66526963769417) (lf 66526963769417)) (node (lf 958517) (lf 7674638258362913259556) (lf 958517) (lf 958517))) (node (node (lf 53328528777233) (lf 8043564129339985739806) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 1022431474018287628) (lf 4765294659) (lf 4765294659)) (node (lf 6510280736) (lf 7674566188674247294990) (lf 6510280736) (lf 6510280736)) (node (lf 3178765) (lf 122060556140600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384593) (lf 17045880839) (lf 1384593) (lf 1384593)) (node (lf 11611234467) (lf 963865983540953134) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1022435873675477028) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915945) (lf 972880883537870868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940559) (lf 17046339589) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 1144034164602519610) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1044959922079203408) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 990882088712699936) (lf 1974385) (lf 1974385))) (node (node (lf 50029859659795) (lf 139650056749084) (lf 50029859659795) (lf 50029859659795)) (node (lf 1405154423310975000) (lf 9150593984532266614870) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107578442) (lf 7969786150348663422988) (lf 6107578442) (lf 6107578442)) (node (lf 17114783959) (lf 990910676283883556) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476983971) (lf 1026907583170641950) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1022425976594284558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 792711603903922190) (lf 15101304993) (lf 15101304993)) (node (lf 3277089) (lf 120960238354494) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10403045515) (lf 1080958476085460997) (lf 10403045515) (lf 10403045515)) (node (lf 486413501586505740) (lf 8486529190285791756334) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 8707854109071898083468) (lf 1022424879364341808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 122060555845652) (lf 811051) (lf 811051))) (node (node (lf 1466515) (lf 139653009899527) (lf 1466515) (lf 1466515)) (node (lf 16174686353) (lf 1026932871938080844) (lf 16174686353) (lf 16174686353)) (node (lf 522464291522641940) (lf 639588117061419020) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 132506789224625) (lf 990893083829141536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983952621706) (lf 139651667558428) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34088820293658) (lf 1144039664308224090) (lf 34088820293658) (lf 34088820293658)) (node (lf 123709890977997) (lf 1044912086343729164) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712130777) (lf 999917875672842278) (lf 16712130777) (lf 16712130777))) (node (node (lf 125905692598437) (lf 8486529181489698734110) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 1022424877485293588) (lf 15503909063) (lf 15503909063)) (node (lf 130307766132901) (lf 999917874062229518) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309875) (lf 8560262142076933308496) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155655) (lf 3326265) (lf 1044957173837004888) (lf 155655)) (node (lf 8412526037914533249156) (lf 9150666011339979096094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 120956211978260) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 6789095454835348815892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7453250302387237781643) (lf 837765192095219719) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 8264979113515059462196) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027382927) (lf 1044959919931719728) (lf 14027382927) (lf 14027382927)) (node (lf 2056429) (lf 6789122479731647971354) (lf 2056429) (lf 2056429))) (node (node (lf 29139004497941) (lf 1117018059967332359) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 8265105227498765598796) (lf 3557187603) (lf 3557187603)) (node (lf 64877092331602) (lf 6051198665889813790732) (lf 64877092331602) (lf 64877092331602)) (node (lf 974931) (lf 972880884343177248) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 126450682986524) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 8486529217773582450784) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832845004) (lf 990910674673270796) (lf 14832845004) (lf 14832845004)) (node (lf 16711884985) (lf 8560118009296671146032) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8265105209906579554348) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 138003474497562) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 7674566191972782178324) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 918836583665713157) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 8486511179185817124916) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 15235530940) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 999895884634652698) (lf 7584194605) (lf 7584194605))) (node (node (lf 1761433) (lf 963857187447488540) (lf 1761433) (lf 1761433)) (node (lf 31339638464533) (lf 1026940568519524436) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 846761401736445964) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 990906277968871456) (lf 1859795) (lf 1859795))) (node (node (lf 14966595743) (lf 1117018059967332380) (lf 14966595743) (lf 14966595743)) (node (lf 12685090993) (lf 1022395190134030348) (lf 12685090993) (lf 12685090993)) (node (lf 14967070879) (lf 6789095451536813932558) (lf 14967070879) (lf 14967070879)) (node (lf 139654621692128) (lf 936852088934760504) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 335879) (lf 94560953008135) (lf 335879) (lf 335879)) (node (lf 12416524453) (lf 8264952088618760306734) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 138003474546720) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 7674638249566820237332) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 139651668025420) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866342) (lf 1008908577555513402) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16175079633) (lf 1022431477910601798) (lf 16175079633) (lf 16175079633)) (node (lf 7449927727) (lf 999907979262738458) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 1035923578652311580) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 139653412601940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 990879888347234316) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114357) (lf 8560118002699601379364) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805829785) (lf 8486313008707584557086) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 138003608600588) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 6493992582353198022670) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 972885284268736580) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900812294652559492) (lf 963857187447488519) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 11745452171) (lf 1080959575597416494) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 1022424878693253158) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 936830091722735636) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027071633) (lf 139652338728965) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 15235530972) (lf 14430134467) (lf 14430134467)) (node (lf 508967238280806448) (lf 846773497706709024) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 85232590831888008332066826) (lf 1008908577555300380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1144040763551432790) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 990893082486964236) (lf 122610379350219) (lf 122610379350219)) (node (lf 2039929) (lf 846773498109362214) (lf 2039929) (lf 2039929))) (node (node (lf 29140078338083) (lf 8043744273325080887326) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 124809469083662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 103363622977550) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 127558247841854) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 1144009974406823980) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 1044959918052671508) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 139649654046727) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 981883680853753908) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966939847) (lf 1022425979412856888) (lf 14966939847) (lf 14966939847)) (node (lf 2056431) (lf 7674566195271317061658) (lf 2056431) (lf 2056431))) (node (node (lf 83417800140907063963435012) (lf 1080990363332509798) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1144037464345411660) (lf 1482931) (lf 1482931)) (node (lf 14967054551) (lf 846758103201513484) (lf 14967054551) (lf 14967054551)) (node (lf 531488534281470002) (lf 936836688792502304) (lf 531488534281470002) (lf 531488534281470002))) (node (node (lf 15944663597068) (lf 981902372551442460) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126003273486385306) (lf 8855473106447699329120) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202833862875) (lf 1044957168736731148) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056411) (lf 120958896963632) (lf 2056411) (lf 2056411)))) (node (node (node (lf 172037) (lf 3227993) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 8412697176895033917484) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022407286104293408) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 8560009907512451268628) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961448981879765196806) (lf 1008908577555300357) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 34637770711055) (lf 9150611980239078457396) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 124808529051710) (lf 62127843418129) (lf 62127843418129)) (node (lf 893005) (lf 990893083426488346) (lf 893005) (lf 893005))) (node (node (lf 117658348617874) (lf 139648580173852) (lf 117658348617874) (lf 117658348617874)) (node (lf 522448346657619988) (lf 139652607197268) (lf 522448346657619988) (lf 522448346657619988)) (node (lf 53332287348761) (lf 7969687071156861091852) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 122060555943968) (lf 2007157) (lf 2007157))) (node (node (lf 14966579343) (lf 139653412601884) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 1022407284762116108) (lf 1548449) (lf 1548449)) (node (lf 140202699579551) (lf 990876589946519566) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293443) (lf 972878680487870520) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 112155286536199) (lf 335897) (lf 335897)) (node (lf 15637881001) (lf 8264979110216524578862) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 1022408385884373028) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 8560081965106489327636) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 123151745449991) (lf 5435957261) (lf 5435957261)) (node (lf 1071952929991475342) (lf 1116994970223018042) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 138003609075782) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 122060555894810) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139161) (lf 98961684070428) (lf 14564139161) (lf 14564139161)) (node (lf 1515687) (lf 8265123247394833252438) (lf 1515687) (lf 1515687)) (node (lf 1117015867454570696) (lf 999889286625263628) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147495) (lf 120958896865316) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 1144016570537164830) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1022405085873045518) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 7305658328797149446158) (lf 15101321425) (lf 15101321425)) (node (lf 3293461) (lf 120960776110168) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 1116979577932939294) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 8855401021365870575662) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 124809335062566) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 7674728321559367811092) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812111379) (lf 1117012563281772634) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 1144040761672384570) (lf 16174686383) (lf 16174686383)) (node (lf 981902380672499858) (lf 127558584352872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194321) (lf 7969786161343779700768) (lf 16175194321) (lf 16175194321))) (node (node (lf 120407194820747) (lf 139650459451420) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622825) (lf 8486511200076538052698) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 972880883000999948) (lf 122610245066907) (lf 122610245066907)) (node (lf 545000433883349080) (lf 8560118003799113007142) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 55528894308389) (lf 1144031963700183070) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664485213765386246) (lf 1022405086275698708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 122055320649742) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 999917877686108228) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 1144016571476688940) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 1022413882771505178) (lf 13490512069) (lf 13490512069)) (node (lf 4058752127208773959718) (lf 8559982885914686996500) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 112709673787531) (lf 963869282075574277) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 1116991671688134708) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 138003474743352) (lf 16040648847) (lf 16040648847)) (node (lf 1859755) (lf 8560009910810986151962) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 139654083772421) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 1144050658485141580) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 7969660049559096819724) (lf 14430134471) (lf 14430134471)) (node (lf 2007251) (lf 1044923081460006944) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121435) (lf 139652338728988) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107373) (lf 1144050659827318880) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162911) (lf 6493920524759159963662) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678942) (lf 999907980739133488) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1220741) (lf 3211625) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 1144037462197927980) (lf 3825606697) (lf 3825606697)) (node (lf 12175256454401242972170) (lf 124807187529760) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642343) (lf 7231862348601457147924) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938911371) (lf 1116994971095728186) (lf 96217938911371) (lf 96217938911371)) (node (lf 4058562945784431820814) (lf 1144040761269731380) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 12396716465226405969936) (lf 16846143550) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 972880883940524058) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825475609) (lf 1080958476085461020) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 1117015860944044116) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 6125039685380314759180) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131061) (lf 6789194542823244169252) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793625) (lf 1144008873955655710) (lf 53328528793625) (lf 53328528793625)) (node (lf 1450145) (lf 124807187365900) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 6493974567954688507918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 999913478834225208) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 136347495137287) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 918829987132964910) (lf 3959791659) (lf 3959791659)) (node (lf 486432745389113356) (lf 124805576114212) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 132506789404873) (lf 999900282278576148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 131948912214023) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 9150548933142830039098) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609772716176) (lf 124809335406672) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2089199) (lf 6493992592248802672672) (lf 2089199) (lf 2089199))) (node (node (lf 32437539397651) (lf 1035926877187244060) (lf 32437539397651) (lf 32437539397651)) (node (lf 135252279705766) (lf 1144034166481567830) (lf 135252279705766) (lf 135252279705766)) (node (lf 9150593986187843141784) (lf 792710504392294412) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130775) (lf 999906880422182948) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 963857187447930910) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1022418280012775438) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 999890386271125518) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 127558248530024) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10403029131) (lf 139648580173831) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 8412724199592309817390) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022418282294476848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 999913476418306068) (lf 909387) (lf 909387))) (node (node (lf 12013707411) (lf 1080987063388209159) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 963882476215369804) (lf 16174686381) (lf 16174686381)) (node (lf 522465940991524932) (lf 6124958620587021942796) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 16175177905) (lf 846777895753285664) (lf 16175177905) (lf 16175177905))) (node (node (lf 837756402512576650) (lf 1035940071326973980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 936825693676224524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 545000433077911608) (lf 122056931262502) (lf 545000433077911608) (lf 545000433077911608))) (node (node (lf 88255274414891845003001860) (lf 1144034162723471390) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036163) (lf 1022418280415428628) (lf 14430036163) (lf 14430036163)) (node (lf 4280131071041755430980) (lf 990906276760911886) (lf 4280131071041755430980) (lf 4280131071041755430980)) (node (lf 3309873) (lf 999917877820325958) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 981879282807242796) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1022424877887946778) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288199) (lf 6789122476433113088020) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918813498284261508) (lf 1080962874132037637) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 8265123228703135580212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074081079438) (lf 124808529936464) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9224444023323630321834) (lf 999890387076431898) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 98966248267908) (lf 139654620815480) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824083) (lf 1080981565829988436) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 5903651734897633214476) (lf 16577650887) (lf 16577650887)) (node (lf 2023635) (lf 999906880153747488) (lf 2023635) (lf 2023635))) (node (node (lf 10805829787) (lf 1117015860944044060) (lf 10805829787) (lf 10805829787)) (node (lf 34638576082975) (lf 1144050660095754340) (lf 34638576082975) (lf 34638576082975)) (node (lf 14967070935) (lf 999880490666328078) (lf 14967070935) (lf 14967070935)) (node (lf 2089185) (lf 999917876343930928) (lf 2089185) (lf 2089185)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 1144039661221216300) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022431475360464928) (lf 13758980235) (lf 13758980235)) (node (lf 66527500754985) (lf 6789194534027151147028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 783713206245908618) (lf 963882479369502796) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403519221903) (lf 918836584202731578) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 1022435875822960708) (lf 16174948557) (lf 16174948557)) (node (lf 15906480301) (lf 936833390257618970) (lf 15906480301) (lf 15906480301))) (node (node (lf 1319065) (lf 95663149137948) (lf 1319065) (lf 1319065)) (node (lf 134702859460773) (lf 1117018059967332436) (lf 134702859460773) (lf 134702859460773)) (node (lf 103971162662587912732344344) (lf 720652910354235404) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 990888686051000356) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625473221738958618640) (lf 8264925058224903012382) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033730115) (lf 1022435872064864268) (lf 5033730115) (lf 5033730115)) (node (lf 6510215200) (lf 7969714093854136991758) (lf 6510215200) (lf 6510215200)) (node (lf 3195149) (lf 1044956072177893432) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 774706000279355399) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 981880382318870574) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 124809335046180) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 120958896734228) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715085) (lf 17046741076) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 8412724206189379584058) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5704933443) (lf 120960775381080) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913457) (lf 999889287967440928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029859659787) (lf 918836583665713180) (lf 50029859659787) (lf 50029859659787)) (node (lf 11511308765289616048152) (lf 1144037465016500310) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107578394) (lf 990888684440387596) (lf 6107578394) (lf 6107578394)) (node (lf 2089207) (lf 999917875538624548) (lf 2089207) (lf 2089207))) (node (node (lf 12013854883) (lf 1035914782559600670) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1022431474152505358) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272225) (lf 7674638246268285353998) (lf 15101272225) (lf 15101272225)) (node (lf 3178789) (lf 122059749982270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476787339) (lf 139649519812613) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 1144039661355434030) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989003) (lf 1022431476434206768) (lf 14966989003) (lf 14966989003)) (node (lf 614443) (lf 1044956069761974292) (lf 614443) (lf 614443))) (node (node (lf 1728659) (lf 1035953267547095140) (lf 1728659) (lf 1728659)) (node (lf 8855234388183685070992) (lf 1035940071327039564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 522465940991410196) (lf 7674485122781442850828) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 16174948529) (lf 999900283083882528) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 117653516222492) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34088820228122) (lf 1144040763819868250) (lf 34088820228122) (lf 34088820228122)) (node (lf 123160135155916) (lf 990900779068473356) (lf 123160135155916) (lf 123160135155916)) (node (lf 16712114409) (lf 846777896827027504) (lf 16712114409) (lf 16712114409))) (node (node (lf 125906229469349) (lf 8855464062964560855070) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789314) (lf 1022425976996937748) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134705812644037) (lf 122060555796494) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178809) (lf 122060556337232) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286727) (lf 3162431) (lf 127558248792168) (lf 286727)) (node (lf 8412526040113556504708) (lf 1144046257351557150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 124809334915092) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 846761402273316884) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 981880382318559239) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1144016572013559860) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845521) (lf 124807187726392) (lf 16040845521) (lf 16040845521)) (node (lf 1941707) (lf 846764701210902554) (lf 1941707) (lf 1941707))) (node (node (lf 46731190542357) (lf 139653278367749) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 9150548943038434689100) (lf 3959840803) (lf 3959840803)) (node (lf 64877025181766) (lf 6124985642184786214924) (lf 64877025181766) (lf 64877025181766)) (node (lf 974899) (lf 120958896832544) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 131948912214044) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 8855464099248444571744) (lf 103916399583387) (lf 103916399583387)) (node (lf 15034196172) (lf 999917873928011788) (lf 15034196172) (lf 15034196172)) (node (lf 136904835801273) (lf 103365904678960) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 873787397950750852) (lf 3342673) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2751782949) (lf 8412679162496524402732) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 124809469181978) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 7969714097152671875092) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81604190059559036492267526) (lf 918836583665713159) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 1144037462734798900) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418185) (lf 16846143676) (lf 62127843418185) (lf 62127843418185)) (node (lf 893029) (lf 846777895350632474) (lf 893029) (lf 893029))) (node (node (lf 1302675) (lf 981871586225405980) (lf 1302675) (lf 1302675)) (node (lf 522448346657734692) (lf 1035947767908483156) (lf 522448346657734692) (lf 522448346657734692)) (node (lf 48934106603545) (lf 693631312589963276) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859763) (lf 999913477223612448) (lf 1859763) (lf 1859763))) (node (node (lf 10671579279) (lf 139653278367772) (lf 10671579279) (lf 10671579279)) (node (lf 12685090977) (lf 1022398488668962828) (lf 12685090977) (lf 12685090977)) (node (lf 140202699612319) (lf 846761401870663694) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162371) (lf 972880885953790008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 98959536390149) (lf 598023) (lf 598023)) (node (lf 15637749925) (lf 1144013273075974190) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 124809469231136) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 7969786154746709934100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 117656670355540) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1026922976333430842) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 1022435875957178438) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 990906277566218266) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877013) (lf 1080959575597105180) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 1117024657037197396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 999887087601975308) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443547829) (lf 103365099372580) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805829777) (lf 9150395795362336374814) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 1044959917515800588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 846766899428884494) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 120959433932868) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 981871586225405959) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 1116988373153251374) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1022425978204897318) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063144) (lf 120956211675156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14027202705) (lf 139652339114070) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 8855464078357723643962) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 16846143708) (lf 14430134419) (lf 14430134419)) (node (lf 508966138500743216) (lf 792721499508572192) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 102815008776339) (lf 1035930175722176540) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515689) (lf 9150666042126304673878) (lf 1515689) (lf 1515689)) (node (lf 122610379350171) (lf 999900281741705228) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528440295513) (lf 990888686185218086) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 55528357404707) (lf 8265105202209998159902) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026932878448541828) (lf 138003608616974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 122058408312846) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 548875) (lf 548875)) (node (lf 10846892702916925472774) (lf 7527082324569524437036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 1022405086678351898) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 7969687075554907602964) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 837768490630152197) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1008905279020630068) (lf 130304007577741) (lf 130304007577741)) (node (lf 13624729743) (lf 1022431476971077688) (lf 13624729743) (lf 13624729743)) (node (lf 1958091) (lf 7969714100451206758426) (lf 1958091) (lf 1958091))) (node (node (lf 83418980732527781374738436) (lf 139653412601861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 1144039663368699980) (lf 12550840499) (lf 12550840499)) (node (lf 14564384967) (lf 666609714825691148) (lf 14564384967) (lf 14564384967)) (node (lf 2023669) (lf 972865486348337184) (lf 2023669) (lf 2023669))) (node (node (lf 17594132365324) (lf 1008923970718318620) (lf 17594132365324) (lf 17594132365324)) (node (lf 9224218816401005428890) (lf 1144040764222521440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195679) (lf 5903624714399380570126) (lf 123710025195679) (lf 123710025195679)) (node (lf 2056379) (lf 122058408591408) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3277145) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 1144034163662995500) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 1022408385615937568) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 6789140490831622602772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938927759) (lf 1008908577555300359) (lf 96217938927759) (lf 96217938927759)) (node (lf 2287612463763440320526) (lf 1144039661758087220) (lf 2287612463763440320526) (lf 2287612463763440320526)) (node (lf 62128917192777) (lf 124809065988158) (lf 62128917192777) (lf 62128917192777)) (node (lf 892973) (lf 999900282681229338) (lf 892973) (lf 892973))) (node (node (lf 2214797333) (lf 963864884028997660) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995749) (lf 1026943867054456916) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 990876589812301836) (lf 66526426882121) (lf 66526426882121)) (node (lf 991349) (lf 1044956070567280672) (lf 991349) (lf 991349))) (node (node (lf 999887088878043278) (lf 1117024657037197340) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12416589985) (lf 1022408384273760268) (lf 12416589985) (lf 12416589985)) (node (lf 17114587295) (lf 999883789201260558) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 120958627594296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 119852807454727) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 8855274920576303972398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 846777894947979284) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288604689) (lf 126452763508820) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 139650459664442) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1044959921408114758) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1044956070164627482) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 963869282075574300) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8412697199984778100822) (lf 2023609) (lf 2023609)) (node (lf 1008925627905540248) (lf 747674508118507532) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 122058408493092) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 918821191039942686) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1022407284896333838) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321377) (lf 7674593210272011567118) (lf 15101321377) (lf 15101321377)) (node (lf 3326229) (lf 122060287737944) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1812062219) (lf 1116979577059786759) (lf 1812062219) (lf 1812062219)) (node (lf 26941055131685) (lf 9150548926545760272430) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 124809469280294) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052578913616040) (lf 990900779605344276) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3422773267) (lf 139652607197189) (lf 3422773267) (lf 3422773267)) (node (lf 11879686313) (lf 9150666026733141884986) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 5460875833932270125068) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194289) (lf 990888685782564896) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073901723) (lf 112155823800348) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 8855446081551400173658) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 120958896668684) (lf 122610245001371) (lf 122610245001371)) (node (lf 545000433883349048) (lf 103365233590310) (lf 545000433883349048) (lf 545000433883349048))) (node (node (lf 55528894341157) (lf 8265123216608507674654) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 1022407285298987028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 1044913185855356942) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 8560262135479863541828) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 8855355984270085161004) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 1022418280818081818) (lf 14027399367) (lf 14027399367)) (node (lf 4353900032388126785574) (lf 6051252713483388846100) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 112711552835723) (lf 981883680853491717) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 139650057011252) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845455) (lf 124809469427768) (lf 16040845455) (lf 16040845455)) (node (lf 2056395) (lf 6789140494130157486106) (lf 2056395) (lf 2056395))) (node (node (lf 83572884127876) (lf 139654083944560) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 981902372551442516) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 990873291277369356) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007219) (lf 7674728328156437577760) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 1080983764853276700) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 8855473108646722584676) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603743) (lf 846758103335731214) (lf 17114603743) (lf 17114603743)) (node (lf 17114800369) (lf 990906279042613296) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 8486529189186280128556) (lf 7046832169) (lf 7046832169)) (node (lf 1679563) (lf 138001327063072) (lf 1679563) (lf 1679563)) (node (lf 62129454243913) (lf 990882087907393556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671480971) (lf 139650459451397) (lf 10671480971) (lf 10671480971)) (node (lf 97318524510351) (lf 9150666023434607001652) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078722576) (lf 127558583386174) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177901) (lf 120958896783386) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972959257) (lf 1116987273641295900) (lf 5972959257) (lf 5972959257)) (node (lf 134702859493557) (lf 139653009899604) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865737) (lf 6493974566855176880140) (lf 66526426865737) (lf 66526426865737)) (node (lf 958565) (lf 846773497975144484) (lf 958565) (lf 958565))) (node (node (lf 53328528793617) (lf 6862972508620426952734) (lf 53328528793617) (lf 53328528793617)) (node (lf 103366442483872) (lf 1022424876948422668) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510280784) (lf 6789122473134578204686) (lf 6510280784) (lf 6510280784)) (node (lf 3293449) (lf 990910677626060856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 17045880837) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 8265060175009817395246) (lf 3959808043) (lf 3959808043)) (node (lf 486431095920295948) (lf 1022424878559035428) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 132506789404841) (lf 103364025630740) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 136348368306260) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 1144031965579231290) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 138003474939984) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 6789140497428692369440) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437539397643) (lf 1080962874132037660) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515577) (lf 8486511197877514797142) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 7231916387398939181068) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2040055) (lf 999907979933827108) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 981871586225848350) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 124807187382286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 6789194530728616263694) (lf 15101305041) (lf 15101305041)) (node (lf 3211553) (lf 122058944577598) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11476770955) (lf 918828887084204037) (lf 11476770955) (lf 11476770955)) (node (lf 486415151055323172) (lf 8486511175887282241582) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 8707854109071898132620) (lf 103365904982064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 990910675210141716) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 139653009899525) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 981896874993287244) (lf 132503030833297) (lf 132503030833297)) (node (lf 396363501956268052) (lf 6493893502061884063756) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 16175145169) (lf 828750296527601696) (lf 16175145169) (lf 16175145169))) (node (node (lf 981871590588432522) (lf 1080976068271767580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115739) (lf 8855464095949909688410) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224362949183415074970) (lf 120955674804236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 544999333566283832) (lf 999907980068044838) (lf 544999333566283832) (lf 544999333566283832))) (node (node (lf 125905692565667) (lf 9150593953745941037086) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 124807187431444) (lf 15503777987) (lf 15503777987)) (node (lf 4280131071041755430948) (lf 999913476015652878) (lf 4280131071041755430948) (lf 4280131071041755430948)) (node (lf 3326257) (lf 122060556255302) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1008900880974118956) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 1022431474957811738) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 846764700808249364) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 139650056749061) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 9150566944242804670516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065159822) (lf 124809066807384) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194661) (lf 846773497304055834) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429659283) (lf 139654620708871) (lf 14429659283) (lf 14429659283)) (node (lf 1482805) (lf 1117010363385823316) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 6125012663782550487052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 990900780410650656) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615247) (lf 139653009899548) (lf 88521357615247) (lf 88521357615247)) (node (lf 174826577149998) (lf 1144046262183395430) (lf 174826577149998) (lf 174826577149998)) (node (lf 140202699612375) (lf 5903651735997144842254) (lf 140202699612375) (lf 140202699612375)) (node (lf 2040049) (lf 122060556075056) (lf 2040049) (lf 2040049)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 1144040760732860460) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 972865487086747680) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 846773496901402644) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 981896874993221639) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 1144026468021010490) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 124809335308356) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 972862187813453850) (lf 1957999) (lf 1957999))) (node (node (lf 1515673) (lf 963865983540641820) (lf 1515673) (lf 1515673)) (node (lf 6936804533563976614036) (lf 139653278367828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 7305631306099873546252) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 8560081973902582349860) (lf 7852564533) (lf 7852564533))) (node (node (lf 87046200935750735069642768) (lf 8855220868584682405918) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 124809334849548) (lf 13356277955) (lf 13356277955)) (node (lf 53332220182560) (lf 990879888481452046) (lf 53332220182560) (lf 53332220182560)) (node (lf 3244301) (lf 1044957171689521208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384601) (lf 810734797835190277) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 1008901980485746734) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 124809469263908) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388457) (lf 122058408362004) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 17046339591) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 8486511182484352008250) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933395) (lf 124809335472216) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 6494001599448057430048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 102260219002908) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405189058262794264) (lf 8486529212276024311894) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107512858) (lf 999895883695128588) (lf 6107512858) (lf 6107512858)) (node (lf 16577781975) (lf 1044956070835716132) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 1080950779504394270) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1022435872199081998) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 990888684574605326) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 120960775290942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624270987) (lf 139649520541740) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 1144040760867078190) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415695) (lf 1022435874480783408) (lf 14027415695) (lf 14027415695)) (node (lf 495455339215929386) (lf 1044957169273602068) (lf 495455339215929386) (lf 495455339215929386))) (node (node (lf 12013756563) (lf 1080989262411497477) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1080976068271833164) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 990869992742436876) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 8560118000500578123808) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8043618172539877081226) (lf 119852807913500) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32438948806682) (lf 9150666044325327929434) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160135155916) (lf 999907978323214348) (lf 123160135155916) (lf 123160135155916)) (node (lf 16712114393) (lf 828759092620623920) (lf 16712114393) (lf 16712114393))) (node (node (lf 125906229502117) (lf 9150611968144450551838) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 5903651739295679725588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227961) (lf 1044956073788506192) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p31234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a89ac3d50d521cf422b80870542078c2fc50958d82179c84a45f78bca17da2fcc5e50bf144a62f69128a22b17ac88a5127897a449a879c25921e5026e06f809aa14317a4850508b8db2422a2d0c78d0b4103de3c680f6a0ef1e3c83b506f847641ba08ac0350229415612690548f2b1e2c3ca46678f16199a101c037040515d63c685748ae71e342b945798f1a15e22b8c78d0ae115de3c68576814300cc050409d806602720f0c5ef03c10f1e2f683c6823700d408d4117806a045a314c5eb0c51413601a904c813f00cc04f40a38066028a08cc0350231047601a811c8c0b17a430246098bd21822313c5eb0c4d18962f586248c4717ac3114201806e0802104c0370411081601b8204840f00dc10343e380720f8a1f0c03907c10f9e01c83e687cb00e41f243e980720fa21c4c78f07110e2e3c7838a871b1e3c1c6438f8f1e0e3a303c5e90c0d182e2f4860aa23b1adc88e50d78f1a435a807c039201d1e9e3d38012a267034c83e407f817a01f403f869ca263013c08687c90f6144be2b38178878b0ff42f683c50e5544b634a826904ce1cac273c4e509ce009a415c133006220aa895c6ab03de09da6bbcd771cce061c78851298832107c1e34d2f8302061c69751278d9610dc24f51259cf6061c6c451239dba38ac1928efc9b3f367c67881851b1d44863ab91169e2b0bd41514e81826241f2735c185181d38667418e1b030a34da6bdc257203534d67408d35030a386213ec27d0d3934ee7358d7b030e3c52692cd251a7606147434d258302061c692482b89e620aa88fc20b05894476019803705ce096414e51118e8a00d401b830d2221446e0f78c52a217089c6394093809e442c049511984c60b3288bc36b06a944563638624a2270c541aa511186d60d123d9c83b0f66013a887c4b721ef43dc027510d8e6e1a9c2f2834503c617da415d10d021e20ac3e4c83f0f9144362058542a2171ef43d851098fb2070a883c13520f944163fa88330f8d440e3ff87f0a203100483e50ff8e7e1c3287ec7d50f8320f43e047bd907e1ef287dc0e500c943e63c685808f6b013c3da882ea1ef43dc3d9482d905a43de41d882085ef0bdc03247e190761f8287ac90900c905ee06d8064829b0534032417982f6006c0bc50f385ce43c636682c8a1df0d54876c0f921d704fc09650e9a1ae15dc34e84eb09d2097c12d8026a1cf06cc2de50e5863a0c6c21c437382b20dca871c2e50589438617282c8a1bf1b8c16782c4a1bb13842ae50db89c2156a86cc15f0abd435e34987250aed43561319090a1070c5484150d3886e11c23e8c7d5107a1f42868c7db219f1ed4027500d8f1e1a6c1338269201943363ec87ff90761ffa401c8331005432e2708504a193187c33550c782420192862c6b721871104853509b8f1e1ca418d831d213615e2860c40f20f942fe3c78263071942f6131869ca1771e7455d50b98176127a81ec78f02e6111c81e878f04d205cc1c750b780ba01840e550b587f6402280cc78f203141ee027907b06c142ce07c8176a16309a40b59090a15f1adc3d250138e0a15722a8c78f202515362a680610aa10e463c78390a15b1e3c33350ab8f1e1e52854c78f02de1682853c6cb0d394296221843f004d18662f38618a14717ac36883fb0ebe18a2832c43720c94286120823b0c09427e2f585ef04454276041817121371114013509984ba407a21cc43d0872009a84bc395203d42563168612a12717b42f78026a1231e3c18a83908b43138c2d08578a0cb1af4832508f82a62562846c6b90d39422e05d908984c60b22843c5e90d764192842c25305a20ac2841c6910d1a0e22840c2f5053541fe3ab836b0f1141f61af804f20f720043dac8390f6941e618c80fd0e550d2601b823b03aa081219fc33f0e2e0d2204dc0330516026a0b1c7c9107e1f5a07bc4e30ae503d607b80f50e55000e001800502c541de1878388a0eb1d8c09650098ec24022839c71f0e52147a77fceff1dc608e47794eff846a08dc77f46218bd6188434e507183aa080c1008747068541be0ea8202a0db096412d8222a0d708f411d829aa0d31ae435a8668a0cf076c13550658f1e097434e50638da210dc34e4ed3845208bc769411581e60452830c23506b5417e12c86bd20bb10ec34e45118a2e1444395505b8836019282cc29120a5415e829809d0d7a0a6a82ac4250f061bdc33650538066026a3efc83f0fbd205e41e88168997132c032437386fe1c2c2b0437186e20dcc0325051884a0192827c16f20754136078811aa0471e342c59022a097407433e8456a09301642a750478db2128a822c16902da009a821c31706ce085610a8354a08316cc2c3503f8a46141281ec7290af1402e8058578a0771e3c12e839507194076358901ca0730e641db50178bca1cfc3559016a06f136c08584f8a06b0c3c1a350338a4616da301c5e90c0540c63b1872aa05f1e3421d8576a05b09541be502b83de042c718502986de0d0a813c3150e5540963c684e30b3a408e2208570a0431e34271859d088215e280fc78f062a0e2280ec08d04f5406e1808378a0330c541318388a02f07bc2fc438182be095c2ae870b070140560d985baa0270c541c5501189b6156a807c3bf082a1d0c1f2500d8aee402e27484eb004d40262f586d3044218a2333c75d0f29199633280630ccd) (ReplayFast.packedGroup 6 0x2f494bc4370db247aa94ac6d305894a4e00e80d70346086c05e51c78d021a3c23a447b8cd2471c337447388f61a1c239529188de117c34e47cd821a0d6c40187cca51f050c08b528d81a24a2e41084b2a5130a9405e52878d121a6c23b5285830e043a941c0ed0302043a940c7470c151286081832509e60d14548449b8936128293fc6cf0f290b7e3d887f505bd49f607384d4a4f701642aa527988ce135293bc6810d1e11da93ad2750a6614ac50d52759442148c51451eb8d7a47aa939c14b0aa949c691581170aae1d1407a526f8d421b8a936c4070f6549ae186924aa4d31d8436982210c49117622e84690d39499e07f872aa4cb0c34395526383b20812930c10d0016023a92fc4ff0a9d0d3e079811686970d3c1a5872aa4bb0d44395525b8bfe0f9292cc0750139495e04081768fcb1f943e65255877e20fc32983e486330c64013525380d202aa928c4410b4a15e2927c243040949361228202a4971d5c1aa52499712148c59e52478e9e14ac28152458a463f3a921c0c501863baa920c06f015148fe06880c71b6948f60168031005e38d2314c7610c5148ee2078cdaa363102c209840f1fd1201e8d880ac8c9f1ec4403864ea4732e543178b8aa46f138426c8b2ca46b3bbc7cd85b51f2d48ce55d8741169548c63998735152d45ce39d9172907f105441f522f8512080a5c8cb910b8648bc5c989b103662d248ad8b68a45f16748f9522d84ea386a818c78f062a40c2915c147023948a60a5854f00ba072a913c1950319079618181e506554896291810b2447136427c522181ba028a90fc6d1043e18a290ec6d10d39486e03a8176a43301ec0bb521781aa028a907c10b06512e462e185810b3e483c5c881b313221e644d791c5130d483e9078b9196b21e645c88b33238b1d3c26c91c4a41f485c3cc920f0b75485e58e879916ce485629985baa3c31aa48f0521384c60e42908c42d08ad14fe867853e905f0404276801f02ed14fe417853ea41f14ac2918b46a41b44b41c4520b81f204b2904c0f9044600740bb52078cea156a8a7c365229d4816046818ca407042c0c652018da21d7c1fd8622a3ff042c4d851fd83de1cfc2fb51fb82be478a8a7c30d229d47e63be8622a31f0e548c751f78e9a1c328fac30d06ca0d028f9c5c30b0147c612c829ea3df096416451ed8e8e1caa8f5c2590d3947a60af837ea3cf07bc1934a178d5a285a8f2c15323c7136c2ae51e187aa17e28efc511093947761c2872aa3b7429434e51518e8e45428ecc2a108da182a412c7f51049475e896838ea3ab1d7c39551d38976474621b91838da2460a8e7c6b9239b1d1c30151cb8cf2156a8e4c6d70f29471e3a98628a38b149428251c38a4a13d28e0c525219546fe0ff8604942f1abc50b51bd861e0e2a8ddc3ab059146e6134838ca36f18ac31251b584c646028d9c0d121a343440de51b18f661f0a8d7c06300be155a81fc4d9207d40a63a29028a35b1a6c14f51ab81ba11d28d4c05b00be072a8d3d10305c546961fb8026a347016426a51a182a20dea8cfc30f0685467625285bc85270a4c34e516b89b245aa8cdc1ff23331aec305519784aa4656180837ea3271b6434e519189b213d28c7c25d07114636187872aa31709541bf43238e1a13e41918770a313104411c90f7a1ee12d28c3c25d2301461603b9052a27710ec89d518387f612628c0c39320ed45fe1e183e0a2fb1d04386517b87d6140a8bcc62b07d6188a8bbc62b0a421db28bac1d9040145ce08584faa29305448a451718d9e1d648b7c6290c460904337516d81f241d28b5c5250a0545a603f849ca2cf053c1c551658d720f7c301516380f602f28b0c24d0cd1457e398862f0edd4576126866ca2b7148c2dd51598fea1ec28abc263071145563d891538fea0b8282bc6a920ad45460ff8340a29f1d141a1514d81f205d28a5c4bb086e1262175c2eb05d201928a4c25706f9451e29985b6a28b03940e551438a1615528a0c4e1227f10b42ad513d8c560fac308513b8af615c289cc23520f944de1258668a22f0bcc1778064a1d31ccc299876ca10b1ec43fa82e2a0e3138c2b8505787aa17d2805c52b0ed93c56125866c89371a3c24d483f877e0ff241ec5250ed920ee2169010812700ac04948398f1a43a21c0c39d07010dce2168372906f1e348054833806e41c2418c03320ad209e35b8f1490470c5488b481f8d86421230bc5e70c2d18562f386148beb17942fa410d805a0432308c5e70c2107ce01781f283eb00bc0fa41f1805e07c21ecc03107b10f5e01883d687b700c41ed408f8056023a048c02b0121029e01d80a6815700ec05540a9807602a2056c03b0159084601e8210841f00f41074111805a0442109c03d0425043e016810e87df00fc1f743f1807e0fc21f6c03f07d9184e2f38612902720e440947e390721f8a3f9c8390fe51f1641c87c4902320e441147ab90761eaa406c83b10211fae41d87ea886b203421a4815901a205240ec80d1061206e4068826901f203440d430b90660c2a403c833106d1fd641987f48fcb20cc3f247b7907e1eda3d4c83f0f511fee41f880e8f4f20f43d347f9907a201a3f3c83d0fcd10d640f84348f73207421a430b8ff60c2a3dbc7f90615013e3dc804e8f631edc02747af8f62013a3d6c7af009d004e3d680128f571eac00947a98f52)) (q (ReplayFast.packedGroup 6 0x30405453e1a0f204b2866c1bd219a0d7a3ebc7d703854f7e03980d501394f760d393bea7b7091c82d53d990e60192418c07510614e76079939ca4db00fc93653d7802e01929eac01500c94f4e07a8116a78b06a49e249758f7a25d29e8c05900ba155a9e7d079274d0f061e083e2a79b093433553cb8da218929e4c03f006210048845283825e4a0a9e3c07700f21a729e2c50d277d4f0e21181410a1a153a92dc42124b54c0e11d9302a71700b49c553c18776183c1f753bf8282482a9dec0d520a54eee01980dd00c94ee623f848b0d394ede20083bb07da0f5c3fd8818a76b16942b853b3891e125434e53b18352482a9d7c0ed064a04329d6c02507ee088a9d5c05f00c2187c33653a984560d6a9d3c1410a1a04b29d2c03d27471ec4401835aa743144c07e812ca73f08c41ad539d828e045a824c05d20914e6e111801d0179497611381cf03e906fe067925c821f06fc0b1810ea0a3039c828539980de029a656ccaf0b6a32b29cbc07b21254e5661085b5183d4e4e2da8c90a6ef4ddc643539181862f729b7c6df18794cce1b29322a21713cc9994aad97da04cc6204aab8c6a2ce2554c5e90bd62aa455686351555336e9b78cc30812336a626cc4d221631829c7c6f90cc94e3609b812f18054e2e86787cb021d4e2606a80730179306660c818317694e1e2da8c8ea70b006c08b5375a19e1dac9ba538381924e06035808ea49f17a42f7924ea6ff051c2ab537d822e0d0a9bdcab706854de6393871b06a92ade09d80f1022d2ace55b8ab2a6ef2fdc1928c52a6eb20041ae5373993a16d464f537188ce0272626c233045a31329b7c411081a32ea9b6cbf703023062088c1110f5d498606480d1177525d63e4926082231f24088497392ea18bc4b9536b88da0f9a58ccb19163d4da65da818717ed0ce619c9322a6cf336c2da8ce298e70d8c99142df8dbe0b7a631cc63190a08a46394c63846e08b4631533f88324cfa66ccc4719b216d46705365980616d45ff53638302309a9b0cc3b030230729afcc3d0302307a9aec6fb22c120ae0c080ed10554d6e36f8c80935317a42f589a8a6b304bc8268c02a6af050c08e5355967a18b45a14afb96022bf43178afaa66f03cc08d49a9a66e26a49a9c6350c7e268255bc62d156d4d463e080a6a64717a42f79322970f324c3b58cde970b2e1c5c2863f17192e1e3178635170d4d3e00d809c9827305c609832517d52c6e2f98c3a930b006c08c4983930a18bc4c14b198bd217ac58d862f163126a62f485eb135218bc4d1534d8162127a9a5cc43269333542da8cdea68f17a42f7824704094d16123829ca68730ec2798c40a68317a42f683e4a67f17ac2f6850b07f90b7e15482dea67b118420e83e2a67709041aa533998c230341928c98a66f17a42f589ab934a26bc31689aaa66b051408e53338bd217ac4c389850c5a260a998c5e90bd6255c997c9550c5a254a996d32112994cae5df8187180d4ca662885f319154bd66218bbf030e060c60392f5184549e60709278a4bb1ecc92e5159a2b20b6a993c34905894c960b6816921254c8e1228204a64330cc616832517d94c7e11e8222a63b17a42f5931b80c2017c33453198daa16bc33351bf8e8e46fa864c41b21911ed63da853ca62f1ec44019060a62b1a0434482c8a6270d2498193118d76180a987c3930aa14c360a0850f261710642a950c984824322482c76b0be62412984c3bf07c94c1e220849ea60b145428e872aa4bb1f640e05075a0ea4972981c1d504014c0606f90529ecb0ab47b2524789c2491a97fc2050692091c31252fd8636099c1c452fb8c16091c30152f98d720f7430552f78d7a0a8297ac14702294a9e39892a6a3f31d4c8fc872aa5e735c47a782751f1d46ae07291aaa5e31bf41db52ef81ae458a976c16f21364b72975c43b0af615d296ec16f25620e4284dc72921354ac634d826704d220da364c6c9215942ae21b84bd2305402e12282088b1b252c2c6879b128d252609e812c928b1ca42b1856d201a0e422c6c94b0eba16324a1c74f201516364a5858d12821b5496e894925d624fc3a784e1256242ac4a1852b248e1db41f5862b0c6a188c4a250ab8daa165c85552eb929616a44a5875b25d31b543ca52cf8c221db41f585210a3d16364a5858d0e964b744a4874d0e9e2514967893ea5c3167c3ca52dd8f32252a2c6c58d0b46252a2c6c94b25ba16344a192e1127e252c958852b24fe2514973c6350ed94b961f584a5093149fe3ac927e8b1b252c2c692e38daa199a970c94b25bf1d6c2cf86d521554b763cc8948a13715e4223909aa5b7138c28f52d987f61d7c28f51098f66442296bc757204d42a6854816f0d360e4296ac63f0ed94b4e0a7855ca5a301d41c652cf8b3e49fa966c16f07154b2e10f8026a0c717ac83152c9879217d2813c78f204d4b1e21d85a0a12f097484b52c58e8e07fc961c39906814b060b79250a57f088c1aa52bd8b1244ea95dc16f0aa113c6386832909e21dc295cc10109d94ade3298788a56b1e2c3ae9264a56709541bc52b18e7224f2957c62b059e1b8a956c4bb21a54aae2c4851ea5530c3c81a8341028a045a953c63f0be94a9635c847108f2180c07086630cc20192951c62d0be94a8638e8788a37f1aec8df529f855a083a94ec32503e14a6e83183fca53301cc06a9053013a) (ReplayFast.packedGroup 6 0xa72a69c6c129a554ce31a883c8b271d6c2c991c8aa631ab422ac42d08a954be0a790d4aa5b05bca67552b84164252a94c1d50445549e36086350e9a184aa92c75b25b5548e33a8454aa431ae4301551f805a00c427d480d904220341ec551d8c6a1d343b7551b8d72181aa67c315299d53b62f394ecaa3305645c1814f02a24bac2c78a08aa2f03d408d548f862e523aa8ac4410b1615d2a89c26504c2009aa88d26702e9543e22090b8a3eb1d148fa550d89e63ca2a85c74d0c21431e0d780af218d54261058612aa0f20cc19f550589c61caa41ec7331079540e2b0867d06f952e639994b8a38713648e155018cfa0dfaa7fc3d5254d53f61108354a9f70564a665497a4d2525c80454f98db2126241ec74f107953de030805f0cdd53d62c792eb09a24112a79c4a508e13ab60c08eac8cf3158433c870ca9e305644fa54ef830a13eaa76c7510e1946de10591b6a9d7082c1ab8354a9d31b3c3ac8624a9cf149427c44f18e6613c2a72c59725d1534621b94d0a947528c0bf54e3806e00cc14c54e18dae199aa6dc539280d4a0694094db0c09537e00f802302e953761e194db88420f82a6cc4bb29af10dc23b505d8d6a4172a6ac08d0d6209e21cbce5d1ade061c783438f84ba0c3c1cb838ea9a718d437154d18976127a856c6d52159533e1c886912159533626d842d0ac1532e9e3809ca9931f04a3454c7886e42e2a62c0df0145530e340868f08e1530636186e2a97f07e401354bda78e4c02a03d407009d52ee0a98ea2a9731d3c2928770a96f3bbc72481811d4552d61fc8026a9671b5c85654b181c25082a57c6d9058945a634886950d3645a294ac221252952b631a8b98a957136c2b054a9853e4f7c8f751ffa3fe2ae2a41c31b29060e42850d0a10445529e80f86910ccd52963528278a947007c276423f80be08fc08b8344a94305bc2c792b1a562426c1c8549f8b32527605d81aea5f7182c97d8200a9370c5486a84e302e613a4877821b004d526635a86cb086e449c24c93bd261211d285cc6d921714df603a80a0a5530c3c95480f3206a49341a152a9861e4aa4101805f048a4df2a4bc24d083619baa4ac2210ec249a41aa862b06ae1dba957c6d3058a4abc312549384c641daa48c0b1093503c6078812ca91f098410d81e0a91b1a9c39b85f6a91715cc2ba84eb088e009aa44c21f03c1134627484450ae1132e26884caa1bf1b4c93482210c56437aa43c6cd04b20b9c35b82c506920a6aa42c2590d6e1a7295ec4e32579520e00e802102ed5206216855ea8ff1b0c5a452d1814201dc968547d84a60b44895547b86024682a3ac30125652aae31f8aaaa54b1d0c95251d78f1e475a906c78f2419476635c91d8821f04bc08751f98bd647e23e6c1310f9944b63c7912ca8bf1d1ca3a54578272517aa2ac41328a9464639c9190a73f08b49cf4833847620ca93dc36324f54ebe09893ae88d3119c23453c1881a4f028f6c5e923d94d6609b9358a50b04bc942529d84624a7292ac42124a9457e3a6915ea83f091ca2b443d887a507a9e1c5c727854ed622093b4a54f1a7c953538383064e0a935c36524d5487e3b0921ea4a70304929522f848648ba921c0c7248548fe069923e942f1a8450b48238eae208a9a8c0c505c24d443f7493b8b1a24eaa32c0d528c94ef603993bca8f3050c1a75309882a4c22a3bc41f2681466e3a3919aa0df00dc837543b8db202ec1664313862650eaa3ac1ff233611b497b547384160d528f8c2e723e151c684b8ac4a8df1e6c59b52c5861a0d8c962546d884e155a0a6c249029951ae1218200a8270f84a0983e4a8d3103c06987aca8cf0384051546580e61b6405e5463834e518636c9162a8bf1dac1af51cd84024734101545d845a17cc0f9c1cf03e5516e3a18604a8b31a1c24f54578bfe0812a2ac23928a704e43d954518d6e1bfaa27c0df2841513606c9162a8971a4434d84a2a89303842339258a88f064c9cc54458406009492d54438fe61f6a828c24b20a1510604180810d3950fe073824b0df60bf2a1ec0e509a950ee1888026a8731b2c21b86b50d3950de41b943582e2009a228c6ad085a114287dc13d21f546363c7918ca587036403f527b861a4b0a165c05d24f50b0e1658691058550ce2f386c10cfd50c63299268a85f1b5c13183b5059150b61878393205111a63c6846900ea435c9e3541da83a11c2a15c4eb0ae14a8e34f92a2a85317b42f4806107c9509e36d87a4a84b0ed437f542381ba508603a9052a5bb1ca44a292dca83f025c12f8084a83b1af48298472a8371b1c31154198a3204b2a0bc49b107e4fbc21b86d1093d4f2606893c8a4cf0404933541580d250529cfc2ad273d50560608090a8271ae4302428385061a729f4c3bb27d150460e7820ea81f117404e540d80621024867540b88320192a04c03f2211501e40d84b2a80b06940e5537181c24dc29cfc60f0425172e3bf877b20f1142e20c814b0a16172c2a74361864a0d822eac325273d0a8e2ea814b0aad0a6614c86890545500e18f835aa803205c1f653ff8036414a9fec5670b014fee0c293eca7f310841f253f788360ff29fac201262208129f9c46d01394fc606e809c82c704340b181bca3db0c348f653ef877e10541f053ed80d602429f5c75b0b524ba29f4c40307d94f9e34384a2a7cb067490553e380d2))) (q (q (ReplayFast.packedGroup 6 0x48ca3655bd8876161aa92c59f2a4954ee399863f2a7556ee99b811b063a0e2aadcc5a725d956de31a8610ab6b51040be5499897a5262ad5c7612ab555b626c956ca7e301d49f8558786020caaa5dc6cb097a55a49848470a8f71d3ca3d503189c640c2a4ed44102e951ee399923989b21c32913c2d10dc50c862fb83210edd47b640884b2a33f04a4013517986022a9a8bbc30d06c60d5289ac5a5293942be348829ea1531acc3014cdd84360d525acc729063211142bc4b57862a263c1c983630e1e4dea5a6d4b507ba0f1a535c7330a720d643b84a2585ca0a72494c39b076d1bae3578cdc8bf348048bb92d883cb24a439985f915c6267c0f28b5d09b21494a5c84f906ae040c0858aa709bf0e4c26ec98f0e1e467a0f2c929144a17e4571899f062a1d8c4c78aa7021629ac1d48a25125217e45718315133e425c51a8763131e42a44fc8aa7021629ac39981e509c61abc47b88fb0f1a15641aa8ab726061bac19581ef171617a45ab8587089210ec35c8b4d029e0e1c2b3818d0d3a022413986bf16b21c2426e84df0cfe1ee63d587b896b3042c39984f922e647dc29083c9171e147c30f8606969b10ec0949091169a09a413383dd2b552d5e73383ab075a39247148275244d1bae3b1898f212e0c541aa93030252267c553810b14d6138c47c878d0e661d94385870709f245cc5ac85210792161c21d8b4d029e05cc1c38567031a424c28f8087204e1d2435c86070c421a7423a824108361bac3364b4d8252138c848857904d2099c28c83c72b5529ae1c58b570ace4cdc72f45f9925217e48e28b5c8bf324a45a687331252267c512876502a244d451a85f9154e0c04a3d810b06fe0e74195818d04a229e40f1808705ca42bc14e45f992521ccc512899f02a244d451a81910ec6138c3c68363073247b48128b8b156e04942c386a714d60cfc35e81e3291a17e431f83c917260bd41db91ab039544d63b184e30f1a1d9412a902d06fe0e7417f8707060229e4a4a8aa7171e0d8c8f683552472082c30b876d07d614842ce851e980b1adc14f4a6b8d0e10a434d843b226a2c32512ca25125229ac2c08b7309b6301266ec62f23f930163b2854d0e662d74292874f19ba3f341918393154d29ae51289290eca16045358b7296b30d5455b9303180a394c71b83210e192d5e1c593371cb929ae3b1899f131e2a9c0858a6b169b04ac4fc4a6b82a60634a668087161a56143d24a2592522b8c5b991e302b2267a494c75d2b3e24a24f3d01925fa088a4c7d097062a0e4c1b18355156e541a494c92927d6160498c875d0f361b545ab898f029e45e24c7d0970aa243541d58503169a263c5128b5914d6279c16894ba96af0c545ab901f0aa251a607c925696af1d743cd83a906aa082c5ab5317872646042a894a701f206a492b51798a06478c5a6507380be04b25c6c74d2a4e18d4a8e820b0c221db41ab835507d6148483947e78fce51a25b7c30116db095c1bf492992ca24a20fcc74703f20d1256cc235262d25963ae959e92531ccc5b6892915b22a144b284db021613e429293eb15a124a63ae93eb12521b3c2818b4d131e2a760ac91e292532db49f58a9d263247ec4944b6d8eba1e6c186836327d60d541058b570d9e49fc2818b4d0b5e2e348f14b5796ae2dba281c74f0a4a1364281917910792a763998ad9169a2db454e84d90e9e179c94ac3010e19470612c82e525292e36568815f13cd2d5e5c695272b0e2d5a5c6cb8d16b21d348e055b3873a35eaad8c7130bd241bc1a04b6f96de549c5b655af8216267a18cc317063156b622085a50ae956ae47c8026a50352fc940432f865e1caaad4c4e30b3e15e2ad3c587204956960c08e5aab4700dc01a8346ab431b5c970559f8b464ba2970c75b25c156760a7902081e304ec078559b81424df4accc2692121475e3af91d683fb194490041f983fa07e4111559786120c1c3d387dd03e153be1ea94eea953096435b82e72951565636584bd0dfd544e86b95130aed564e3b09114aad312f4ab49584a17b1b3485e54858d9a5212ac8c41f0aad563e0b9817121255446a209510ab1b168ca705567897a559aac5c5a70ccd27be1c3869c92531d942a683750b0227bc0bc892913ce05642928ecaab13194437f55878a4a1d3c865551389d213aca89869cab0b1ad425e94d6ab07053c8f15581897a55fe21b8474aafb082ca93557b8b5e4ba2abcd31913f555de3678622aaeb107c1f455738eb61b5c2d6c5ad0f2952fe01c80370c154a06a5f9280a9cf1364a735571887611daab7c76106a947de2f391f6aadb149441e9543aa8613d2ab5c62f16211d9e39c85e520ae0f54386876709e9559e21b86cb0d6a126489393092ace11d2896c763225955a69de849caacf025c04c80bcaacb4f1c05054efa99a136ca779210aac71a4c39555618bd24232a7ac57b29e9557e0ac8560aabb29cc1108b7ca98f1664a63555b8da2188aaacd1bf134d555e39c955589b253b2aa9c4410ae955460af815113353f9636f8fe4a55f0874957554fa0de0d12aa6c7570e8a0d943c452fb8e864bea950c7152541552e20887b2aa9306146a2554782162282aa2c6d9093d550e31583c90c05531e25d94c6aa8304c427c471f8e2e1c7c3c4553f8c5654f635c945aaa771db427792a6aa73136c0ac9502aa6f060427c55358d36) (ReplayFast.packedGroup 6 0x2ce25a7c7150b662ce62c39624964b1d145928b4f15e52c963a28ba307b228245928a83073a45244d94b258e8a28243a2872d05622d2c34f8505174218b482b8b150d82247438a870f0bea52341e481e322ee523c10590950c2a1c1c3a883eb16d604a421c83c7004e0994592825514860e6404b92f6964b0dfc0a889b2958f1d1c3a2949712050f66387957b07b12a760768163825e058a4ffc6e107921294b0943d98e8a0f645c18b4b16ae27fc5794a618da2087c24f8499016e46924ffca9d13650f663a283d916962e8c15887150f4a163c89d8b1520ae18b45d093b524a21b442eb81a7260d0f66387957a85631d143a382b107b227fc98c8b9c87b30ac43a28747173a1c3c1ec959f16f10f6615887470e8a2e7459e831f0e5a1c3c9f594e516c22e248ad924923ca0f62158c2b10e8e29845a78ac694c30ac43a38b3914c22e5c592838113b64c6459f4b9785621d1c387959f167d2cee3a6872d0e2e1c3c30994eb0edd2ce61588747167e1c3c28291770f362ce41059527167517e639687150bf12dde2208578969f1c3c4c74337a0320cdc4814a7baa1e175c9da450586c6240a158c2b103ca1e74282455b8e1e140a158c2b10a0a1b3c3a3870f0ab629ec2d185a90a062d3a573c43b0af129ee282927f05611f3e23a85868247480409192f88ab7136c299831f0e5a485427c83d90302478a1ecc4db23c620ec2ad84310b6e13d427c840901da04bc3e783d892071c5c38794fc8a0b1d1c3878505131e2ba2282c747134e240c50082b10e1e0dd428291772b8e088412b8a7c8a0b141457449038e8e04ac8e28b628a0b0e748bb822114f90ac6158874717322d5c1588a7b0e8e2b9c3d181e515d2095c282890316c51416299874d09b21412481c12b14020e744814ae785621d1c3878b9b2afa45da4d1c02d006213f2481d5c7134d0ac615888ff8f3a0792406c5bb0b6e04d406893a2856314cc2dd8a7b0e8e203415889a30d8a1d3412b8533063e1cb438791770f36082c48188ff0c32184c3b884070c7a04d41ad8801219e030c06782b293fb2adc19f49a38f362e5a158ca7b101a095c29987470e5a1c3c36192e722ee0d8c10585bb0362268c158839d2af1268e16782d1076e0e6451b480da42a14cc3a3872d101a541c9738ae70e8e1c5c1c9879b07162ddc0b789a3036627f2a83c8fd12ce2dd4adc89fb03662682a39d1810d221e52573c79b15cd2036299872d0e2e20ec8a380d1101a4b9c8f18967029e2d7e1c9838a901b136c27a9011081212d4218880c94f729ec0f2879d14f607943a3870f173245dc10587a32a4e2e6a19ec717098a1b2c983902107ea01ec07c81a702ea009c97e8267067a07825a0c58b227529ee53d85330e8e0c7c3968b410e9a242c48390e90ee218ec31e85bb026a0d6c40089a70376433a5a0c747173129ee3a38b4114f653848e285a916bd4d56286854ca5cf1d349734b418e8e1e6c39687170e1e0d8c1aa820b2a4e23fc481874d0a660c7c2dd85b721d21dc409a80d10c7618f49d14aeb8726425ca834adf88224e8a564cb3b168e18bc5a04aab95564d524e5d4732a4d09ce139845692cf2bb4b0b8adf2c32272c3cc89672c2e2b7c564921515d5589e20c83fc92cf06cc4b3514d80f64532b12c4410b4615c2b11c07b02e958863aa8788980b0bd4602513f8e0a44fab0fc3ad1d2105fe07c807b02fd587622095ecac371d5c3c45619a6322bb2b0bc79d15d907e60fc8354ac2b163c89d56138b0211c2b08c14b00ca1064b07c4230935583600e802102f9582e145944eac131cac933856902f9053620f803901b2053208ac1430229581e21b84bd08e1581637793c6a327098c8c95523aa461b82b01c62b29195806216867eab631c9cad850bd8f1e42f282fc78d20bd520e1339482a0bb1e3482e54578472515aac4c6b32b1147563c691d4a3c31cf48f055818d6a560282bc73d20ad543e2d2950ea9130c5ca4444a186ae1282191c73506454e9601793a4abff18ac3178623173d57f635591fca24b449479655fb89b6472aabbc7592aed57e69de883f2b0157de25e8498a2a30e648a855f58bd61b1c37f93c705ea4c02af9c4db09b22d52af8c6510c0d0a8e85b82a2abdf18bc87455ed8176411a8dfcb99147e46fc55a55eb8d821b82af4c63f134d1f3e40a87cf0219550eaa190e8abcf0b9ca2855e5964614ac58b55e3877e0f8aaf0c0b101d1577e365849cabbb161cad655db89521a8c37246d38f1a17ac369905eab131b1cac452c98dfe11c431592c8abb312942db51db8d96476aae1c4410b1615e2a2fc68f08f14be62d592d8a2a3517c0ff95c304be4be41d89150a5ab1cc496a46a98e621aa42fb55d781760b948f7c6d923dd57560e4949eaba7096436682e7058919e60ac8678aba31b2c35a84bd07561bfa8a8c31322a1474e2c891d2969b139c21c8b4d004d573e34c82c887bb1ae421c83dd004d5736a7f863f107a2c221eec3dd08e155b6399956cab97094cae4c2d129a9571e0a8837ca5031acc3a39280a97710dca5d55c582060cfa8eac5eb23a9570e0ff919b08da0a62a9dc7332a761c32a73c73329cd438636b90e0a43306ac90c55c180b20bf2386c5e50e1956fe1fa83c6829305240e551d589c64752adec02102e9472e8e5870c81ef138c2bc95bd01ed4abe13092ae8247)) (q (ReplayFast.packedGroup 6 0x1d9c1858b1f14e22b1c5b28b4f8d822cea58fc6a70d8653943718a2b059e0d8c0e490388ecf2da407783d90e5a1ddc3b683570e9a2d945638a710d861b8c16782d11456049c1cc83b7251e0cfa310c3d9107a03be1ec82b10c7e03bc3108b130c5e2e7c5a4862b292e45aa077c2b10c421cb41ec8b4f01de229c41d842d0c56480486d8b2088a31e8c59b40ef8c8e18bc322831f1622244c4878b4507aa136c35394cd29de1d9c2289211163e13d407780cd026644c25a7c62105620f643178b4f16222df45a287a306164644ad38b649fd70e748a44b4f8f462d3c1ec8b3711be236c15886470c8a18ac18f872d24022c843a7852b101a1dc25a7c621114e0f6415883d506161d1c38786c70c56188c98487450b0e3fac900854c939f1a6c23846218c420ac41ec862f0c7e18ac38789cf169e2e7c5c08b930da257fc90083eb248e2da25a7c6b5139e188415883d90c5e18ac39687130e222d3c5be8b450616136c27a83c90d9612f4a1c95810dfe09fc8d24b4f8e8e1c3c31586c70c464c243888b4e939f1e8c4e7511584a242424e7d11507b20ac431f862b1692273c8b5d20116d1445615883d90c5e18fc8b5462187b20ac4317863f0c4244548b5c7a3173d445688a82b107b218bc3108b45121e244c3238645063e2e3c4d681b3037606e450187b110064be409594b916c944561ec82b10c5e18845a29115205e2e3a88ac3d9056218fc3178621173e1ad45a2843b0e5a4af4267857b16ca11c429284d9079213d2310c62b0e1e1884aad502f861616ea310c3d9056218fc3108b4907d626c48178b93061616ec1ec82b10c7e2e4c5a481b3140e273c87bc12b16d140be95e8b690e9e45aa310c747261210ec31587110d6a43dc387862b222a10ec38886b50c42076c25284cf22f60fe4a4c8b3711ba40bc4f190e7131545ee26784a507b245eca75cb37164214ac2db549987b245ee0f2830b0b6d43deafa8474969f1ad425e95f52b012af62529146939f47141ec48bf8f4626c2453c55b114e274c5ab8abf0a0a296412b839d2b8e25ea453c2b107b2156c581870f02562c2426c874f0a4a573441e8b130c561b1c8bd86228ab7229c2ad9319139d156e98c88a707b249fc367855b0b522742453c3d9114e23fc453879d15f1229e5ab88a7157a2d3c57b815f2931229e39683d90a660ac44d18b57063e16ec2db81b3036e06d4a7594fd0c8a18fc32390f7117e47ec45354fd8a66268c35390e90bea52343bb870507a608c427c880d000a1f32a75c5a324fd539631f94bd8d860b4493754998aba13849f58af4a92f14948c844c58a8a13145c4519187aa464297cd2ab06b54b2613d80cb04ed4aae32382312919492691185bd019e032413c522381a6033413c502f887641142d0430b8a660792009c30b00252e5e1fa849896bf1c5438792aa8bf316442fc4b3590021fcc16d498f9fc6065c6fe45b98ee21914323880c87b30f6459a87450b72290c35b8b97169616cc15886a70e5a1b2c4c784bd086e0bd41cc9451259218ac2fa85f70792078cac08087136616041b1833f020606340c7814f205d263e1ec86cb166a1d142dc8a4316960ac43538b1507aa478482b81e30c560bd41cc9451104e129404384588b730f6459a874524922c5435a8b970b66263c1e485b9097a10dcb0945b996be263c1ec8b350e8a492458a8b9716961cb421d89b30b7240bc8ce83c9162a1ad423a8087031e13cc2dd502f8366060450492c716d640b629192228b732cd43a28b5f24922c5438a89b3087640bc4c783c907b21ad45cb872d0b7211d4043818b0366494450445b9969616cc25284670b7206cc50492c716d6153429184d909f2061c69645b9831213cc2dc4b5f931e0f241ec8b350e8a492458a86b5172e2d2c0a7902d170610ec5af8a09136606cc0c4818b09e6021c966c475094a16e2816c14f23c62d2a5afc14f166a1d140b78af304aa0dfc3838b350e8a2d2c5cb812b207e2daa4c7cb350e8a2e5c5a5872d15c22dac0958b350e8a2d2c38b8a09131e2e0c8f1814f02be2d7c579498f8e1e4b344c7814f166a1d1450483d924922c5435a87130e222bcc816839d150603e4366949ca59b2cd43a2872d16962e5c570902116d549263a28b3516960ac41ea8449172e16cc396883b17062b84ad38b6a972f1d1459a8b971729469638787450e8e1ad43898711287212f421b91a50d9645dc924930921925604a5e86fea4931c3c8bb81db093a01f44c7826aa34b1b2c17686ff22ee432415f849c84e719f4139516f81be49625cbc7a307b12e261fd9183243e04a48524b79aace526259ac79b07b12c961e48ae189b22b8258fc4db07aa13ea570c52309e91f8e3f18800959b16cc3d24a9d87264b324ccc5872769151636887470e8a1c54387859125b20fec2a2916e87b326641ec87450e2e2a745c48b3509b615740a7815f16be2b8254ec999164a1d145bc8b2513e71c3cacf499987b22c943a287170e1e2664acf93eb16562c7c270855d029e057c5af8acc93330f644cc84db0aba057c0a791e50e8a1c5c5af896a93332c941ec87450e1e567c9f58b5322b606cc4cc43d9964a0f643a2870f140a1e744fb8a9d2b3e27ca54ec74513c2136c18f872d27d627ac8f1852322b640cca9b84f909622a725c4c79d16492de63ce8b7096c30e6414c4b398e2a) (ReplayFast.packedGroup 6 0xe3e19e957b13b10cf60af91e903a31c2c2ae4123824603bc3898711252d048e0ae8af916ae2b14009870f071e55ec59189d9085a4362077c3d902ba0ac43538b570bca07440778b23158a297c12b86c30246580457c4123886e1b0c31f86a729ca287c35e89ff254d03be39682b107b22d5c31f801301de250c9f58ac081df1cb415883d902ba074431f86a700261d1438a80ef254e250c09186e1095229542ad8afd276e0cf2077c0ef0e5a0ac41ec815d03a218fc35387450e2a1af42c092a712860f2409186e1094a434a077c72d05620f6431f80130e1e250c1e580ef25d10f2ea7293eb1435048e33a86c10d86298c52e8a5b024643644dc438f82ba2ce400941e783c652320e8c9f3002505763ce801282b71d3c4a1852b0b7103be2d48a5a8027004c0ae84510026056c5348b57159e0f64077898b0e5a250c590812b1fd6278a0adc01305621a9c077872d07b2056c0ae85f50e1e1e8c2828b3722ee2d144a1820b0e9a4edc30b415d80262d244c582b10d4e237c46d80ef0bca0c7ca4681e7165a2d5c0e88acf14d2056412b815d28fe19fc1bf86e3086210cc169959683cf004c0ad8b0305621a9c077872d0bea0f245a4874503a229a40ae947f14461b8435e84a50ece1e920e8c01307b21c3c28291772afa2d120aed47f244d056e0e887a308920ac400986a701de0f643a2872d0e2a2cdc2fa84ad0956112c4a18b212b4e2cb40ad89e302462d143a680130e5a0f640778b3712862c8425682b109561a9c2fa844b0892569c596815b13c616ac2be83d111be236c3b6876f027216d495587ad0f8252049208dfd03463cb20adc6a70bea0f2c1e886a911be236c89f90d929021db43b78acf029e056c0ae813925560e3c3d78a2303ce1ea2256c3d90562004c22486a7095a11545968587204a53aa256c0ef03a211242568587098a1be437e8ffe898b3e5c37b8fa0895b021c1ec80ef0562004c35481e3059e12b20e8c2b100261a9c07783d91692074459b84a90d521b9ca9181e3059e021c256c27516c2288a0e8c01316920ac435380ef03a212b437380cb2a45074615880130d4e03bc39683d9169217d41e888df03a21b045a284c516421d3c3b792ab11b6133c3d8880305620f64077872d0e9e1dbc95584cf2805074600982b107b21a9c077872d0bea0f4435488df11b6179418f86e30dc2034c117844b0cfe07443ee87df102e1ebc2678b2127d21314a858b44899f1d3c298876c898b004c46e859109890cf63a686c50c210cde35b91f084df034ca0341d38d021262009c2b10d4e0cf407783d9063e1cb4a4685f5107a00bc1e9801304de24640e98b9306161ddc955880c84df0f6427787050026133c077883d067a1d142fc87a50e2a2d0436186750c4209bc2b083370a8a474c50145458cea15840a786c302be474c53f90d515d90cde4f68b6514e2057c19b8ad684df15145aa41d1845e09bc0e881f08bf30f642778705002603bc41e833d05620c7c39688a70e1a1a9c37186e101a6523411785f507a600bc82b87b3104212cc29985f90eed229e29c95410eed151695e854516f91c363a2891311d215143d245f98d4e1b8c37080d3291a08bc45385f489df004c26782b10d4e03bc39685f507a6523401783d9107a415c3b6876f21d20c2c29c92ab0bf213bc93786e101a612cc386882111d21eca453d40d10024be2386c4b31042474c48987b28bf30f6439680ef0eda0c2c009883d067a2da42fc8b9e89df0cf415880ef0e5a004c1ec876d0616133ca4681e3107a074c361833d09de2d942828a7089df1b0c35f8545086e164425d891114fe126424f948f07ea02e48cf41d396d215145cf4013899e0ac435380ef0e5a17d41e6948d005e0f6441e833d0c420c7c3a687b70eda0794277870d03a6229c33a86c11232281c5b492bd170215840ae815f02b6004a453c3d901de2cea267c2b10d4e03bc39685f507a6523482b833d07b20c7c58988a716221d34360909522be1db437186e1044e14e406993a4867b03bc15890570562133c1ec88a716221edc19e81e48f6f1d34af7433d87b2133c4538b110e9a23143db80ef0e5a20f458485890eda14845af83eb0c2e082c19e47b7899e188407783d905620c7c39687150e1e415ca46883d13a6229c5858b091622136c3a6915f23ee57bc3b692ab03a6079429085910a3e0fac30886170cea1b1410785610fd2057c0ad87b6958f075c135474782a20dfa267c3d90e8e44c41e484cf0616079415883d300622b1c34d86b50c4203bc3a2831f0e5a1c4c388903921d21ddc38292ab09f204c4aec847500ee4a6414283ad20a602fc9e892f91002433c01d885b10ea06cc6de513181de0ac43968b1e8e8f03bc158872d0d4e17d43a380ef07b20ac439683d3063e1e8c0f2830b0eee4aac47988ef10191d1e8988ac70e8e1e8c2c086b52b0a0a14a5d5131897a2b1c34d86b50c4203bc1ec82b10e5a1c4c38886a7207220f42fa91e3079211d494c91270b2227b40a98994a1b71d34967503986160794a4690e90eee078c38283572b8a13e258fc6a70be9133e35a84cf0ecd2b1e389871128711d9e21d857b08e1188615880ef07b21d9ca4681e30e5a0c2c3bb83570eda1c1427c8103067e20f482b8621073204ac8d28b088ecf1e8c310c2b10d4e188407783d90e5a04ac5b485f703c6)))) (q (q (q (ReplayFast.packedGroup 6 0x33a286cc5e90bd642e602e805b0cd141ae360926ea07317ac81c863f0c5a2e8281cc5e90bd652b45ce4fad8e361c9c15c8354850f17a42f782870486080a7cbc68b0d2a068c1644edb98964dbc6184c8783de29025d1cc5d0be632fa177c6930bd21a0c2f6841d055f11dc1f341058bd22e6c2f58b9f0d2a1a0c2f78f97020a0abc1778c8706ce0d8c76d82051745321e2f48b9b122a24642f58b9f190e30d463c8ca9047204d4067862f0c6241f2177c2ef020a17a45cd85eb173e1c9c2f7871305d20b941018a411db60d047d642ef8bd22e6c2f58b9f0e361c9c2f782ef14823b6c7d0d31f06a93b6e1b583630e5a1bac55c42ef855e04142f48b9b0bd62e7c38d872705de427c1aa836b0e5a33663178ca8855f04147cb871b0e4e17a42f5866506d63e841aa83b704820b9484f41058bd617a4082866506d61d947cb891512321c6c34586950e4e0d54120878107561e84334909f17260ffc21282c919b206b450382af188230c46198c3d02721dce11a9132855f06cc4d841058bd22e6c48a89190bd62e7c39382af06ae0dac1b18edb074a1cb49918ab90e9a1cc43178c6103da32140f780cf1482463c57889b106021a9c1948105210a17d42058772855f41ac15780630832108c85c8a071f2e17a45cd89170bd62e7c86c872d0c5e312c81c8cb6a1b31e842a48b9316d22d243a8903ea173245c38d868b0d261c9c1aa8127213e424c05a849ca0d73e5c2f48b9b122a246448b85eb173e1c6c38987890e5a18bc64c8c4b19c60eac09a8cb7190a08d481c8a0702562da4297852b037d40e60cb819517d230ac30ac0f9272d0abe48b868b0d2a0abc9bc909f0282019417580b305910abe1128f970bd22e6c48a89190bd62e7c38d872706aa082c10b823b047a2a0436290390e5a1e845c986a70e6e1854318906b055e4d04994506b8bd22e6c61685f3268230ea157c13520fa0d7c0db80c3019e1ff415782b30ff2095c1d046159932312c64285f50c2a04d40679100a0731d3431786129f2f0eb47cb502b81ae0b227d0c62b0bd22e6c2f78a410ac21aac8fa91fd15713e5e0d88edb1f2e1cb42f48b9b0e361c9c1da83551f42290483795b11f5b314c0f78ab89f431a542f486830bde0a6c8358205156e453a7cbc5e9173617ac5cf87650c5e19946544edb8bd22e6c2f58b9f0d2a1a0c1b583630cca1cb49918ab90c5e318462581ef074e0ebc5d1c29b14812dfe5f48cb7055632125b8c3251e992b4e56984ac96cf551c42c4b61a3fe2d225adca5510fd2d4621285b8968f26cc55d810b169529b65368b3696832aec557862f15692ce64d989a70c5e26b258eca09140e2bbe31a8a0295db26b44d9863513612bae366908895a7079459b417b884605ea560cedb1dde09d46a24a9d83ca12b2536d5af154d298e340945894ab014c0288035006e015c42c88a121ea40ac46e4a1b83ca232a502c6ad0c6a1b824ffc68127cd27de39792e693e7106421184988ce342e433895ec93cb3cc43078f2093731344822948a935f00dc9ed49a3861e2a724cec0f1229d238e35e92ac91ab425c9be48d1813a028c35b93c6877f10dc23183bf09391d9eacc80a08e5b1cb45668766901b56a434792e08e5b1cb44b28b7e8e5b2e8c3968aef135e20340a78153140a16bca67472d974626bc0ac93eb0e5920460a78550901b478c5a347e19f8e39742798fcc856b03fc0bb42af856a19dc15747678ece12b2124c24905f91d9e3ce8ba28e8b086ca1d472da1ba2d9a386ce571e02061c6b446f9817a458c8dc46e7832637b2354c24305f919c620b83fc8c8f1e34ab185788c43087c31445f989b645f222cc5a929c1114e22c867108a516e62f585e90cd515f60ac918a898b09642624561848e080a2adc31b04ce0e42277d3c701350cb639d810b065912b65ca84ef13ee1d74acf8b71095a26722a2c3a906a9141622283c689df4c645ca44cf8e82042c19544c58dae438a256c1530aba13849f58b5a895701d401344518f1a5412225c30b172a148c5b543d9844202eca8782c3024241421e5c013006e00d41a2438f897e4d320fcc30d00260d8c8bb937b156e0e640fc954e847f08ec11f42b18d860b4440f91b724dd05761f5924681df06cc8ad401387b2004c8e280ee82b710dcafb4123845e0b6c3f887e10f66001c0f8401387b203bc009815d03c9004e009879b02461d142d9838f079615340c883d901de14cc158831f0e5a1c5c38786a702b6268c1b191770b7603c40d98aeb29fa18fc32388e314da2b4c406839d1f59048e09183cb01de0f6415885050f6e004c387959f16a10f2e9f58012871f004c98c870f0026048cacf93eb13c9056e1e986450be9048e07783d905620c7c396853309b613d41e984f910764854097914723c60344a9b80ed021a1f2c40884b50c7e53f2077c3cb01de05745ab801307b20ac418f872d0e1e048c5998acb11a2235422589df02b60e0458e838f14c9112e98c801287a31e6c59443cb81de004c38781232b3e2ca2091c79b002503be1e5812301de0f64158863f16ae004c396870f12860e3c56043cb824603bc1ec82b10c7e004c396870f0796250cabd838f13aa0cf686c867d06790f2e09180ef07b20ac431f80130e5a1c3c4a1838f2b3e2c5a1c7c5a92391048e0ae8b5700261c3c5628123143e09541c7959f1645) (ReplayFast.packedGroup 6 0x16c2dc42e7816a243c17384f1016a1c6c39385e90bd617bc1aa813d0f3e1e8c1d68ca90482088c335805d120d0b9e53684f1016a1c6c34a87270bd617bc31882e704da243c30b831f073642441aa80f9209a4ce437b8241161e088c02b8aeb0172424a30bca6d0e4e1c4c30b8ab706892d061188235189d185e173826d0c6213c405a871b0d161a5439388a1073642441aa80f9212601ec30b82c9148e427c1208b7e8c2f17ac2f78b9485cf29b427882e7168217ac51f85e9147a02d438d872706aa082c39b86a70f3e1e8c5218a350e9a1db43b785f50c2e250c29d813925f20eeca0087fc968302d42f485eb0e2649ec5578ab50f3e1e8c55d8aa70f6e2a5a173ca6d09e20c7c5fc82e716812fe618f80b50e361a5439385eb0bde424484b835501f221fc8269093267201ec1208223178f0bb45754b9585f20bb411142e78e4e1c6c1aa831f0c6229b427880b50d161a542f585ef0bda0e6c82682f505ce4ce4990803304821e7c3d186f7044616e4164842700e6009c56980f9024e4d949ca8181032a24b25a0d04d16373154644832517f12c3e38d868b0e4e1a0c37f879f267616e2318c7270e3602d431883b694db1c6c39385e9228e29b4393871326f529b638d87270bd20e64837835489e302d43cf84f087c7118c1f142f78bd217bc01b824305ee080a2f1c5eb0bda143c1fe44f18c561a0c05a868b14da1bfc26184f10c561a0c05a868b14da1bfc2f485e3173a1e8c5c58b0f0a562d8c09284c921e92c3e05a862b0d061a2c37f84a5163513c605a8a6d0bd2178c5ce890909e21c6c393806300be1e8c5c58557167e14cc63f8b0f06aa32bc0938217212629f415580b717bd2c3e05a87a3161d2c6e2f480b50f4616dc5c54b0f8bd228045c589a7235206cc6204a6d89e2243c05a45e389e202d42f1890f8e361c9c318c2f905da427c1aa45e38bd613c431580b50d1617a434186ff094a1e8c2f18521084618c4536862f172a282448785be94db17a42f58b8f0b7e280c487c1b3167118c609581210aa9178e05a862b0d061a2c37f85e90bda178c20e83e308c2118c5c385eb1742246c48f86330c62324c5df8cdf190204e4065907c8bc702d431586830d161bfc25e80b50c561a0c34586ff094a17ac2f186950d0617ac53683d523c2114c6458c7b197a078c04382750ed60a7452145e3aad62c52278c3b109e2243c34186950bd217ac2f7836706c60ea41028b410536446c521862f147d13c605a879f0bd617a45cc8b9d0e9a0d5c34a85e306c60ea45a0901f15d20c042788b3e94db2d143178b4a921f1e7c05a490b963630b2178d37318690b9e34a8683053a0b9c178909e920f3e5c0e547c5abfa28d21d1c3250f9907b63a88612816b07b44858907121e29b405a87a10f022adc648862b0e4e1c4c8868c03268e2a9c082c32518b502d648789070f0204142d98a6d1216243c86c931d0c56241c3b281ed0d4217ac64880b50396310409a83a3135a216c42b892d0d8206dc37086e3095e44e21d1c5b30396310439b86a10bd606cc50186c124de17d411a8b0e816b1c9c2f485eb032244840938caf0482427c33482a500ae10941d1909319a6202c03380b509621f140538bde961f16cc2f581cb188206e40d981bb06be21d450188010d8250343704a6d921e436498e890703da04142f485eb1732269c3608a6d17162f1c50081cb03661e046204a6d8f42241a487cab7020a242c4838a6d161e1e840f685e90bd6243c5cc8b8b0d822f1c80a8a00978f17ac2f48b9912121a2c3498727025644840938b630416424c3a8861907d602dcaec849c921f0414485890714da2c3c3d0876503da17ac31686410c86243c4898b8f122240545018127212616ec0dc81bb20fa2fd40c08187182e01d45d94b0f8bd217ac4d6862d134d29b6389871b0e4e17a453689a7156e44344ad9147267129b65368c4b161e2adc6064b0f8bde17b40c0818718562f1c03a80f90066009a536c3ad1951241e0f681050bd217ac483490b83da04142f485eb06d6241e33290390f4a338c81c85d319d107b62f485eb0a4244fc4838a6d03da148489f81050bd217ac2f785ed0e264fe49a0907f00c2018c08e820526722ad44858aba94db07b439385e90bde1c4c55b9341068a0d0c03189cb8732080a0f6c521227e1c9c38981ed06c6272c55b910c939707b41b18521227e041435086930e4e17a434185eb0bde1c4c5cc89a70d82242c5ce907f0f422e2c37084a5095216d45878475010e063c0819029068a0e642b0490b8e361c9c4e541ed8a4244fc2f485eb03da241e1b58665226507b62f481ed134e148489f8105209a17a455785eb17321b0448589070d422cfc0858c0d17f62fd43329347081604e43b28bef0f4208c43708b8b096241f20f6c521227e1c4c8a491310f4a1d941b5907f14da07b4a464a6d8a4244fc3d2871320fe413486c931d0e6e041435085eb154e2ad454b86c10a462a6c09585f50dc2072c27985b517d907b682685210e361c9c2f485eb03da07bc9bb83ab075a0d549908241213e4d6433482a5084a453c192938714d9453e5fa8bf306be033c59a51498e361c9c2f49323228f0d241aa513f820a1c4c315907f207144c62f485eb0f4219948989133875232a2898ccc322622a5c8269338a26313cc8268c0ca2030c0419350e3a6b6)) (q (ReplayFast.packedGroup 6 0x2c7a5a8c13d27c90b7e07c82de8b8f10749a041a18b8e068407289738296072a4a3d3410b9e42da483c5e90bda4fe23edc56723e51f3e2e185828f8703cc3c3d34100c2045a3c1c19d0395178e20c85e28bab108c2a7401180222adc5fd45618d261a0c3e7450b85564d42255c4670b0d101e211937e874f17a42f58b8486bb17a42f5897284234e1482941f18dee1992047c46728cd0046660821103e20044047936127fa32fa108ccbf0b863302047c08f0bb632fa047c35d04221c6c393808f23520e9c1aa408f9956101c5db808f06ba31ec1088c8b02621c6c393819106aa418425581a30ffa30745ec87c1018a0aac9cc4407842207c4008835d030a30740c38c3b080e4de4255c3a7033a46a21d3c68b0d2a427c81583a6880f07c40088cbf030e176c61d43a7827a241a1aec1f100220d745db81870f0d0d761da81f100220e9c9b041f18422322c0818235046231ec8a78c56811f084464585e90bde0c7c1928c5719360a441034011880e32ec1088c8b0262040c01687270bd61c4c3e185d510021f2c3c1850b17b200ec3d787df011e315c1a28325275e043460e80eb002207c40fa82df176e09d463d895506ba45248bd42df8bde17b401984aa811f101c65d8783005a1f0c1088c8b0262142c5ec803b0f5e1ef42ea87cb02061a2c34a85e90d0617bc2f68037229e31ec16f831f021a03ac00580ed004e307403a8bb7011e09b42b0906f19861bfc63282c70dbe0aa44a342df8422040c8a78c7b0076322c098802d0bd217bc1a49347040e3194661826d05bd142e2038cbb0f0617543e587c30422322c098802d0bd217bc3ed8c7b16a2315c01b8615183a03b4086831f06924d1c1038c9b18ca330c1368291234a2edc3de850a96a317543e587db18f6101c65d87830f8608446458131005a0c949d7810d183a001400886150f5e00cc3ef8bb704ea07c23edc2111916040c8a78c57275e30740d38fad28991e1e1da8c3a8bab101c3c385d48f9b08f415c909e8bab00b42038cbb0f8608446458131219e00f463280050422322c2f485d50692315c19288488f870ffc207840322be32f22eac31f0f99142e03580cb011d101e2038c3b075a326a203c50b0186101a285c211191604c4285821119161f643ed87f30baa315c5a8831f0f852d461088c8b0206453c63d8235026200b42f485ef268e081c1a48cc304da319493682db19720aa42428bd88f87084464581030baa315c8a78c7b046a1f643ff813106b517563ec87ff075f04c42ea42f78bd217bc2b08399268d08462f582f716a231ec1d98c3b025e08443e187d9075e415466147c3819e142e0de8cab032e101e660848917b10ebe5a88c7b046e0ecc61d80cf025e467c016916b0f65084610882f7030e2edca248cbe874f582c64d4211880e30ec10887bd183a0e9c5db81850a160ebc63d450b819645849c04407983a0e9c5db82110f7a4e0c8b087c319350e9e60e80ed233e0bdc10887c9074e30ec9b0812f021a0c7c9918c57080e142c117823318f62fac661440785ee101c0708033197a321c2028cc3027e32e4126905a8a17326c28587c3874a31ea285cc3b025e307401680cf0f661f0c2858bd9288e0aac655450b85ee122466042f7805a32ec285834d18ca1e1c5a88c7b076630ec0978cab045200f415382f722a90e9e1d38c9aa2c317a42f7826d04ea493462b513181da44c25a8c3a519351e1e65d878381a6031c0668c7b17b22edc8998c9a8a170ffc2854211869a0842203c7831986101c65c848119811e0e126878716a1142e2f485eb1976103c66d8cbd0f0e4f3217bc5e90bd61b6c36f8cc30f061992108cc6504223302109c1a722c5084665587e90bd217ac108804d025e04cc61d8cbd0a1606949d38cb90036084c6618787084e4f32109d39f0c1e2f6410980d72511084665587e9005a458417b8cc30422073c62b93230666326a108d29f04222f64307849319710bde17b8cab027e00f43f4824d2322315c0e7929f041e2f6415282a7035a02f463d801500e64f545db83ff22fa1eba8c8c24d0bd217bc01b933300ca2d441ff8cbb0f5e03340698bb7245e31ea8b0c229045a31ec8c88cc285ef04fc2f485eb00ba46dc1138229045a315c63d8cc305ee45828dbc0bf00ba32ac01e87e90bd217ac3d7916b19864f34999878718ae32f40e7840f253e32ec06d8bd8a34b00f411687aea33f00f41a68c64a32317a42f58783271d45f60669051197545ee3178cc2a2d70ffc643840722bf178c65c514f8e4e1c4c1438343249d45263b291478bd217ac9c7513f85224ef2899c073013544c6097810c97a7030c0678bd2a23718bc316872ca1b306048684cad8bd217ac3d087a30cc930e66568c38a1030f2c4505039806a17bc2f6807b01e6009a7cbd55129e224b2735c18717591f563ea81bc995f32bc209841119a532be91d8ce2991317a42f6933c990f10342098cbc98ab17ac2f6859d07f9313e9a18bec9217242c6254bf99736321c55c4beb8bd217ac212935c94db29b4278c18703062faa173c24b0b7102d617384f1049a02d42f485eb06d60d8c3358b51084e4c8c1d48c5316fe17a43d183b3186a4dcc5c58aa703de28d2278c2e709e244ca5cad32305352dfe34a868321012c3e5d58c3104ea30b2575c241044529b67358bec8c63109c2dc461780ba) (ReplayFast.packedGroup 6 0x29602480110186130426180a5074a2f5a052c0c300922f7c0058011009a2fa42f785e9245e2f3c2f9871b0e261e245ea83a70ed606ec4d2406b818601242408be4809301aca24804880d700cc039909301d6004402685ef0bd248bc24484850e4e1c4c38d87250c8e00443e68041001600c434a85e90bd631bc62f8c27199633b40e783bb0be6183c9e08b7510321ea41c8816115c901362128946809312246724011819e03445e98bb118fa01cc9b88c80801f17a42f581f080170044a3b80110bd217b49fc80a50bd217ac2f7806b00160894086804919c6003c11b8233045a31fc635922f028a01341114049802205342f485ed26d60122082c5e90bde318c9178c4c8093002c082822d021a01ac008814d191202941438c690b6a0122143c34d00d505169b482871cd62fba026c5e90bde080c1439333066e26a2024c04d009208942f485ef069a2fc45d78c4d2646080c18f826d030e0512082c00b00d604149918333195105164ba87d6821b002c0358339020b0d34626400f99c608cc62d400b956e002c2e38cc7001e0294008814d1912334c0688ce30bd217b49c68c03005a49b43ec83e708da21545de400f80220534644806b014a0ea49b9400b8022053464480a5020a02943e1806b002205346448caf0b8e0f8c09b85e90bda043401687af009e1ef43e4880f07ce00440a68c890b8e02942da8cc5089211b45dd81870122002c00792850a460fb2086c0a50f8616d40358011029a322465785c707c604dc1ab85e90bda4d949b5814507ce04341578bbb08921ebc3de87be8f8700442f485ed18f605340088c89195e01ac2e387c290ab02940c381c28f870f8c052813706ae004464480390bd217b49a083e700c211b493082af0f5e013c3de881b09662eec3df810d183e061ca0a8b848f7f060c9f642af805a00bc01582af174d0f8e1a68c0e85df06040494105817e2ac4930807327e5024e076938a80d700440a6809300d602945878c89195e17a42f683e7261211242368bb9177a2eec01f85b501a22adc5d3802d280d024e0828237047208cc63a809318a1041664c8235046232146308093956e453a035c06b014a2c3c008814d191232bc0498105014a032401580110bd24c24a048cce820b02940088187030630343e18c2a812702940088093020a061c0c18bf50f86305a082c011029a3224049806b014a03240158b0f195e2faca048c8c812701ac05280c900561c6c3898789161e00440a68c89195e17a42f68093020a300c9a083e7261201842248cc7069e49b461087bf03060f8a082c0a5019200ac00885e9020a060c9848c890bd217b49a083e700c211240869407007e2adc5fe410d97fe0d3c60f41058ed60414052409380d60294064802b0e361c4c3c48b0f002205346448caf030e2fac049876b020b215488440938126331a035c0a5161e00440a68c89195e17a49b382ef26ca01ac64880932612331a049c239014a061c064802b002200fc93687bf00561ebc3e485e90bde17b49a083e700c611240488093001609b40868203020901ae0528011029a32249b382ef26ca061c064802b161e00e42da8c8f047201ac2e38cc524da1efc61d8b858c2a2f722e3cbeb002101ae05281870022053464480c9272a01ac5f58cc480d701ac01585e90bda49b43df8c7b01210bbe05280c900562c3c008814d191217a42f6934107ce4c240308449069e4e54035818301221efc177926d198e16d466242ef85de08e49c9414d8022171c0a643e3812250540358bdf20723082157cbad06722eca0a6c0110bd217b4341814d0d260aba177c2390466323c19c8c58829b029400883e3029a034466a414d829a0bbc674478785ea1bfa177c5e900220bbc9848cc9007e301c0168cdf07c633545c28449014a4e340a68caf26924a349369455045a324c1a68c6c866b308c0c08c0685df30bc08e82ef066a3282177cc57029a00441f1868b0e4e17a434185ef0e260bbc37f922f0f0e0d02177c01107c6053466a8ce919420eac17747878136006c3c34c57823a30bea148010985b103c259882d0a7930760e1944305b52ec606780c91761303e01f803d18cd2c3e09b8ab3826a3242558c0d127212aa6598862f165d177e0f28a8e85df1c6c3898789170e438c39640a580220294177942901ae1a2c34985e90346072c2ef85cf26121262483c5eb15522acc88d863f15610bbe17780a4829b241c00840a5814a00442f485ed179a4fe42e38ab7189630f42088bed18ae2eac0668b0f181e04c40998c33029a3102607cc1d185a1f34617803d189608cc01780390bd217b43d787bd0c2a303c63d93fa961f315c60e80390d161a543418edb0dfe2c3c14e861518c931ee22483e698cb2eac536893498af4f7c2368c42983b312c60e8c330b8e1c6c389947718821e243b58c57050e30d262bc68b0d063b6c37f872c983b4c8c1998c34956717ac5598aa8874f0e9c25640a58022171c00880a50d161a4c60e4c3b8bd217b41f38cd5089211b4a0a8bba928f17a42f58946880b1014a2949478df644da27dc4d909f50bbe008868b0d26251c1778c89183b2fac24e4bfb8b4e16025f5c5e926112f662e29404976f1a2c3419424928f2edc00881a5128d2ede00885e90bda4dac6724b858bd217b41f343e38bd217b420e83e285df0bbc9a04b1f8e6e))) (q (q (ReplayFast.packedGroup 6 0x1f0c47c80331af60e749ec803702561aec47390f511ba21b45b384fa806f1f0c47c86a1031e222c361805300a200dc01c805500ae1b8c315860721ea18fc3d0891c806700cc01c84bb0a891f0e350818f11161b0c01980390dca129425488c50a8b10dc40c444d802a005c48b86a1006a063c44586c30a8a113447c87bf10fe1f5c46284a90dc91efe350818f11161b0ca3e89090dca1b8c254862b0fca23122a2c18f11160b3c168854510fd113600b818f111600d40298051006600e402a8057089a231425d84370fae11d443f86b904a644ac87a444d802a005c48b87bf212e005448b86a1031e222c3618051006600e402a82fd10fe094c63b8f89089a354a3dfc18f11160e5443f95cb10b1151601980370f85005e9f59319002e014c0964379864a3b5201ac0351142014c00b93eb025900d698c88a080331d7488940158f3e1e6c46e882706f2230c1ca879b10fe094c48e83151182063c0298051006a005401b805500ae2d9ca7388e7025602f400c89110f7e43d40f7912b1c660aac6c840198ec6063c00c80550c1a088c2a248c386f2063c00c805511861e6c48486b30f7e52fc11187170e1e1512461c79b104e23041bc88b90736095c180891d00a60144019803700aa015c35b82f510b20a7434d901b073a4f641bf814f02b223c42d088e70e9e237426c83ca904f063c3cd888a86f31e7c1bc879b12390de6460879b118600cc01b88270072015443f8379203e1a243058a5486f300cc01b882710fe22e4180818f1116094c0298051006a015402b88dd06f20e749ec837f029e140c0e4855706162d9c72d48c391821e6c46188b910b20c040c7888b00a6014402a80570e9223743df8feb12224f64aab812b11cd230e01b88c10f36063c445805300a200e402a8057203e1a2446188c721ea1efc30389110c561b1459d48c7806600dc413887f03de00dc0198d4b006a38c41d98ed9030e2162461c033006e209c460879b10fe407c3449083031e222c12987170e1e006402a835504461efc48481ef1e8e57f4895862b059e0aac37f8623090a371a460c79b114122f60c381811a4122d639f91e690e7004c95a486d918a0f5446e48559c8235540c38ee690331af423a47fb802640d23f2c0370072546a3ebc033006e09741ca92f68f9b042ca7347c3872a0a623dfc6b3006e00e4af8460fab064352226c44d0cfd171e7158e750b6a39e2216c2ed21150f9e13190d5062a42d41108761287643ba1e5c5e521fd0a1e7138d43030a3a3a0c7c2870f32063a157ce292a923a42138cf1b2a1a38a20c7c18f10b1072e357842d2a6209c4a19418f850e1e7c15788a111ba042c1438033006e063c43f82590f42289447c891700a200d401c80570d761af448488c509aa12a41ea8e6c831f0a1c3d0826d11ba0abc450810b00a6014401a803711f20f9c1e58873039606cc0c78e1f1c2e0eac91643e791f2245c02880350066015c46284d50952023468943cb855e0a1c00c803900aa0f2c5ad86b925f50f2e157839b074b0eac84542afa2220a1e1f388dd123a00d41d28287055e140c1e58b671cb9140e01a803310b22d9c1f6cd0d1c3e060c70343cb8362176c81788f8850f0fb41f388dd07520f2c18f8287223a0e6a20ac1351ca10a1e48e83a907960c7c45c82870756245c1cd8033006e09648e0829d12221aec3a6953b12110f2e450830d21010e961f3891d07da22e40a783cb0f46245c35083a507520eac20a837f050f0bfc1434415806600dc128867704aa437c43f8911053a549c340911e874b0abc1d288a1232e21fa1e5c3e7123a2374185805300ae155c1f684150b8e0ea4307850307962d9a307c017002a159c0be45c7806a00cc01b82af1e9635b472d83a5114221fc19282751f4e0ec47c54503806a39da20ac3e7123a2374185805300ae155c800803300721e94ac0858687cf10541f383ed116a538498c85a310da47ec47643e78f361054019803900aa015c28194e10f3a286c2e3860f11860f9c35c90090902123423a460f9076168c47545c780aa015c337890124d21edc4864503882a23fc20a85030e9a18d4874450380aa015ca7085330e6616dc254850312861ddc1ab85c724d24024481866f297e146435c88bc8b8f16a4470450380aa015c315863f24d223f41f388c0882b235c3ce879b1196234c39794e1082a18ac31a9269119d10564a185a9118d0f2e18683ca87db10541f644a18eb2140a20ad4e121aa014c00b8015276206a4ad0817687db237448e90d5029e46d484b887f10b22d9ca7391e3031a062447388f1011a04ac4628873257a06cc47c43e7806e00e435c94bf0c0e1d0c33643e386164b9a1d3c76300260c3422843a585ca538a19bc30d06c60f2a157c013061a568a143c301210107c61dd804f101e497c1f641cf882a578a0b0c167063a484a0a6d29d0fca4eba0a2c05b00be2614829413ba456004c9e9410d953a2602075c27f230902963cd896880d7161c5738580809332040628be080230044064926101862e942448bc2802300440688049156244cc64e4049809201ac345869309464f0c01980490bde00442f4922f01862f3c0358bdb001601345f485f3009602fc393871317be02940758bd1047a0d340328bd5027612845e440eb80160eec2f993c110321f7c3fd925d07b60c7c279904d1791) (ReplayFast.packedGroup 6 0x35325f8c43717df1b4424e44c7848201920dfc135037d130626384c100c91cf639e8741155d2fae6b88e5f030e3c225f4c5f30eb12f9602e806305f92f7605d931480af2a5c5118057159d2f6e0ac90dc97b308bc8424a3da7aa4f5c0be4a3b80c6017c2a7464f8be610343274a39873a291a3acc759147928de55b8a2694633d1c7d183251cad28b62b58176944f49ac837873086230c4410147598eb21e7451847598eb24fac51347598f361e6451d872f147214ac4a189f70c5628dcabb875907d6491cacf8a2c97af41bc1a24bd38b4a2c3a398c30d06ca0d12280c62d2bf90e2e3a791f70c2214043b64167863a059c1c545f78e6217dc3b781e306ae0d025e8ce5f064a3d3a33fc6c30cfd2f0e03091a2977b078c1a246a38d4612a4af547458ce21a6c3a288ea975f0c041e546518ca242a2166c22105992eb63b18761107d2d6e1e183e4874703b41d148b1a78e503a454c4e30b3a21e239fc0d10ee21db439f9188914b17a43a1872a913b1aeca2d42cd8da218a41fb80bb059a09941308127004d0dee385837a913316cc2c04897a6121c0a44ac7990959224e09c93a29123040c1ab8342911f14ccaa1487d847654a204fd3c7013d195e10c86572b2521ee21284d488871b4485183fb2402087c120887909ce110c8c184a3084a036c092806490f348048518241043e0fec3b086d116b6147c094814111d6005425141c5838e071403248778d620234825484785a253022d0c02b005e00c40168e371a0a11b471a417b976605ec1ca8393006200ac017802d10464c0c8268e371a0a38d4236858688af053c848417b88ae0e640bd888f0e762eb4454417b88ae0e640bd8bb1108d05ee0bd8457073200bc0168877029e05640a888790b42217e39d832a8b4300b444c889710be10ec2d0889511261ce48164879805600c40168377209a399c687846d1cc521de015802d0319115e22b879910f9115e22b82550f3222da22bc6af005600bc13d417b91220e643cf817b005600bc01886ad08ae19f413d8879175e21ea0bdc02b005e21dc4528a1702f52246017802d0f3e22445de8baf11622ec444e4bbd913222b45d8c73b176122464488ba511492ebe0158031175d2eee03a8174975b00bc0168bac97671e845d94bb981be0bf25d9c79d12352ec6017802d2b0d2ebe2548452975b547c385832a974b1cecac34b8986c60eda5c2c14f0abd05ee12a827a802b00540bd4615802a18525bac01528152d9e00a92b0937300544dc43d9802a0f625adc0151711298600a8a6096b30054b084b4d802a476a59dc01516990f7600a83dc961f00549764ae7802a454218cc01506312b9600a9044956300548eb4a9d802a2d6252ac0152a25286e00a912c93c30054a7a49d5802a52824c2c015296925d600a949a928f005486344cb802a132a4a2c01521f5247600a92ca862700541894917802a50da488c01525b9243600a9050921300549924903802a2512480c015254923fe00a909a91fb005490644e7802a139a175c01505d523e600a911691e3005487248ed802a403241cc015107123ae00a90a491cf005484e4439802a10e241bc015106d238600a905a804f00540134065802a01921b8c01506e123763c7878d02f1235e14f825f04ba05d243fc6d70d9e088a339c01310fd101601f840484e719cc13948598d962162413c699104d08fe009823e91a7442c00544978102125a467c78f23251e0e09e8782919704f4a0248c7827a2f62462c73323850e3e21b838e918706048984039888600e2460c227282122e62d2961c89cb1394adf48a180264632445c01324f50d060098340868f004c1a3434380260d0a3a4c0130e91067e0cf92ee85d30ba410b82c290ff0c349bd486d80264aa242cc4372ad1210635a94ba904f1a248b44819802644323f2c30b2bc91f5e12c90e0837f08d40df47c387864fe207ec35501fa43aa3dfc74124491cfe09b81350ee11c0e25d914b0936519493b4497802a099ca1a4147828e4dfc24b87550a9d125e0a392708923125c248869c868b004c1a246ab805a033c0ca90d88a8b151418584ad0a4627aa2a2c9d913aa14ac4f045038026413209fc13f27420d2a27ec5f309e62a4227dc02b01821eb21dcc3b907c10db61b6924a89ef519c04e828f278d113602e805b0cd90f3e05d86d922310dce397873916550cde016802b1a0504ee0a3813a85430054ac78450831f0aac1548f728127377c6e982a71bd50216352825305a209da02bcb3f2bfa2cfc46f8255060207bc39f86ab202e09dc964827b22020cac1bf840d046a0614098809280ab007c011817c80a71af412f80970539014600a87292b7e009a01cc2650172021201bc4fd0e0613da01ac263058900ce06380ac802b0cdc00a40298d021a44150401784a20a7200ac01711ba063c00b888b089a22e412b8015122e00a443f82d1006a1efc47c805700aa014c0288d7b073a4f64180837f029e07241cd85028053063c00b888b089a22e412b803506021cec42c802911f20dfc0a7815911e2408446e88e716ce40b2014c017006e21640c7888b002a245c16982d5089a22e412b803506021cec4208029006623141b9837f11e2053cae1902111ba135c4738b67241e45cc27c94e702720f3c83e4037831e005c445844d117200d400a89170e76014c028805500ae)) (q (ReplayFast.packedGroup 6 0x4f1c70c4f8b81f2009a6f8c03f007637c27c4c68d0d2e128a0f8c03f03e13e0639c84f89ccf3ff47cf86df200d375e3c0946c815b0aac06280ad220a0b6a6c9c6930d16127a691cd931a4537163c791dc814f3eec6c48fe31bfa04d403480a69a9f0aa46a74d959b2a375c1928dc49c33386482941d39f02399c0e94ee3946a0b4453c464d882219326efcddf1daa08c47714e6f857e419a6becd7d1cdd3e0e148905900b6080a7c0ce67053a1a4424c4f7d991241327b9cfdd1fca3e4a471d3df11c64ef270bcf311c2e3bc27b6c3192add3dae7b580d1019e3e627b5cef101a63c9a7a5c18118490b1e0748f4a83bb1b64a258cfd03ba0b1a7b3c0d1018637da7b1ce5d1e0e060475b4f5f9c9639fc36f8e749e9f3e3c7ea86df1f953cbe7668e7b03023cb2792d03b230a0e4276bcbbb072d3a36a2783969d0304bc7294e7384864c0c8ba91209c4b1dfc3d24d1da4824f8c68e4d819b023c924fdcd3319ee1b7c4fd8d819ce6061c6c04e0d9dae38420fdc1fb1139332e0168e8094ef22740fd829119951d6634f86a50eb124ce4998758946729dc1688a329b17036c8b14d2ba69e4a3a689c07502f250ac0ba4d0b83ee182a67bcd8b1e5d331e6638cf697532ea40c181811a151dd63ba8e0d1a563a323bac7751a56060c68947758eea38927a5d34500c928ce3ac862d146529de53b862d14e93d262b694a29e830c6c0134f3f80ea0e140ba4d759aea3c3270cc6bd050a1a7245ec8bd1c313cf639c95fa998f033c6634f3b8d7a096c14e4d278d02517a681cd271a05385670a8f069cc306047304f37813a0a5c9e34f1b8516531277ac42309a93b1e12391749a2f4d1c14e42af9a2e0aba708cec71ce60604792418fa6be2ffa049c18f012638447c84eeb87da46149484d759aea061c7324e7d9dca39f471f49338c5a24ca73ec1871aa5392618b81db249538566b781831d6d362e73e81871b1534ce7248eee9a372f5c8bb4ba7974e3c2a536ca6d1a66385245ecd1b117a060c6844d33830e34ca6b9cebb1cc206146b94d2b8302061c6954e6d9cda366a724cd5d030e392276dc6830d2611c276cc6830d2611e2188c31106853b5ea5b86df1a810c46188833e9c230ab47b34e07861a0d0a702d30322ea0d52701c25b1371377612d88369ba70c4c1a14d2f8f321e742a6487f80ba01642a9428d83aa21fa13ec28d04f9348e6e98ddd1e6a08cc7c249fb9c0e3c9231bc6370c8227ea68bcd2f1c22060c68b4d1b917a380a5d4cd23030e38125d3cd73030e3982536c1810306346a278ca6d175613c45d381811751268632086371341063e0c780929d9f4cfc6354d7d830e35f2760c13520f53abe13f828f0d393a663418695053d3a5672c81811d6538b634391ac9a931a0485742938db60a4a6a0cf2f1d9e060473e49ab8f16499ca2095b50b4e05d23bbce2d1a92061474a4293a6a626aa140c28105251dd60c28d408e031dd438087769cdb061c67f4e6b861a0d1214acf371efa0c9471f4283852a0a0a733c6872a69398e93f866c9a9b353470f4e1b9f4a39641928f4886f3386c1bc8ee29c8b39147c083251e7538de35086e09c6704d48664dcd807e00f401d8dcc9a2300b4018802b1a21371e9fa92631b8d34de69b8e329c5f08d41178e2e9c6b23ac24c4dd39bba374a69bc0cf1a6d38ce69b80d301963502682c02d005e00ac6824e178dbe3c9a20cc4192285382621b849c9aab355411882391ebd273e34489ce9c0f3bbc36f8f2e9bd7034420891089a4f033c6934d039a06349a60ec0cf1839377e11782351dad340e0698d029bbb08dc11782351b263d126e9cd931ab1371e2f7872a9b270894989822c9ab308c411c8f3e89f713ec3e092529aab3d041198fbc9a9b3bd41928ed89a9716d47ce4111805a0442662c2391989105663b84149a6f34dc06480d11ab134de69b80cd1dd533f6475904699ef33dc6da80c11a6d33c667e8d4b019a031c6784d4b9a8203046dd4cfd819203440618cfc9a874e844394d27a48648fc6ee4cf78192030c67b4d25884e1552690c985078d340e0628dba999703a40324be984ea2fa2663c0c5019633c23eac36f0f4902a605487c10fa9331620993749987172c0964cc1854e0aac6c940a78556029a65fc0e109a9204e3ae830d06a91f2e35a960687af1aec177c7430c050026097928305de1f2c004881307ad32f620c850f197705042aa4cb98b661e342c08ce6995f1e2c3c685b099571a0c3498474993b00f401d8db29937326c7c1822f1e81326e11882351e7908b664d822d046e08a47b6422d99363d8c1168f84993708ac11c82351ed5029e0de90fd014d323e0a08b74991b08e4aa5436184620d8250dc3151435211e31a884687db34941f6467f84ae19fa645c41d09a918960d382eb058514160be8505004d0936126921e8493037c124424d87e6087c0328625049a0d52644c0130bd61d849324c8784b231fe2f486bb0d390cbe009832e98fb075c1004c7b847200b4098926c98ef04cc09b81391c3931be3468697093931ae349868b093931a600d81270179319e03d80810591319683c894898c7052c2a74c5789b6223e399888e989b16dc39f85ba9877017cae04c2f9c123a240c38d26984f3c4473381811d8130867cb89cc982f3abc70983251d31303e0c281831c412ff668c8d67064a) (q (ReplayFast.packedGroup 6 0x1324698436d9bea16d46df42eb897a12fc25c836d0f4a34c417582f286db12f41db836d0f4911a636c82c88187434406480c319fd07c638887190f1100a65fc80291a9e1f0c02b84410aee1c7438a87a50f1224342ba8487097e11a41db8575090e1204212857709d213aca1f824b03e200e48348621004d11a62349052921b11042ba8577178656b49d0483985120eda3e1cbf90052353cad684410aee15d424388390d7a2f0c9d0436d897e12e41b8405786d61e92014c02906d63712014cbf90052353c1db87a50eae0bcc02b816d0b4a13444dc831919b9015e6a78029076e1e94179901901ce38e43c680570d721b647254057876e353c01487a5133a4cdc746899d05e6406467a805685e7039ca1f82fd0e3e08f41b6402997f2353c3d283b70f861d0c35d82f30f1a425c3ab92c51c7241fc933890d024252745dd81751a4e00a400e941e8f87353c3d283b705e6425c71c843b0d7a1f0c2d285712542048448647c388761e3472584871a2615c423c87c32541392e07c949c9c732f0c43d844125424ec42b84e038db2321a6ebc77d0ef21caa6e6c0e124b137166a787a49b532a5c2918a9a998b004c9324a678272331252dca5b0a66148c5374a5b94ce14ac52d4a918e721cdc39d8a909b4358149804d998d9a52a26afc3630ce5353e6a78bf899eb33d44ca4d57883a105c1e34d4f8992130c37e8d31076d2b1e34e93c7158d34c61b4836700c933ee7ef8fdb0b6a3c4267ac5231f99112e2258b21199f14ac2918b4a99831e3422085a51c062f02658c83f23992fe67e68f070b6a3f225f8cbf11e59193e26984cd00c908ce119864e97e33ff42da900097cf1e34862495f8dda257a5e0c6b7214d2d369de80a128ce01e424f40e989a603a2552cc25188a060c5e04a9d9c96061c6af4a77956e270a507ce6d1b7d270e4e18e2b1a8e061474949dd93ba283c15382ab19e9283e6a78cfa93bb27140c289db93b60a9c1558da093b736a41548e9a938b330471c82a91b31270e4e18e13030634624e1c187030234c24d0c32504ea283a4c7c6b50d3609a44e7847909a6414a4afc6f30d3924f658f8adc90bf2c7c5c54427884e108c37f480d82b6485c25140a7814e3cb2251c6cb0945033e06780c91abd178e11b82351f7d10062008eef01963512200c0cf01923572053ccc7131e029c7cf4383801610342008cce863b0c741c18b4c802f0eac00b45cb8d6a56522dfc65307ad005e3cc879f002d152e2f984ce806f0074ade40178f021dfc00a8521169216fc39c801707260e545b08ab9006e13e41e4870b2a422fe442f401796921ce44d88af10a96005c1cc8a4104aa0dfc38584f909ea040c1e49521144d005e57889b116920e6c5b08ab90d7a063418084cf010e0dfc0f180168b7f161c00a852116922c4c4d88739204a2e04a7d84db15e213e41c98b608a9705645c0814f02a24b1c503454995e2281c1ce8a80865f1a84372401587560052028c6c11405005600a8dd70d161a4c28685e30c2a128a00ac051002a1b6c19785490f4a109ca3693fd00be398a2a4c6db065e00543d2880d0b010fee1fd8bf0887f12b40f28af887cb061c6ab432f8f020142193c579088e2a72116cc491852064c5f341df81ee1602028c051196107661198239045a0d2479a4051875a00542c3858108761d543bf84e30f1a01442a490210b3a371493381d907360cbc0ef8f9d29be05d4a09807b238e127a0ecc7550f1a408493384e31b8a10ec2a585490d7a077c7ce94df02ea11d403d81d883bf167481081a70a1e126a0ecca7707c901461d68050828f172c624405385a22852028c799002a161c6eb85810f1a11943bf875509c63714028951124ce05d403d86bf08a215240a3830d0db600542a49279198e161c2308d1105fe1dfc23286030b0212943c287650a42348c1cd805303c60d24161850f115237340ec81df13b22a3c56295b314bd077e35086e10b7e077c0d989db0c5a27720efc92312be24f4ad9894c83b307644cf86a10dc2133c551862d1549076635087390dc216fc0ec84cf0366270c31689c483b326848838327265d01463aa80150b02138c6eb877f0f1a499c6e284510b0e118421d84650db6152493c816d087e014418981df03b2399e14e839a9baf005481085809b1b1ae4a6b4d5981f2486a695cec9032a3f7265ac4ad03ca276200ac01519631b6c573d3eb0f49005600a87810a1a399a07ec72901f90f661ec9268882b04bc20a436182620d820bdc76502f505fe0d3817e94ab01f47374a2581ba34aa502c0ff1e7d229e7678d928cc708d46ac41f3844e07ca0adc6cb02b507ee33181fa851b08ec14644e58b4e54b221fc43f09c9201e12c8a248e671ccc4534123805e048a1f1c73307c518de3608a04849f004c57341f18f1a295200ac549002a152c09587851bae0eb4005803119d2310c6408c93196208dc09a840d049e004424281f11991093e6408237001600c42f485eb00922f841558197007618dc40341dd9ec209d46c640158eaa152c09581dd08fe122c00a84890a12093a2e5ccb5032a30a2127cdd719ce1dfc96b877f0f0a172c3959075061a093c140839a981330247a58c4483bb14340ee83ad131d0776286879902561dfc2a587550a12143c7c4872b0b9641d40ee80931381263e4c78f2c9f3b1cac9338f3e9c33) (ReplayFast.packedGroup 6 0x18965c585e5154e0c040578b368c43004c83f926b0c565422293c7d51c49071e39d9294814f0dac05340af8e7248e2053c7570a4e049c1868121038e45dc10d8217037e553400980a70ce6398455b83ab144e198403280af0db233f416486990789149e05385268ae742e433488e1084a126a293cb5d15c62a9c1e9cb8f0602555c59b41c78eae029c0df81c72a9a45dc1868aeb03aa2adc1a241c7814e2d745718a79154e2e3c12b873b0bce1d446f99295029e37a426b806b0ae5029e31080a724d2402409086590cb623840e38946814f2d740df836b1c4a029c1e9862b0cb2196c5c986d10dc50f4e0538621037e0dacaa6871f25420e6c890812100d61c4410c81c700ca0fccad540a7837e0dac7128e611726029c3158ae303d329e43618e4f02ae055447b88fb17162cdc42f8aa7291a136493783cd07a6042c11781e905aa1ea47c085270f5d029e31081bf06d61c7c9509121024201ac10f8219156e049cad588eb07e6298403288f901c212144a280a68c43188493486590c4918865ae88ad037e0dac71286d10c4218ac32c865b17261b8e3718a5f14ea415c52b838f0fc3048403246e38d861d6477186e28c43053c3a981bf2b5655347248db70736188499b85810fc122b63a9836b1cc206fc0a78e25172622b431593cb2b56392410f821907e60fdc69c8b72915b29e43618e4f115e22b456e8ac5127a2a1482b84d907a638dc085948d24de3e0411782d50a4e501a730c3990ce5393e12b8b8b291a37cc0f1888a9c934f2cad5821f07ee2b92712c7530e864ada6f9d17906fd189611081210c4934e62ac86d10242019447c81c7071e0edc07c8f8b0b060e6408c807522492ea65d48d389afb35f478f4c2f8e5e1db25ded06f1cd506fe0df854c93e73aec7308f0a837f1e644cf8b5d185e06fc6f9852120922cdc39c84d91c9227cc27c810302160abc7b18aa7010e414c03c8393146a1abc5718e2504aa15dc1b7827b0e522ef24f9c5211c922cdc26c873909f2040c08582af1ec627cc5534e49966e1ce42c0878d0ac6136405a84f90216342c5534e39859e422c7714e2596e613845b98de90ab90cd619a8c429c434db461a4e1d956e0aba69ec10b1f0130be9e281bf8f3206fa5e8cbd11f55303e6178c0f1a7a060468749098e4a1c6c4844d399c3a34e40c28e848aff4e742bf92591dea27ea6c1ca9d1de12a466c18e75030e3c9a2eaca3b0ba927ce14887308bab41242a78b752c1d06fe3c081be8637099c18d81e0837f1e7c0a085d51be627cc0d781bf01b2049c1b58141022e0eac3bf899f1522386e2c08f6293e705048248a3b034e2dd424d41bf8f020dac0df40a7a24a029a47acd771a660aac50741bfa09206fc21181410a9d06fe6f9879f032227cc2c08e1b273a3eec7fe90071f3e39ec79684110dbe00b447a81be9c3728ec6f98141156e323c032841f1f763ff47cf8ff71fe23cbc7968135046a4f224f9ca3b0f3e38945488441028201945ba89f328c6126a568c41f0f1a10eca0e96090ad244a418c4a919be62c3c51d81af02822adc647806508822ddcaa980b72b5627cc41b84d70e52161c35f924b22ca082c0ea834517262a445688add12ce2a8e31681ec95232a445c78e1b0e0e0c0484a8aa29c3753b45ae49098e4e24243234dff85560ab47b44dfd84324f2a6fac235015937ce0d281c71476068c5ac4bfd811a2ff26b1ceb11cae06146b446878d0e15da174c2e900c9198e6b18e4f030a3a9a0ecc66303b23d141178f849bd32dcc0ac8ae29bbb377479b80a29bbb11bc70c468f87220e6a343c78d0d0e1a3c21d94ca9b1f363c7104dc588364eac26341d9846e0762655c00b079232aa6dbd00f24aa1e226d7c1011e913436016802b1a1935366a685b51c3526764ce8af50a662c1a545ca8b0a66148c54c4a8b951614ac54a4d8f9b1e06646ff465f990e0964993465d8cbe197403246458c8a0f4c58f497d92fa36da3e1c7c31b5e3c3a6dec41d22fd36be3e18e8f033236f2037c06f0332142a6d5c19703323a426aac0732712086c0134d4f807e00ec6f94d27a8821a7472480269a271264a30849a9a171d5c6624cff8842131a67ac413081e3ffa645c2a70452456243dccb925211b9e43d81950dcd21ee76181971b5d039e07386fb10f52f0e34486910dfd2f069838b7709361b4427493f7254126762958523160125f674281991ded24363c684411bba2f023e3c0df1d5e027a3e1c7c31d7e064c6f447c3832a065c6d54711994200a67e880290e22357c8268f63133d1c460d4871100524ec4078805928420e5c4cf47118052425c0d480f901e23b5c4cf46bb8d76342a02bc057076d18865628a1f04aa2b148ca8a8e87ff148c4c942eb9fda40142f98f5c83e32624295897c8187038438894668153454c3e340299fa22fe401485b10c4202a425c812111f20baa054c6210dfa1e941d880290b6206b424084871be2039c054927d191621ec55b83ff0e3e07c47b1902909ee34440f892a10e3e06443ab8355114a0d244ad8d551a9a105406146218c422fe21b6c36d1bf11c468c2845c815300a43e18bf1121a1c440d381910f8636240548ab7072d02a679690011bfa04dc064806901511c4607c8710921b03e403a94b1212e05f23e1c1a90b611c460bc9257203d134e2698d308c430edc1b587a50986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc24d863907d61c1426c861916890fde35e816d02d21694220878d0da2418c12d89b915ca15a41fb850508c21262308c14f0c7a1cdc32c87510d8218b430892a307d60f24282465992ce2db453f463d95d22db453e4573875a0c142d983ab0c7618f42d28587133226e438a871d03fe07dc35d94dd113907fe2d283a9060a16cc09081ff034e15cc2ea907e8c7b1694220878d016a0c143688281208226e412d94888c771694220878d016a0c142d995dd0af256b40d786bd0e2a135c39484e9016e07b412d90630d3a1afc890820b03aa0a7423686bb0c73188455c8ab515462aba310c7bf159e2cfc5a28751175d163e9348b2689973bbc75181831ab9130677d8ead1ca510ae7298efb030e35921e7cb49299a2c4a1bdd337072d0c1698c8089815e2d5c04443038d964ef48938b4c85630234585421d8bce1b14b004161804a0ff2044c0af014e05843d187a1011205ae84583ab2031022605380af13aa05ac84b8089148e2aec55a8ab9043a284a044c08916d229c45b58b6514560876350884681131cec270808915062a044448a7f111a47dc350952729a61b0431a89f7060608a41078e370a621f9a044c4e10e760874a768305060602241588b6129ce2d22158c6a129a618d4168883d14450226362872d1766247c52186a104a60b44ae58215297a50cc3728089019a1044218842a843b2e7c51f947d010a572ca5e8b9903c62c4431586b90c0e1b8c5a2416b96aa2e045c18b7d14e61cbc360863524de0b441c58a2f05fe463a0b0c0a7015e05843d187a10e5a1cbc260874f16d1058605380af0f42058484b82b102c2132c538837b145505862cc81c902c202ec1e7949f043a05ac7c583f719f90ac605380af212e0ac4397874f0983166436883150ec20484265862b0ede0d5c1aa8219043e187c09384c11c69132e85884a7824e10be3b095ab27960fdc48e42b18da20ac4541442b8f564a2a158c37503221b0c3b086a114860ac412982d1065e0e84937880b0822572c91191ec87e7078ca9f43d9956e1cc21bdc62b2979093602a92b8842b1a94168825304f108369fb849a83ff4ed44dc8729042907d61f986592b5507b65728836838f1d4c32d8dfc815f4c642c780a7015e1e845788ad715e62b3c29289f712ce539c08587c5150d02be33c80a7049a0f640578b6b16d223a45b28a7111ca2c8439786c10c6a49bc4fb952705a60b5429b8539054e54746bd93a2815f071c48c8a81173e24545a4872d04ae179c3a880af0aa60bfc55c801306c6539c462883d2972040c08383c90c56446c31e863b068a2e6c9d181e303fe548450b92c91481071e10681c7099607b43a781f50a4a539c41e88c513ee4b54085862b07922e648e78ab483eb1a845a28b2d2a4e534c0ac82a706f507b60e386c3123e246c5a58b8317421d14a8c94ab2a72555c18f843308620c1c18487a70fba07d493782a703d9083653f8a832a6629a20e3c257038e1d3c106852529ce20f44fb92d5021618ac58895c9237d08363a7872f0d861a8446d8b4511be2c0c31a952729a654741c586370eda083416a81390602129c9d141c784ae1a8448f891b16962e8458a84d92aae179c3a89433038e0c1c184842f08562aec3d387dd03ea415ca5e8b9d258a290a0facabb223618e45ce81f5258a021452143d987b218823a2cabb170619ee180815916d918862cc95d500aa03e43a2424d839216643e2824d0c422da2126c2cd0cf629c454d830116da053c0ac824d16a919ee36887610cf62aec44f8a971146539ca5c883d020e08e431586492796188c9d1821907e602fc3f0467b859a0c04456837f16da19ec541947b14d122b60a78159049a2e0c42fc7cd16590936090925109d209321e5c72f0e9e0c041e5424d8da21d8492881af0e5213ac05b80b1049a009a3e2c7610b3245dc090821f0432130409388eb14c11c7e105926a87b3166453d84eb09d20f643a2458f8f46029a2a9c30128f5132e4f0801d2c2a1c9438e87150b1e4bac2bd81c90242410c26585e110fe2b442a946c783c64b2233cc7a1014d0f2e270867886431cd434f863f06420f2a33bc255203918865a48b6129ce1cb22afc36b1cc228da23cc4ad03ca297a0add581107e056a1bdc37b2a05029e98c80a683d305642af855d0cfa1c2c1bf40a7933e029c0f4930f014e2d740f4814f08f243745b94479816a2b4c3c789111a1507a63108a350cee2d740538aa70d8e2dcc270871f222a11e40f48b928e3f2dcc27092d288f310dc51a8e39294a44ac0438b8b0d72160459b84790dc70f248b946c7954e2b4c0b789110d8e1e7c5c946c78f1e0c5486a875714f22294a3e8b8a8cd31adc12e904f20760bd41ca8669053d19de0538b5d0cee2dcc8a08b0c8cef05bcaee46698b064fc438846558c7e57f2312c8ed2121188684b80a68a9755f459845278d6a449cafc815a87a71d84110917686cb1b1c3b0865528a2105ca0d40a7814e07a63cf8ad2837f18d493740a78f4a06fc5ae8ae3014e2e3c3a883d3154e2e4c3608620814f06fc05385271716553418683650c562adc40c40a796ba029c0df8ae3154e0c04312854b03d11896571867706fe16946f4454b8e86194c83f41e997262b8c55386a11716189438281e924d2437c31582590f8907a65c58ae3154e0c0453c947d146a2cdc0f4854b22e5) (ReplayFast.packedGroup 6 0x18ac56685cb059e0bb40b4852b10be0f2c50a8a530d5e094c031827882d32bcc18081f682330c1402a809302fa055c22481190db606740b4874f0a561cd40ff88ef11e631320ffc4e123960bfc8b390dc833b5744315819d02d31efc5a54157812601540ab406380c643720abc17d060a16cc2c1854d199e055c1cd87a5075a0eac2168f292b363f7c7cd81691b0a0aac0c18df91d9606ac800417d860a16945878ccf02b716cc2a6839b1f9d055e2d9854d0b0e333c7e64093816a046402a83050b660bd4aeb817d02ae172c315815b012607b60f68abb0e9e14ac61741ed83da0c040ce81f7970648cc27081592026472a0f6caf3033b1d3c29587350ed9056e05a85b30b4a2f9c2a6844b04be24341fb815b050a3f3a0abc3050b6602d40be95d702ae2a6c56b8a710602095c1bf814f02b257745aa4157860a0bd40ce8157154245045444157860a1b2c39d81570a56250c31595d928a1055e0ab8b14833b02d42d98587198105f6365878f04ba41943348395180a0b2c4684157a2822e0a08cc055012f2b341824063830616ea02ac79f00aa0c14031809702ae046454d8b5514562da40be8a7120322b5c180857c8233067408c81ed17b62a1a0f6c11903d21efc567419d8232204486e411982322a820abc39b02ae2a6c5158b6902fa0e94538417da8fa0214a5e83f316c5055e182861902ae0e6c0be952f21b905f6182815702fa0674523821521ba060c6d485ba833b0c140be87bf14d251f404294bd07e62cfa0beca130f7e288a0abc30515422d5408cc7bf1659025e02a830500c616cc2c18157012e04640be914103d22afa0becb81161605f42548d6f28ce3f2208cc5b30b06059c9688d6f02fa406408c417d856228ba04bc30500aa018c0ab80970735055e5aa8a2b16d22c24350808d0952115208cd2d12282286452c8b1305a23e3461d83b502320e5a04bc3a5060a015403181570b66160c1d583ad02d2025c0d5937d266e23d204bc063060a16cc2c18055012d055e2d98583075a055c9be93372249055e2c18097ab360552031c055016a0c142d9878d08821694587839b0f3e055c56b8a9b14560c0412a837f029e57742bc95ad09d613a408d80970ce2018a0abc5a5161e0e6c18285b302ae02ec36c88b92a1e105c0be838f02420ba20bed43d24fa015a0abc5a5161e0e6c18285b302ae018c99b817d17ca067402b417d96a20dac2d980571ce630ec2a782f3248a3f3c6a68a9680c716940be836b08821e342bc87150e52048489081ed00ba018c5f284b90446015c9498b59178107b63ab83c50a9e41fc26384bf292105f636881f5038e0e3c0e282fd00ad055e2d28b0f073615ca056c7430cc2459204bc6d103ea0e3c1b88eeb0e3a1c5463181c50cb61e2202ac79f212e025caeb805501272b5c54d8b550cf629c202ad097060a025c1b5875700aa055c0f683050b66024c0be80ac81270c14aeb81f707560eb4049817d83f605f20fbca5314e6291c0ac84e120260c0439d91ca815b071405641ed82fa07363a1866107ae107c3c4417da46e188454381e9154105b60c08d9a8127413409080650162024c111960d184e52dc1558d9b1b7e06046d64157860a025c44c4055860a16cc0fa81c7038a0154056c057024223e202ac305212e025c0e381f506d616cc1d5858100aa07141368191015a4cdc0ab80b700ea34cc2158d771bea283a0abc12702f902b60e28121023a019404c82ae80ab025caeb8169060a16cc84b8097075616040e381f506d609b4056805502ae0f842df4157860a09b484b80970eae0dac0fa81c70b660eac2c080ad266e58340a786d125fe055c1e78b8082af0c141d581c703ea07140c88121147a02c40ab8dcd11e902b60e285b3032204842a7811d00ca0abc26094b7016232fc11a80ac82d329cc8a08a5882af16cc2c183ab0752326c0568781209215fa056c36d19f602b491a4155a09a0aba04bd097012e2b5c54d879f2bae29c412b8301060a239447485a5088215642d98b690d420dfc0a7815702aa57742bc844902d2135c2748b21106e45cc23081cd16ca50cc1de87b8812f1e7c84b809682d302dc21e40978b4a0c142d981ff012e05a43a18b51034e048402b85d511f2198483f4169860a16940ff809703da15cc35e836b02da05a4220878d016a141426893b50632349c26b91210d7e07da282c57303da05b40b495d70ad214142d2933706d61d5c0b6878d016a16cc09091212c1206741a4877f00ae23e425c8fcf1a9a36a22b9c5a50b66161c7e841ed816a16cc3a983f71c921e04820819d0051025e2d284410f1a02d42d995dd0af256b435e871509ae1ca427584e90236118404b825b0d3a1afc0f6912103ef082c31c41ed84b607dc8ec40978b4a11042bc84e90d7a025c1f683b5053e097c0f640978882025c41b44618d7a1694220878d20c6097c12d81ec83ff169418285b307560eb431d857303fe1d0c0fd81a70242175483f866100ca12fc04c95e083ff0eb41d5863b0ae61d5c1fb8461276a1c540ff4461abae0eb41d5863b0ae60fdc0b681690ad21184282c2ff062e053c3088af116da2a02230c30507560eb431d85692bae16942b983f702da05a41d484410f1a44841058349034e1184282861995721efc5a445058c221c2c31086390d86291a230c6bd016a009479d8d2708ce)) (q (ReplayFast.packedGroup 6 0x68600680f500aa00dc019856729be003485b91a9209a097c1078fa90402068414183e11e9a39747c68d6f1f8e3f2422789a085071ad4ab841a180aa003410790b70066159c8268fa90342537c37986f7050612f41f042838c0e3d3472e8fc71f9a3f4c19284fc84bf015400686b7075a03e446b425ba16e46a44a2420f875a00363d2904d006600342b3820f072e0e6c1078033001a159c365904d0f1a096c24484811afa09b436d8d33085608d466382e30fe21ffc35b80550dee33dca2b8c7b1c964bd4601425b8066003410786b70d960154a28825b0d2a345a12dc6cb0d6e1e34725420f806600343d285670b3a096c107942105960e6c014420f84b61b2c220878d0cb6083a12dc56700160f243e592591b9a4f7c02e8c5518d5083e2b3859d01c31534388400d8f4a413407083ed006601541cd86cb17520abc27883ed088216743c68281290a2f9c12f825b001a12f42c3400d9a0a09b436586db117a08d469b877528a20b8c3f887ef0fee1fac3e0881b001a124c05e82cb050e103c20284b70c7216d41e78d3e801b08d4aef87dd0cd2277410788c1001a02ac6cf8cf3030e3642070c7a500661e343658283097a1324468872501c10a0e49486cb0db600cc220859d209a1e3402a826d0d6e514414183b7050a196c28b85ed091a4fdc3eb95df27120a949aa82dd082a1fc43ff87c5060a0d6c54587448f8b2c6c6099321032a06049b28cb48d0f56243e240e181c212ac86b86868fc31ba414147d79bbe08d4717822f03023a5a3e7cee51c7e060474f47c58e92475228bc5eb0f1a110490e441781e62eea00ac0151a5d0f3e0c28e22829303740a4403380aa05e401983ad082e41341e7420998fa4234104441781ea00ce20b83ab00aa05e401985811c2900ce20b83ab00aa00cc2d88793195e05e48268f6301f6145a3d5c28f01be32bca6584371d5d105e019854d082d12365f98c310302305220bc41700aa05e48268581055d105e02a8033195e05e420b9299209a03ea20bc055006616c420b839b052209b41d487930f221e6c65781790fae413420a80fb0cb61eac21b847d00ba016c02c80bf0f9e0084246917127c21304a5b8e11184e326c6f895770bfa15f43f09159219e0aac4008d9b075e372207dc58106690086096802101f64afa3d5c297195e196c21b94ca882f01540bc84171c35197e9e88972806716a401941558cbe4c0a019c055006642dc8d483ad02f21e940aa904d119614644a280d72bbe10dc2c181ec879f16040f64155806603d606e88ca806701540bc858102aa2b9c2c080f507560ea41cd829119360a1402a81790f361b2c82694b70f560cd46048c272532196ca1c848d08fa234456993d106da36ac01940f58b0201540bc8f630f8a046c08e806100b203d42d487a481eb006c04e86bd00460bd43e585cb097a4d0492d93f90bfa0f3c14d869901e9145e0758582879f1b2c38c871b0a2e4a6470488d083ff0f3c0ff43e59c860f9477446798cf23bb244ccd611c9a061c779485f9cd2061c789484784ba4612416ce591ad6061c78146399a52382c0c38e8a850f18e4143405380a6294a3bbca6d0eed11d6ac884749023061c6c3480b9c823dfc1928f388153367c68e82a901511f9e29d90848fc300c40178f528fbb187c57547c5823a046c02c93fe8f6b0ea41d983968f571eac09a8e808f573bec0988e288edb03844584753a50e11dc47883908ddb1bb406147459df23aac0c08e5085e70bcc72a47358d6a12f4abf8cff0b950f3e15383ce8e633dbc7c382a91bc91c2e16195d327791c1609c81311cb5024e0498fce85074d1c14146e3807619ea35dc78f13dd089e7698edf044e3b5233dc2ab22a90006016802b0002343c677850b1a1119e672381871ab519a63108d348cb70a1414b869c88e711cca6188e329a107b66b781ed1d6d196667a841120050ba625681e51192233417440339c2237c41b682ab006618f62da8e7703023b2a019ce291e5200cc01694c88afb103c2018ff28ae715f42b98ffb081a3f9a31dcdc50c3e113231cc6391a2a060c7074639830e060469646218c42341c0c18e008c43061c0c08d1e8bbf177c791840b1e2d177e20784091e3112ce259857d881e15f220ac41518ee177a30ccc770afd107e20f8f048c2300b40178e3080ab04ac02a45df8afe3be22eacdb50dbe370a2bfc131026a389a2bec40908223fba2b9c40b08263fa212bc40f096620b412b45418ca60bba282cf011d62060472b44c79d6a35b40c28e5a88ab115470f81331e0912e620784091f89118601e803b1b95115609b812f1cb510b674a8f02883f569475a4417a66a0eda1fbcc1918690fce74385b51d690f5e8ac8c8b079f0aac6e543cb9d6639640c28d6a874b091c10043719f522dc472e432f96de259c3a695b6860b177c25642f39dfa061c6b342e9881e1ed2158cd970302369a08fc11d023e046a12bc40f0a8107fe7b28dd883ef3ae472f81851ae103ae06f80eb252107b60c28e5c833b38fc6a981851d3d05f64ce808d24e905a673b8f29030e36120adc16f0c49024e7e585b51e11018e168832e80ab4c64031809300aa0c142d98a9b02b6112c59095f31a79056e18285b30b4a2c3c225815a80c70154049817d060a018c55d8aa102af1d3c08cc52b2195018e1828055012605f40ab811903da) (ReplayFast.packedGroup 6 0xe9634d86910d321a241868cc506a60d141618ac686b72eb424e431d956e00341c9831d06b600341bdc03310e50da6396852b13d10d6e3488689001a004c157879113550c7655b831c85c308d4170910306b50c760068393063a44bc3488689060a0c7c3d286db181e0ea41d58ba9117a08d41b48a550cd20a9c1bd82e10fe21ffc9d48415072f143412f437b891234da1b4c31d0b0200341c9831d225e0eac66388bd07522ea411a87a50db61a4434c8689063e158c662851b04be10541a9906113ba20043f982e0863b387434886990d1200341c98e4a860b0e6400642cb8e3a4f4a15ac3a7050500ce2b18580801b0ad401986950e4e003416f8390856b0c7418282b505950c16006803300aa1e94165830508ce117c014878f25322f1c2ad83ab0752424413488471786017402c95df0a3250643ee80231eda0ff21b2c06100be19b2165c2cb063b00a42a8800c859700a4019800d0f1e015494c83950596156c1d6879b07521e4c3c883ab01860c14826831d00b6016410093a100b601742609091204e273c9e8841506ca17f43374365a96e08d47088d03184e168470686591a821b8c396876b1bf10c76006803300520e548c29090860b0034019839500521d9a165c00d072a00a4019878f00aa4a643d286ed0ab61d9c35a90d30d96574442c9439086e0c7470c842111da016c2d883fb0a2217f43354029801a00cc0149097284500a60198075001a015484b942100b200a43d280f927620a662cf8176805300cc006909729625084a27937d0f1e015494c879b05321ad484b9083203e1bfc0148567033d00a634d805b00ba263c9e88029143617f433584050a3218a214cc387287101be2a2859f0b0100ce8268033001a01bc2a842059a920a647169087040901be1d6806f00661e9415782b58b461602037c79b001a00cc03785508563103c8424283a18616c2037d04d075a00cc15785810066003484886890d960eb41d583a91752156c1ca902104be0a1c20a806f117a08d436d84ad0ed61ddc37b83a50eea34142078d3711f6443a12fc4271975096e9b48c348107020c2b781768067003401987270d2a0e249fe83ad266e089e9958c42833f51a480f4033a7fa00cc113825b001a01543d2825f033e01ec8ab85a30569097e02a91a9001a4bf43d283b3285e4f1480f801904be02043ee8b5101f254940bb425f8032088c5a885192aed096e11383b5044e00cc006825b2032015400683b325fa407c18a808117862d4407c851b02ee0d543438aea84b7015412d822786f600ce1d68032841f3d6c1928e7680674cdc9fe80328413215436f8d3a8133119422d86ba806700cc04c87a507560ea43c9820f044e3604699842b046a00346bb87a500aa0e1c50782c90556082420a803b02d2103c27d8d45032e16d44de420f9a6600346bb87a500aa0e1c2448a0f05920aac104847902d24fac52d42098a42082400a89be841335dc5078197278a3ca2019c033013300341c3878f00aa4cdc9fe80990f3616c41048d81041e089e07c9218841f4ff41d58401266e34cc1d493c501f214642be820e81334cdc00693fd070e1e3c2b783a90f36257c04c842b1b0233dc9e2822702d21dac2da8b471c51089e256876b02d1083e21582351aee1b6c0068055178e283c01d82ab274e11e420a81690cf616d419b420988fa257a04cc6e90de21aea019c5a30f490036826800d076a00cc3c6800d00aa0264104820f02923d8c2cf87931c421eac07594c4841f00cc0068099029208243d2878d05ea531435a8e211b4108260068033013205243c680550ade159ca27828904fe0bd41d882090b3e1e4c3d58c7f0bd64ddc9c789071fa5082617a87a482930fb42b3839681330eac006406f8a9a112c143400d80aa00341078149266a00cc2d187a5041e02649de800d06d20d9c12f80330db60ea47b187cf0aca023c282842d1a0601bc4f982370822082422a82270d66402c30886e3056236e2113cf63011e1b2c37f42098832577a037d3bd1ec6023c2168e210a0a1f3c36d878d0dd21bc4ab2869d278e0824a36841f00de0d34385406f84d62b4c0ed83f30b6a089c0378db881331e9412f800d00661e341658565075202643668c87290d026600680330f1a083c12f82cb0aca0c1404c86cb28a10266019800d041e097c165878d0aca0c1414183a90f9e1adc13683670dd21f845bf829b278e026483683cf00aa4e2421693f307ad0266019878d041e0154006825f059615943f086e9060a0a0c9c483a9085a1f3c136958906ca34c404c84050c52073c1ebd23d01a6141422a84b908c20f5c645822f1e65101630f8bee85070da414143cf8132161a182c6b726e201dc1d48b9512bd0b8e4ed89c5054e0aac0c08db285970ea47b1425f8066168c3d2800d0752083c019856704be50849e882ca84bf00341d480330ace097c165c59d0e21097e107800d06d20d9c12f8033050716743658d2528a1097e3278dcc841f003402a933507520ecc3da912f07d9003601985a3001906861e5819d0dbe35ca006c7a5001a03d40d0800d209a083c12f82830547035c4654283833a0f2c0698663046a343436d8283054600ec38284c7081e19ec6b142a383da015415142839b2e33e40c28da684bf083c0d0800d209a01548a2814b098e198c25281b10dee35cc3b585bd0959))) (q (q (ReplayFast.packedGroup 6 0xe969b28bec820b175c2e98104838302d42f485eb155607020a6c409068504162ed8ab70b8604140a680b504b632b467687a31351041655b814d0e361c9439385e90bde1c4c16f8e210b86191c2c28449020a0b3c917834707624ddc3d18478820b0b7c71083fb016a002c1e4868b0e4e1a0c3898405020a0d0c65686ff1a460fca082c40505be0fec05a800b0d161a0c1a683a50dfe04141f9c9a919c6312c606842118550e9605a868b0d2617a42f593cd06b7106c24c41c1816a17a42f58ac8831f02d400585e900762f7c5ea8905179d05360a68cab0b861a4c39285850af218546c9414d956e0eac2e185b3016a1c6c39287270e260ea416f86470b0a112465687a3029a44fc1a281c1031e01544d493391091063e9de826d060a0fcc05a9389054a063c4d483d7183a32120c7c40500160f240c7848d0966209416d41c1a77a09b489f83050e4e0d1420283f307f616cc00580310f661f641ad819100aa07041eb435b880a0c1400580310f661fc49c482a50926501c16d8e44829b0b7c38d8727029a070e22f823b06a9053620286950e4e0d14182868f04da070c01d800706b62f545e48bcf029a2f2a0e1c3f307f6002c01887b30fb20e940e183d68927002c01887af280e1f2461e8bff1186307a20cc41918f111f60058c530be632a223cc5eb12aa4cc48358956816b1e6405a446f8b923392088c23102211186005803118863b0464942cb868a399a00bc547002d04d61658580825f04bc09a445f80160f2438d87250e4217a42f787131396371a09ac13517e9116e1a0904c88ab08ac1148c7488970e64826442d80224d949ca80ed032a058a210c4f300110f5e393834507ae4cb220fcc5b0b6a3162199c00b07921c6c39287210bd21c4c12283331b8d106600585e9176a314c5f48ca8882f004461880cb1755102600583c90d0617bc12291cc880b004461e80d31861100664f8ca911a62fda182c305168208bc628433186622acc62043fb801610242058cd287e74e3455643d780160f2462743cf802e153a1dfc34500a90e96623936318150e5e9ef88a686f7002c1e4856086b72f2c5e6818117910cc609c813718650c165a08c7485971a4c2f785ed027f05cc48b40eb85060c1419882cb050604fc0d48ab701d63d8a198c13f03520a0c198413f85060c14141800d00262adc09f8e0686632adc1f640eb8dde03aa18ec4ad03ca2aa2182c78d0b02328a075c0df01d62342171c17924ae41da165c28317120032091c27502450ad61b189fc85070eb4000425f84be0b7c55b833484d71a2c341839684bf2adc11340fb835244ba000c25f0256097c0068393000216740bc80fa84bf000412f85a5035203ee55b80fa84bf00041d4800d01e20e6438d87270bd2346a0edc0e51195075e3b18513198900061d6800080cf00f401d8c9d1b9e16d46e84001956e00042d780668003019c00085a50b0100ce7328f0d03023af2000c7a507560c14000803300ce075c1d493bd001a0c341a285cb0d961f2c1df925a83af4ef49be80a30142519c00e87a5017e016402d805d001a0ea487884c10db652dc18f812b061a029c2aa83450c3233ec10182e12b12088c171406780020c14033800d0f16075c3c983a9086e1a7435c830d17ae204a0ebc067060a00cc00680a300b2350a074ccaf0505019e019800100ce161c23785810f4a00343c682b480cf1e94000806701d23024a1c40e9801a00cc1c980a981f22eea033c30500664ef43d2937d01460284a33807900ce16c428c95de80cf01649d085768067019c0198bfb0f4a0ea41d5800d00ce02a42c18033000206b407494390e32048439a91768153075c033803300020eac2b285630f1a1b6c0c8800d117a257c69b81ad175208d418f8cc506a619a44ee82e1026a02a20ebd3fd00cf0c74019c00d0066019c1bd87a480cf00cc87c879b0066000403394390b05019e00680330002158c662851b05061ad42c34033800200341c982af02f215b41d483ab006621cc3d24033855e10ac01981790ade2374006831f12be34dc8a686db1a6635dc50782ab05c100ce9e284148003003418280130d121a64348800109de030c8c2956500ba016c03383310676075c23680330c161cac3c88f7d0f4a19ac5e141d7801a019c1828001230a016434886990d12559406193bd0d36004c238835b27a5019e1828001001a019c34886990d1213bc1c983a9061a4ef41eb871d0749019e18280010d221a64344956501864f1c34d800d002611c403387a50f2233148bb90790786076c01340678d321a24348800109de0c14061869b2aca11c49e38bc30752019c0eb85ff1f05019e735800c80030eac55b83cf05962fec165812b07520b2c182800d07260f3c9fe830d035a00341a281d7117a2ea411a80a70f4a1b6c60781910d221a2418f8cc70002097c143806705860d4c1eb4067846a1b6c13580670a16367c2da87750dee1ddc533876b123d0f3e55b82cb063b06a415742cb8d221a64344800d07260c14009831d09de4ef406191852aca01641e783310676105c165803308da1cac305879100b6017434d87a5178619ac30e8bee85971a6416583f30f224f4a1f9c69b0d221a648ef85b085971a6c34c82cb0aed0f5e34c801300661caa1e7c305063a461402c86910d321a249de84ef001a0e4c009813f2742) (ReplayFast.packedGroup 6 0x1a2c2ab946d0a9a197c21185ad176e1e92004c0090022002c1e486930d06003c76c91ab00624a3c9ab811304220e6465040318012002c1e487cb0099003e037800f156e0024674800b19be004405a8c0709e6038c0188bbf089e335407283b3170e023c4c44031801233a466f800b180e13cc0718133009a02d4205801100624fc49ef90d717c200ec02786fd076632040248b87046e2cac8a0853e809f0044910868b0d061e1a007c00900de0414004804f177e02d400580fb089e003c66a40fb8012337c00584f3009e2efc07d801112de023e0c287831845013e05a85eb0bd2199400493df17c200ec66f8011144a301c099800b244209b420586db0062328478d8291190201245ec8c5c80230024027806f016a002c1e493d1235e00440a0806508463b6c03780b5001246bc0a68ce919ca33540058111011e0d742278397177d04460048111011e3392088c0b5001617a40978978811f01bc09a40118012013c03780b5235e0534674800b079207043e5804f002201bc05a8009235e05346748143026a3392008c009009e01bc05a91af029a33a42f585e9001610349e883c90e361c94390871316862cf45d186331b8e0c7c05a88d90012310c00889890222023a0a6c0b50c61050e2f485eb130504d600480b505063282097c3d51349013e0048cdf0016013c2798105956e301a027c00b001201bc05a85eb0bd2041418e934b1886337c672848119920eec01f81370022103401881c10dfa320411b804f101e20541ed812f09fe14fc31783f0825f0414004806f016a17ac2f4831d19be2c64295825f1311044619c8460820b04140048ce8820b002405a800b079204140078eda820b02d4007806f016a00249a5843f07f617ac2f485ed1886337c66a8011026e04149fb841b219213fc17393cd18da115417441058012002c03780b5095a07946218cdf026e3324082853d1052205c9f4410580de02d425681e50012002c2278bbf05be435c8a08b2280df0024237806e81c702d42f485eb15f501be3d1806e811f002419a9259044d01be55b804d816a17ac2f486650012002c66f8ce9180e13cc0e04009809a002408282f70762243a026c04d00120414389808f028604440379144811f023c0048ca4811f01342f485ef011e0cec2258206811f02d402681050d061a2c0ed800905ee1bfc20383a90662038c20b85810db61a4c39285792072002c0188ced18be325c670818f0ed608ca037c9090b01013602683b500de1a54341808f053e053404780b5001e0892047c009020a02d438d868b0d0604bc04786ff04d5023e02680dd00de002408287250d2a1c9c1d98343268e20c4035406f875a0136037813504b60024047804d0e4e17a40e1914f06864ddc23e895283870ec4047404d816a1a2c349804d06b60b9a037c08f0bd217bc917813500de1c9c1a380b50bd6070ca278e2107624ddc4a9895519b225620e1c1050012023c17a82f6826b0eac047c6950d06076c09a808f053e05360a68418811f04d41db81db0012041438d868b0d06023c991812f0dfe1e543ea408f826a076c05a868b0d2a1a0c14d808f0dfe0b7c71082f0826b076c38d8727026a0ccc0e141358d061a2c0ed810500120bdc37f812f0d2a1c9c14e83a9068a0b2c09a868e85ef02d438d868b04d71e543d24225995604142c341db816a003c088c10501c60dea07dc0b50c2d038e00481050e4a0b7c0354009801203ec07188c681f703ec0048111044a076c37e82f681f7002405a8105044a1a5439385e90bde00341358341245e0fdc1c480fa822304441128009020a17a42f7826b060a48bc1bd43058e4e116a17bc0b505e109ae1d88008822304440828009044a09ac16787270dfa0ec41a1914f26ee11e2097c105095504460828009044a076c08883b1229d044600583c919b609ac05a87270bd217ac1a383b126ee21244a8895912a62554485862f0f6e00440978c0d18c2044464c426b816a1c9c2f485ef001a096c9178346844b0eac00441db801201be05a914680132adc004806f020a02d43458683044a109c939826b03b61bfa135c0b50b7216ac8d44225844a00240378105016a17a42f5866505ee053474c80dd12e616042d387a4844b0eb4037414d8e4e17a42f7814d040d01be11283b7020a0024112806f016a09ac63982f7816a1c9c1a3800d05e326a4654422580124f14082800900de0ea499f8383016a0a0c178826b016a1e944d4845f002a30346428c4b193230ac65b822510a604c435542f1820a02d414180090d161a543938683068a1a3c14e82f109561bfa178c727068a02d43d289a9002a4ce44ab406f816a002408285eb0bd209ac332400980de0bc40048105016a1c9c2c383b3068600342e5840080df00241db810500120bc49fe8e210b0e1a2c341806f0dfe1334269406fa7fa160405a87a51352169c6718c4b185632dc0ca806e85e3002408282f1016a1c9c2f485eb07660d0c0069347021a4ddc4a6895905ee254a178c0b5001e002408293fd1c420bc408642f78f6e2552004c009020a4ff417b84ab0e361a5439383a90722070c165c6950e4e1a0c16542f7816a0a0c086868b0d061bfc4d483ad26ce312a004c1050b02159c2c383ad089202d4141810d001e0fec0058405074a0ea417b830507ae30e49ca842d083e002419284f31921)) (q (ReplayFast.packedGroup 6 0xf243d088c5136502363ce85b300de006c9f785850b86076c00d87a1011a0f2450489e3118a27b20e0c6cd2bcd050e2d98595011102363d1808c804b007c0128445106d023600d808d0b862adc2c281c10285076e3b192da83834fbc0c8856b29be0f840c7c05d1a25052e07c916d25b604b20a1c12f27be270a046c01b079216149f785c30f422d9c046872d00122d24462814316d10236004856b27de02340a1cb5f206102369f783c916ae02345448b1516121f34581408d829e425c135825b011a21dc139845329aa1b7ca7c818e80371e8c00d41339412278c29289ec82271d34045410582a63082045c6c12b6d01be095808880372adc004806f0ae616143d0801b02660c7c08288510e5a214c4bb89870d5a08c44b483a702220c341b1811313220e6420a8345297224d40f1823927460954045827a820b00240998013063e1e8400d85850f3a01bc2b986a1136625ec42d8857131653fc4d3919b0c1224e40f1823112da0e9c1b18255020a265420a92c90c964e8ca5c413380361e744d887a1003616143ce806f0b66170c4d9895b246204cc271876325b6052c0959269125a050c4a595b312d9052e4d98aed135a1b0486d4143801226cc5b3903102e608445768b4f135904ce4c5885710b626cc08289950c961d3c26c852514d60c8c6688deb187d006e03785850b66050c3ce814b0b860024118831f0ae60e9c088830d06c602241d58399068a105400d8d3703c634440998b130cee2902099c8b30265052e3ce87a1028601bc2e180550b0a052c0e081db17d61cb4104805507560e6c07c817500f602d48f7854884130fb4143877707521dac5d441db8b0a01540a581c1062a425c5f583a903b61d8c1aa930315722c4c5fe8a4083b71cb45b48b611692149473c41c1a7be0824113414b80aa281a0a1c5850b66050c4ea812b015d050e004858500de170c3d0879d0296138c3b183a725b604a41f581c12042053c054817500f633c40a183a907560e6c14f826d25b21054688857304be0a3c361832f03b5070600483a70ec62d9c18a9031212e05cc3a48211044a0d5410593030c0e1a2480f83ab1ebe2d1ca938ab502162d120a6ca092a4e280a0a5c5730b0a1e34122814d02960c7c088830d06c60eac20a834503c6006c68881350ad232240e0828f03b734dc09941c1962a2bcc33b8a4282970a6c1cd814b038105360a68399022105361368573053607040ed82a524d20b94054814d1a6e0ea414f825f882a3444350828f058e2264a69825f16890b1e2f19158853f2d1c7af41db8152076c14e829f073a2a1c56b87cd159d0a7e5238a710f9a29a214eca83073a2bca14dca09139227b44f189cd021614946008552848b15cc2c2837516ae2d9c84b820902e6053c0b88d1103b60914152926920320e7c1d483ab1012105469b829a848b425c122429b84d6096c14787b31dfe0b5c54e428f807a549c489425b84b6288a135cb47162a48145214245885e091212fc3e50cf213cc3b58e3c84b728ac3e68a12848b063c1228635162228fcae58a7e848b2a0c58a95cb148508ce5778a08829b20b40a68ba68383070409a423187260c3c3fd8343048a463c8c092fd0d124732113c0a9025d089684b83a906ce407c97e82010d12181a108c31502521d8c1fc891d130a0d541d492fc80370284051801b00b204b209ac3ed0eea1ddc1d58134841b1104aa2420991aa2d9a0edc70d1aea0eac10441c387f224720a6c6df1cf9052e5f5916f1e9d04d636f88bc80df2adc3d0806f025616144ea85b3015e1e74315810480df161403785890f4204d42c284e32042076c20d92d9029904d63d0858500de16241d483ab0296083400484e303b6106ca6f83a7026a0e6c5028319024a070a106c4e3064e04d20edc51f0ebe0d948b641c3810201ec53182c6829716142c4814a83834f7c097414da2ba3c541db414b96ce0e1409ac76306aa18ec96d406f8f4218ac037879d0209044e3968987107a2642037c7a10b861e740898111022616141d483ab072601bca6f85850ad615a43c68c89089a4fdc689413385e62b646c1406f80121e34037812f2532270a037c415063e01bc68882870eea2ea445e8d37081e2b64432886f0a4a218a089c585022615a42b58133026a050e0548bea826b04d41db81712132406461d812c826b40f40b892fd062a009c1e3863b083643bc3b0915c8267044c1d585850ad61e3409a8143073604cc05485490169050e1ca937d14822d840a68b12826b04d42c2856b0c561e340a1839b026602a405a814b073a2b3c579883d15ad050e2c2856b0ad218ac1ca83870286063e0a594bd1486288c41e8a2a829b023468c41358c5604d20a5ca69150620f4538414382e652bc31d821b078e245a09aca0913da20f44f141138b0a044c1f6806fa7be11045bb849f14c613a4348806e822716145b3839b0882044a099c6d9190e096416290c9093104be09786e71d2606646e0412f8dce3c4a089c0090f1a15e438a871d09d6013483993e100c253dc33691990c360a02088c3631c0d04164d9899501fb20f44c540fb801240c2071c00925ad02d642f8d78811f0a3ca62406f8a2e0832027c4bb08e5004638e8010809b1c7407e4049827215fa018cf8b035d00462758974801f3a347b1400b84620e8a004c00900de00440a580b50e36) (q (ReplayFast.packedGroup 6 0x6fc3cc85510052529a0dfcb2d07a229743ce8393072a25fc50e845f16521b0c26982d1165600340df927f164d00a63ce802887a32cb427b83d1165a1e6459591b5151a1cec3ce841a89ef46d44bf8b2d0eb6164c25591c889e30e4c0eb80f1022113be3ae917689a71e6459644cd86e62cac20dc001162e106c4a144c98b66000498c89d7099206cc4bf44c980022ca43c585bd09520bdc57b441b8c5618d42c742a1935a033e2c884428197033c77880cb1a8d09ae0d380f9062a09ac1508011025a016410943c58712106c3be861f0a2a0f1203fc6910d12036c03f414b82962d9a171c2e31259131600b834b82820d2a137c22704dd13062e185d70bb6174c222404f912e013a171c2e3124511362a68bf085c70b8c3ce846e85c71d7497493eb0b461e64492892712561d3c226429b85360b8a25ccd4b1f3103260648fb4896f3f842da8fdc81171b0431a808b25ca1b82259d27f0eba53840fc41d182b20742255c7990019128e09d834284cf3cac4088e78814f029c237421d84a608720b8d02102e605c4220859d0f1a1b2c3598225066a125c13383f507e6362c251449b89c61e343aa88a4892703fc7a0817485df1ae417744918e7e40ca189c013062602321ffc30b07fd12363a0955488fb2aec246847d153e4fac54c908f21b912364e3805512b111f655d90bb12b201544e384ad152a03bc54c875b2b3d11e636c9088859706cc0a88e93075a3ae201cc2cb00710ce603e833888e73b9c6ed81931d4111be200879913f111863cc840088bf1e6436483930019117620781390f610f3e1e7855688b7015420c416188361f7430f816088ab01544d84245a7be09149de40c98b6a3ee2060c0c901823702216c0172c41100625681e500010dfe2e2840084ef1abc13b41d78026286c8c0400180020dfc50f4001966e00045628981085a075c5998797001a1b220ebc1d714be0b444c0842d151e2cdc129947d165e535404294bd15f2078c31586b90c0a516c3878453801a4ba2216c00116ae2b121bfc00128e1075e59b81d70f3210b44c041d7800246d4562400188aa2cdc44a845306fe2a3c3b2875d0f16004c1b181d7068e03c470380011301114e3ae89d928de2ccc1bf8a8f29c2297c1ce866722ee082c146888b103e287a1bfc31f06fe114c4ec437f966e25941808b2302be56cc1bf8a5f04aa2cdc3cc8a1f0f3612b426291c10a962cca197c755065d115609580a688a701544c044518d8206fa226c5232195108e3ce84228897108c3ce8b08888b006c2f0443fab16169ca70875d0d9e07e2211c423087d074612a81d106fd10fe582897113a206cc5848799160e485457a442d801a5382213c1031c0d108e98c8b088843095418091e8883f0e744b644199296101e9718965128224ec2d49319127e101c86e41438b36050a20bc56d0745102e93581d507b110264ca874f1365101e0ac815f124110167cb896d020a2b6a200c5c100350fee983849b0da2589a1fcc5d300350fde8bf88a487e723ac5cb802687e3057c18094ab0cfa47a2031c6c300c5006e2eb801a87cb08d48d3835e813327fc3054009801202620ebc00903ad00a6004802887b700243b640e9801203a2075c00901d50f5e004865a87ab002437643bb801237721d3c0090f8d0e96004887a874700246854397801236821c4c0091bad030e00480c2870b00244af438380122f9a1bdc00919890d96004949c86bb00249f0427d801209f21adc0092ac90a0600482808697002466143478012319204fc009013d0d0600484f68673002424843358012233a199c00906950cc600483a68277002409d432f80121142193c0092a2d0c7600490bc86330024a20430f8012417a182c00925850bde004929685e3002482e42e980125212173c00928710b7e00488a0859700249e342c780124ee214fc009279d0a6e0049266851f00249d9427380124c12137c00920e909ae004902684bf002494c425b80124a6a122c00923d508c6004845c80ff002403f4227801241e2112c0090d390236004872a8037006c04682250f3a15ec4cd42258f3a1e8c3d085c3011a006c2d9898b09b6112442b885b136626c4350822723a22bb44d687330d82549c4fb94d3044a1b82113d1c5132902363ce808c84131a8439c86c129a6549c4fb951d0c6a08a401e853704121b82108c1871a0108260698892829b2d5c02a408d80361e84046857b0f4605345968b8317021a8447988ef089216cc8e98b7d0d8218d44fb952729a61b8429c8224829b006c3d0808d04121e8c22485b323a6084402a887110ea28244f18a0714062c74028814d09b61a844fb94d30dc21ccc112c2290a6e09ba108c7a3042204ac5034211a3a61e8c2e186a1042208c4112824f073204ac1868a03163a28043a685f6844b474c11382248463531c36c8a0322960fac089422782562c74a5e89c0844b04ac4da421182562822104c7a302a6478c10484490b66236c46f8b4b16921a848e98b450d8218d44fb95272a3a534c370840f027208ac137408d80361e842d9857b0f4602240468b2d16aa2e0c5c085250e9e23143e6883d25aa0f24550862b239e2dea046c08d141227b44f18a07107a18fc50086b90f9a55b400989c884131cbc39c8b4a811b054c8f190dd1641006e3ce801b011a16149f78209132a16240ed42099316) (ReplayFast.packedGroup 6 0xed416182a908310f7e0f8854d1f8100e636c803887bb34ac79340e58f460f74072878323790f761b192f0854f37fc6ea82a71bc1096e134802681c700440714101a57a162c220878d0af61ae4975913b255a1c0c25d847709a201d408083df04b60f74a0b826127110c46062823507ed095e02a841681ff0d0c26e831101fe1acc12b443d9c0e105a18bc31719b90fde155915887d30fdc1f44205a5fa08121d2c4c10f490d9697e803680fb1e7c3d18401076a1e7c3d180eb05ea01f41d5800f0dfa32e45f88365273a385203ec07d156e0ed43cf843d08ad01f603e82f5277a513c1da879f087a06ba03ec2fb05ea4614a62807d076a1e7c21e87a30dde0e94237407d956e01f41da82f50f3e10f4a2783b508af0eac5f5407d876a1e7c21e812f0982064417682fb017a01f4365858705e2160221ec37f01d5108648182de883704bc0d782e281234b24048827a882f256c4a693eb129e1e743cd879912ae11f41f186d509422552203ccaf082e16c21e3cf4d1cba3ea40058eb685533dd47c982a91bd90e5e27483c6826f16d409b43398d7a0ce2082c74102090d9637a839684af23741b240df81be095a09fc8e7027d00e618c803880ff1a6403f43f9834e4532084c5d10211014e0298a0087e34c0c0e68348875f272451c8a86868357a44d942b583da30946518be3056a31140c9878d0d321a343c783ab19660b2464182ab136e05644dd42b5875a328a0f6c1ed0682097c9de82b507320eb48268c08868307b49de82b50732015215ac1ed056a328c12f42b5a77a01540d182b506c620e20f6cab703d909fe2d982831b1107b60f683ad055d095e061834104fe08c20f2c5d9228904de09b80d1185a079412b43a1821600021c0d3df277a1af413f82c6865f109425f8064848f091c2ff9444865b0164a10432b85725132194c97d032a065c6d243218506357c00642e782e6124a086c10d0f32267a128c9a700a6266a11bc98b0e9e40fa103c99512c2081c203931905c60cf4ac6898c840f26544b0931905c6081c1c0898c840f25944ca41b989d6009a084c5d900350416084853509f1014e02985590372081c02a810502f21e7c11b800d0b023b3211bc7a300a5081e029879f0372014c20d832f12da256c4d9830107e23cf4171874d081226b42d590aa8373014c197820704ba06e2103c78f05cd06e602987a300a60cbc2f885590b022102029c41b00a60cac84b847080a70cac21e81b900a60c841fc832903de1d9420d84db0be21cf42ac95fd046e10842c083af00aa042c19684f902720d7ca4187fd040e1fe47a891e50741014e0298af083730fe4194843d0656106c89582510cfa094ca558457037110863d08320875f25b42c6947d13610ca6210841b23ca24e2190c41b064226c402a91e5140d0c8620d843d07f20cac26d832f08920c8445b88bb14a62bcc4b686c30c7e042c322926f1c6e3e0416a82d30a66536a190c41b07f210f419089b300aa479450443218c7e0c84afe909714190c86361863f09b61a7c2f8873d29ca49bca468b1f05aa0b4c19086e10e661324a0688010e0e0ebc279876906510ebe7c083af0e01132684b8880887b0cac20d843d08e325b402a91e5139910f6307841a884326d402a893887f3256c02a84cd13910cae20d8421065601540ac89c9060210f2195c421083617c439e832f12b6216c4d8892d0d3e11c419589390d7a13242fa83c903920fe495644c9936218fc3d089b286571a7c18081ef04aa57f445a865525921324195447192b6106c2f28301065e26c434f85590bf21d2c42d858108e21af449c81ef04aa57f445a865525922e94264c6410c86332a238c32f083610dc26d84c9163e0f2423884a5240e38da264c437133e17c4315862d135a48043688623132a4c24a79903288431324266895b084224e2266d1e50835132620d84c907e2256a264c41b09920fc455c44c98992106a21ed501087913260af83f129563fac33e8a470db21d1c12c82e5058a1c1c1058221212a2ad220dc4c9159e0cf420d44c988362a5c19790970f1e262c5118153202e57f41e4862b21ba2c849008b450c5a2d2435a9581072e172a20dc41b13c512de21884330f4d10f626d955e865f10f40ae898b00aa0cbc4f1443d907625ec02a91e513a5108e8b68354883701544c5432f82a652020ddc30d065d06e620c843d149a106c39784b7063e108c525852b0e9e221444185bb0b6e06e40dd8771128608e456f44b78846292c20d843d149a14ac20c8055202a26da211ca530836108c5278a49087a0f8c22fc96708b316a4221443d8f3a294a211c79b14a5106e528879914a50ffe142823083e310041ff81f086730ce421e43d1896e3c4a1b9c4e71aad03260648efc84ef1d8c1bd415d960605749f5842282bb2c0c13b84ff06e600043cc8b01133a1d3c4fb8c2f15fa18ac93f85a32aee057401443738f3a2c0a13bcaff0f362c0a0dfc25504ed00a61b9802912fe06fc596875d061a0d8c8bb8ab7068a1e6414682830f2900a60148ac3037e2cb40008a8d0f360f44a3a8d7b143a132452e43d1965a11640df802915862cb4269839d07a229721b9cb2d0f322cb43cd8b29037e00a45618b2b06e64c644eb93eb0fca153420d8fc1073a297222cd31913ad0f463cd8b2908b213320dfc79d165900a64bf8b57165a))))) (q (q (q (ReplayFast.packedGroup 6 0x567c974800d052625e42c08d8c856b1d740fc42a1956e39aa11bc993046e4c645b54237846e0a842564237856a08dc53742b593d63fac56a8b6b0eba0ad416f9473084220bc98742b58eba16cc22942ad8982545211bc23705422dac3ae91c90506524c00642a18f3a2daa11bc9eb15aa2dac1508597046d0a865b5878b095a06cc1508a2905ee112ca7082830b7a3664254872c85432dac0e8958d16a508dea708b6a846307a4171419383261cb2101d07d0f5a3ebc3fc839e837f09a450d8b3b0e910276239809d037e3a0a0e6d30900ba016c5ad91f9044506fe239809d033236d2048c743012106ee295819306d105962a681f11f6d03b6141810c8063004c315907f13161ce44d887a1021a0dac0768995205a040ca16896d0f1a18ac0b2877b02220eac1d6839912720c342d284410f1a004c350808d068a13a40f18085037e106436e913517ba19c4957803082cb004c118961a81db004c0dd4071936217c406882510da6106484b8559082e112435387370bca25b4180867f2b662db41718071025626544c58ae1079a40b421a80ed0fa6059209dc62d0d4503464d882030f4204341b787650732004c18f885b10ae04444458757061a078c09d948d0c561904321954d0a4207342c085bb0b6e32540688ec082771e34046813b2c064a82101c9b30f4a080c3a682a10811080e4d885f1068226cc1cc86a7061a17da031c01306c608dc6af8399145e0ad4156812b16aa0eb4101879f24d62e04105806316fa1d4484a86c116f6184c31586030c122f7443e40638eae183410c955d00c60854a5e84a5010e18acaf08789191e56aa101cd5f0732266c156812b011216cc5aa823700262e0c3d282830e5e14ac4a1862b21522dec3178b7d0cae1d84a0d9593043e080c65e82ea855b357c1c98adb13360e6451782550d5e05e41d6830d06c62adc1a281e304f6021c15682ae856b0eac6af423793360ab41e4802916ae1ce411b8b830f422dcc5708b55025627d40bc84050366587c75b423780522d5c15683c9118a08dc5aa812b0b2205e42028ecc855b13042c0423793361cbc0148581061613d426b95f30256096c13b421b846e26ca10bcab7016906e63c681b90625024e5fc8567012503561f682e280e74e2410b80d500ca086ca328073025a3554475837307e50aa67e18eb9032a3c22153c50d069508be11a822f1e850a260ca915a84fb003420b416d9b7e36b455b816c84f336ac613425b91ba0ad2125cd591aed092637786f5063109167a38f8704ea35a20fac00d299d024671290a0805f13840179141086212dc3d490cb24921eec296852927da02443d7822f04f1071e36881c703ea0e3c032421d8d620872017c03f0a0d00ae017802b04f6210a118c1410461090e2ad825b072108c63ab835c83ff00442208570831f4fbc1f08dbd031d064e0a282e30642064a0f9c2831abd064e9719427028b1e7450440e78b164094810810907f2083206fc2431c09033601384e71a41031e6fb85b51bf503160ff873081830a9c15440bf8dae422204fc97d06523aa40c98de2813b065c0ca8da281373e4c047cde1032e3bc2025c0cd0096031c0398f6b01363c22025c0cd0096023c3408c490d220b1c15d8dc0811f012c0668c4901be3bc40628dc127be0ffc784404b811e012c77080cd189202746e080c51de208f413e8bb8813b4ef4066408f8dfa3bc40628dc1019a12f49ef404b813a370402582ad1e25012e073809d1b82031477880cd017e08c402582890d51012e11880e7013a37040628ef1019a030479880bf1dba23043f487df00963c742f9945d24ba09b418f82fd04920514891404b9dba23043f6880f0fd21f7c04e8dc1018a3bc40668463011e02fc066841d08c63b7404e8dc1018a3bc4060804b1892027c2418f2113ca0ee41f7409f813e0e9c13683c10be207ca118c09d1b82031437e8ef081cf1b6404e8dc1018a3bc40668c4901bd027604e80c1090a279204ec0cd04160304624848b013a121423f862701ce3bc411883d71e1108c623f84852712203498c8b9f05b20b54505409d8916033403980bf1892027424580cd18921a6c12240e7819a31241c040cd81960eac78440c19892033421282310942128c6a380cb018250fc37d824b01ce0ae415e82b7090a11fcab0847a894708c462480cd094650fc36c80de894708c477880c5277a3702250c4a3019908c611880c11b82351c15dc0c509423bc213ec2bb01bd08c6066827d019601cc9b88f2c813b08c404e44a382123cb213ecc49019a122c23f827d1e1103367938f6b019a351c25080c71e4e03349de8d4689430a2c78440c79ece3c9c0638dc088af142413b43dd956e0f747938ec91cea060417143f789723bc21efc319145a08920e6c77b0f0a128a018c6d901760c6401841a5956e0f7c0d183b5058606940e682a7083201541d6811087bf0eb40d181a503920d4c1a8834d07ee0f7c10b81c51abe115a238c68d2b9d115e12b904d17a220cc1f890f30f490f7e0d281c902560d341a983df043207146af805504ae41345e883f10a9a07c47e743df869a0f7a1fbc34d29c249fc1efc87d13fa095c8268bd0839b073402a8363039a01541d68672839b0eb40e483b307ee04ac1a98d5f04ae413422b8a31069208ec0e281cd07bd115e12b904d260628c21fbc1a3034a) (ReplayFast.packedGroup 6 0x8f46bc8f7310a61bfc2e586b3109a073c7eb844f1fb908f61ba8002846f3b247688ea50dbe214c2e59481109908ae247849514ee06f61eb93bc830307ec1ba803f1d8a3f640de82371e42000c0c0822b1ce2461c826423781ae068c4139090800701040218195000506f601f81fb1d8a0dd40208043062a0e4412e807f0322068c790822b0007000c3e881bc8457060c9de8d7e842715440fdc04701a3069c068412380f603e40d392fd07e6482c02c90190425011e01f878d0882011c9f5902120e2069c55b825f0246036c24281090f0639c40fd8d7e82471e340239021034e097c2208ab727d600fc0918e711a2635fc06b81fb90b6061c7904123808e40840d381fb04561e34091825f156e01ec07c84e327d6125428e850f07e60b7c94981d5088a23ec42d8267152216d489188a283f708ac09180472042069c01e803f1eee14741fa81fb06a908ae0918047204201ec07c81a709c611043c6803d007e0d341998f770662125424283f507e6125c1b2831b051e0a04300900a8247011c1fc9020808f08ac1a9959f06a20d34220878d156e08dc12f823d16a24f7490583f90656018402c826b28c6084c0098155054a0afc0ff83350036011c47d885b04ce16d4548838508ca1352023c0410086011c6a38ef12246048c76e423d8f1a2d9c5bb802b0e2a0d1c4e1423788822adc0d380b717a620dc01581d5077d08ae01e8f71007a00fc7bb84851ef2125433384410f1a2adc11581a7034602c45e995ad1dc200ac1dd8620845700f455b8e3b0f1a013412f85790ae235445a893dd1dc2006c7bd85b5030e267a114c9cd231626d210dd01515c5082eac88396840f06942ee922883f70b9c47f41f39a6e122466341ef8ec2188a0e4c4410639071e35c94d8838b0b8c3cc81b98642199a0acc26104ca06e209dc15905c503f62608e7a81a301ec85940898b6601541988088805700ac10340a581b20ae411e8443273501c68bb83630ce62adc1cc8bbc806300ac103808b02560cc4017c2e3067a266a015c0a5005e00ac3d1821a80570294017802b0f4a00c405289b1005e105c068862b15da01c404595b316de0b8c0a781c90b32106c05b84a681a3029401780fd136501c60528417005e26cc397802b04da10648e089ad04521142017c0a50056022c3d0810d0f3e26c401782e300e2105cad984190db20cf44cd878d061e1104701897b134e04ec8e089ac80e31e7c01580a500630344149402f8f3e1e8401580a509fe00bc06883990062269c3c081fb0cc207140f78710805f00acaeb8419014a1e8404584171af62dbc01781c712f645044cd403181a25562017d5d708321e7c08683010e7635ec5b781c713361384a7689ad00e2269c2df8b25131500ae01580a5117e00ac3d080a5127226cc39781f3083213fc20486db10b6215c045802f15da26b4617876f0d821144a9385310a5e08ac1c582d906024e8a017c0a512721cbc045825500560f4c9349495082e0e6c3158ec7232a13043b7814f06ae41341e3402b814a093c3d282b501160acc12a824f021a0294357802b13620adc3ab802f067a266c105841f083250c44d687510d820a248ca8417006208da144c10d0512262a105c0a501164acc383903f131500be052808b13621abc12a810d05c60aec959837d05fe1c1c1848307029e448410581a5103e1064a189135135a266ca198433005d0aee08682bb133613848a0855d12f60ddca7686b9135a262c592854085771d5c12a878d0b4a071c8c5919505fe105c452840b09d206940dc8ae5016e06ba0e3c5a5029e0ddcaee898b0242555c0e389ac856f0294045824f0566269c4d882bd057626b415b841924d20f4c31595fd082d0adead9839d056e207a15ec9a713620b8c15e89ad05771d4415d42bd934e26c4166841928fa157c20b42bb8a02425415bc71f082d0ad639c80a513150ace0528938849f1e7c052821b84360432052c799049e4c6427f8d2f12ca022c0bc82e30b6613fc2c081f11fbe3b2c0af819522b600a2045c96d049e25b4052896d011625944b1408b85660ad44b5896d0d42022c0ab820681171b542d4845912ce1d3404542b592d625b4220843712c625748a084a9040e18dc22f42b38f3225b2149d2c5134d094ea7388912971093e3ce810c84531d3431a86c11c6e034ca93950b185e547401e8229080604e48ac8bb1109508dea84917683f3549ca69820b059e00d20f9c98b03e60b44361926f0c56114490089ac83e7471410341ef849e161a0f5c5a32159064e2c385748237425c08d8a21023624dc36d81eb032607bc256879d148507be0778a4327d608da0f5c11b2632290a0ebc79d00dd046e0f5826d03de0b440f981f90b6601bc08d81d707560dfc2c885cf01e234cca5b832d2761075e1bf85910b9e3e34078800e82371b6c13681eb03e607e40f782d109823f4426085b300de064c1d683ab01364ef42658f911a660a7407981d7023507e60f5942683af075c04b84f083e707ac4d941ef950607ae3ce81eb03de4b8c006841883df1d740f7927f03f107be3ce81f3083107ae12986c305a21e7425686a50526183493f82b508fa003404281ef03d60854a5e86e52bb618ac32694e9106a082c3de941505650ad61b1808503c60a82149c2b50d860b443ce84ad0d4a0854a5e86e52bb6021c252875d0f3a)) (q (ReplayFast.packedGroup 6 0x1e7401493eb01760432052c0b30f321e743ae80a50052054c2ae84d705be02e2059c093159600a419e80a5814a024c4ef40a5a63202ca014c0a5005204ac059809313be02dc96f8aca816f024c1988a93016e2d24a7095b314c902de049859f169100a60498028814b024c0148093014a02dc3ce8b48816f024c5a48093016e1e644c380b9801a4b8a05bc093061a0d8c059879909de03c41a280b9130d0296052843f0167024c5a440a580aa261c049c0a52632029422a80b716d2024c1cc80d506de02cc39c8427205902de09580a48127029487b80a501262bc44d1930f2b062e02049c0b30a4613fc52086af014a1ce412a902d15c2040c1e489b117b62e041b180931cd641bc0f1901d04f62c4c043818708761ae496640a5816e26c406c80d7014a02dc059833d17020cc40778b6881b3035c05280b7016626c45b081b302a20622052c0a501af02dc50340a5816e035c2788ab9016626c45b081b323ca1efc0c48b8116d2053c05240d7816e2bc206acacd0165029605985b3014a03da05bc0b70f321cb205bd3eb016e035405985b3061616ec0d9802a81ab02cc3b285b325c607ac9f58b57001a265c05dc157132102e614681b8816f1d7405b959f13e102de434886b01661ce49f5879913d21cb40dd914122b61d3c24840b3817202ca027c57b0202013a059c0b316ae26c455c80b716d202ec3e6872c816702dc5b480b31362035c55c87cd01a9035e05980d5016e2da457889b106c60c3418f84d9122a246439c85250e9e30bc12994e709ea1dc41cc8103020e103411c8a41068a4e8c35782550d8d03563d0872c81771e8405940b7817602e405b91e5136102ee05c80b317021644198811f16c203f405940b98f3a02ca05bc0b3016e1e744d840b7816e02cc3ce8a06816f075c059c4010f322e4a058c4c1204902965c88624812f268c2784093861a448404b407d9e12379c0cb8fc280e70ec403984c10b0204ac95d802a80e704ac01592fd00d6137420b909928d60dc2035c167008656ec08b9493230e30ea021c06b0256010a035c7a30756010c03e879b0f3e0ed401580e125761602021c7a30dfa1e7c20083ab00fa0b8c1da806b00860aa45f880930b01010e55b807300861602039c79f07560bd403e83b507621e6c21e8e0701c21d8c06f837080872adc1d5807d05c60bb420c82f505f2161c2b3879b07621bbc1788551083e010c3398c7c80d71e7c2a6850d00fa1e7c20083ab05c60bd417c82fb076a0aa465c939d04920d941d886ef01fe105ca35837101f2050464785810b0e009c21c820a808f104c83e404394620cfc20b4041875a3f440ef806b0e2a1c8c38e8346807f01ac391819104be077c07889c28047008c01f82a90df2036c8418122807f1be406c938900b6425c80f90ad09e231f497989b4807b0f442004023a7120fe41548ab701a9001636d83a4800700f402381fb0006001474e802301763dd401f88ab10c2054c045403f807e04ec433403f807a3dc40ca83ad1dc1008e01f803d000a3ddc24a81fb1d3a000c0238f7500823b840d1802300860e740af8886808300f40028f711eea00fc7bb848f092a07ec74e8003032a01040218045825600aa021c66710e901066388183037a3542011c6671175001601180bb016202dc002887d0242049c0214005869a0a84002400b989230a40c18bc4800b0d3482680230256008c02a80b7016202ec0d1819103f600fc0908127008601cc2428161107e00145ba930b0f4228ea002c0050082002c60b8e1302c63a4a005c00b000a010477e8e5501923ee47d884f3021d002e022800b1eba3d547b08edd1eb216d43b5882a808b01040228e2b1cf239fc3b58e3280e73b147d98e7100163d5a021c219043e10bc03288eb084a2982011c00303f6011c1a6835325d2010c07880231cd603c443a88f3114622ec0af8c168047010c0788353000607ec0ea823b01ae02cc11080232606004c039802b277a270a039c03f027a0d1c3428ccd135e32c2011c0d7017202cc0fd80030086029411d80f106a64ba41a68073027a2524032802302aa374c1a483f103020e940f6802a8303197426181c082ab07ec001834d008602941d6807381e20edc148807281af07ec001804301e24e2403980d718d22522052c0f101b20ae46349389129201ce4e1802a808705542878485092a0d341a98129024a01cc052844325d20d440fd818507e602e443e8aeb00860eb40c040438082010c7d592f31f9e3e3c7a78fd50ed60f920c2c155090a0d341a992e906a207ec94981d503030f7428a850f088a23ec65c80c904e609dc28188a30b8e448c19285b51eb905561a683530252049403980a503f600fc7628fd91f2a35fc0aa801d2526075418b80bd1e423d5c06d819504ea074c42e4155807e0d341a98129024a01cc6bf8fb31fb207ec76280a508864ba400188eb02aa1c54273850901723fd4575907f1ff21dac14e886e82ab00fc1a68fb3199a110c13b904d1ce206140058f5710fa1b640aa400383f64354109878f06ea07ec01e803f039e06047ba8f771d3a3b841158002839f035c0d19599017906060fd821303020eac2478495039e3bc43c78393072a06f4981904d1a8e3b744e182751089073e0fd821303021e3c11581fb0426156c0c083ab0fba123c24284950f1e011c42781bd046e) (ReplayFast.packedGroup 6 0xbc02280510366018c2ac817902a6039e07383ad09563ae2073ce931d0e01b63cc828280c7018c017804500a247945674063808a0cf4028402f8116105c180802b008a0144017806d00c656cc20c80e70f1a408417b814f231624e2073d5a7005501b60178417008a00ac04580512b66039c20c4063882e022c02280512b661064ad0802a805f105c045802b008a014401795b308320cf44cd875b239100be045802b008a16a4017404580aa0112029c33100550146028879d00a5014602980bb00a2179c501870900da27244f1805300c6033c099810280a301b44e489e300a6018c0a28051019e04cc4f6874f09b20c8a028c05100a6162c0318145140608cc3a68113185e0fac29081db0265040e69e82e280a327d40298063028a278c03689c90e5e0144099903705c5014639780530ec6033c2c88051171a280a036c05300c605144f1806d066202ec09989ed09e213644e681050222040c7c041058e9e1364350887110ea004c18f872f07320b8c4da8255185e13e4462877125aa18ac3258649020e0f249d18a010d8e1822036c9e310e20c7c0298063028a02ec2608209140613c41e989cd138201b41d5839902f23e5c75182d1136901b618f88710412280c186805304a6033c4f640638f42014e0d589e30356014c27889cd00c611bc0d58053023e280496289b50d5e1ce427889cd04aa04145018363002621c443a8559066227b426c955715c240b40c08309060e040c5048e6b01c20b8c0f19433203a09ec1de806d0f71047e0d589e308de06ac0828a0300a61edc50480e10c5a52340f183d8820b06ac02984f1139a0414031c23100c504160d5810514021cdc02983d313820d8c186846f066227b44f1902d0206381c73588190732078c837862b136a021408f41058356014c1e989c10ec20d8c186801308de4b144da810513ea1e34198808d13da278c26b85230e723e040818ae11cd60f240f180850245041602984f103564b144da81831399014e0d5887110ea11bc4e48129140606144fa89e300a6136c0b381b90d4242d49008443020a40444e0862b0ca6003433a86e124de282425782d3236648520dcc1ab13c604a4501818513ea11bc029804301c2043c55e8a08830b06ac0948a031152059e23781ab139227b40de82e2825306ac0b389cd037627240c281b92042053c5b78129138106e60d589c90376059c0c289cd06025674114418583562734180818482cf06ec0d589c908de425c18a89b505c6059c50480e10a02278c50087bf093627b20b3c46f035627241718167037a27b20b3c1ab037606e484b89b513921bac0b38a008377179c0d589f503760384504874d13c606ac4e4830b09b60c8a0dec7bf13c506ee0d5846f13ea06e4504836b13921b0439d81bb0c5618b450087432c3614844f184db09ea0f24177931113a626d4aed84a9039506ee0d589c9037206ac39d86c10d4227d4370926f05c606ec81b89e283770b8c23784b1095e06ac504836b13ea21c443a81e9139a425c4da89e30b0252f416b8535040506e60d583e313c506ae36a81c483470bdc46e84051835032e06582f305c2360a07fd0250b3a059c07f858682eb0384006412982520b9436c902118ce05d20c3c587017106164f6848d13c5060e0e882e2830311bc1f1874d0f6e280406b888e82ab09640aa40158db60052014c1c9005102de05b802882e3149c014416782e200a2021c043005103a6074802881d703ac014416587aa00a20b1c3030051057eac2802882af2f0c0144155870600a202bc6db00ad052e2e5802882831b6c61d413b8db64c6a091c6510051047eac9802882371b6c576411783fa00a2087d58900510406940802881ff2de401440fd863a00a207bc859005103be178802881db0ba401440e58db619b2070c79f0051037e366802881b71b2c01440d98d6a00a206bc6b30051035625e8028818f1e6c01440bf8db619ba05dc7a30051025e3cd801480d751e41db4015812e1e643ce8015083201ac98781f480d7025c00a841900d61e643ce875d25d21e3c141800d0026108414d4097a0320eac05f90d501a2168ca59406b8f321e743ae878f09ca025c36b94b3236a55cc02a82571a5e01ac05f8035035642fc81d9213075216049818717064e07c4107816480d70eac1d8806a812f00545ab845a802b00540f58096802b00541d58550812f00541d583b1033e01ae039805500d6137200ad319002a425c1d6879d2352025c2a883ad25fa0ecc3cc879d28f2137c0068201082e1f6c1b84097802a0eb4a5340158eba0054974408187a20aac0638dc0802b4c641528029002a1e6408d82d10f3a02043cc875d072a0a0c07680972b3e24c204bc1570b5224ba00cc3610fc64a7200ad0ad0f321d7406a8191012e017c9d082df0f2602ec55b879d005206e40408367082e005400c80d70476036204bc7990f2603540c880bb156e1e743ae80290372425c04b841701020ea400a80d71c0a03664058379032e365206bc10d0eba567c2c08489246902061db901f0aa243b404080f9053102ee55b879d216e0eb48d4813d0f320ecc9dd92fd0176137c10094a7052a09f206ad31905c6025c3ce875d0f32114a05dd187040902e658781fe812f025c98b40b787260392059c0031a9d0296587814a8127070c096402981262d2405287990e5a))) (q (q (ReplayFast.packedGroup 6 0x13483981411c0a087c04d804105a218244998e3680a71b6402280bb055a1e842c5800509a2408c05c871d09d6001cb1181592376357a022c2ad263202240b78053000d0106a4493f7013204ea01fc179003500de01b800700360eb42a84037956e04441d6801b80a2051c028812f156e097c01b8041007e001c22b800700360abc3ce8030808301fc01b803f088a143c022403781520104003803f088a42443d0930d006d02a6020800700ff121402240418082097c15784f100550106260803f808200fc02885811e5a3b340ca8fe280f7160c12d403f888201042bc84e30f1a014455b8b67007e00aa031c331000d011618a8391006f1a4434d826300fe1262017c1b3074100b69df877f01f5002e1cc8395000f002c1d6800b000e00bc0a780370b9e018c016403780160ecc1da8007008a00dc0bc844116a20fe409e80a922da4fac271907110f20794260820d093e46a41118d491c0a0314003800b022a0ecc5e88a468017002c0228007005e01ec0178045000e05e400580bd0152052203dc8dd00a201f4b11825f01e62faa036c0e101760032005c06d017a002c01780b500da02f4005839b04da00bc022805100f601a6034819704223672034c3ab0136331c6a38dc100d20ea41794069855601a411a82db0fde1f04055407b87f2001a036c0dd075602f4036800b073609b4022800729be05e446e802f00a2159c2b6800d03e634cc3b28d77278a05a41d48103085610540d98235066e039c67b8389092601ec507835f05562cd2073c6df082636042448a0f00760c4206ec0bd001600bc06e85cd0212449206ec045005e001c0bc800b017a03742e484c1224903762c58444817b4cdc003406d800e02ec063814f0059012e3ce806c801701140548007808a014406e800b000e051c0254007805e0114003837f04b6002c022825f005e001c1bf80dd209a0066613801780a236ac0b64007a09a039c017828300160e6c14b828501ba011402887990206001c2d88017017a16040f68018817b121c1ed80678b023022003c0e7005e0a0c005839b052e0a143c68007090e0f6a003c0dd008a0144073800b0f1a097c0178103098a001c00cc27906d9001e073839b00160a2c06e80450f1a097c6818051005e040c0d9809d0752027c11a84c50eca09b4148858708da363c2ef8ccb0076001c00c8db080170374017804500a241341f682af001603b41bf80bd01d60eac1418d030eea22f43b280e1098a0ea409a8287082a2ea42c087790efa08d42b1808d06be040c1a888030366019c19b845c81db002c06e8045025e0142075c02f008a129402890e7020502f600580dd005e0114028878d045a47cc12d400b81ba00bc02280bd0f1a096c8f9800a817b037401780bd209a270a05ec0e707360374017804501d60a0c07081ed0b0e1604244833905ee167405e8059023a04d43bc877d06b903ae06e802f06fe3872073c0dd005e0114028904d1ec60fb428284c101ce06cc08140e780a23a1c61b819904be36e206ec0dd075a3ae4653802f008a01447e18199209a379c12f81f681bb173c02291a9216e2514022802f001a0eb41d980dd01d61e643b283b501ea413402883cb098e067468686631ac6103c09c83af0ee62234ad988ba81bb0eb402290b72352251415188cb008a0ed41618471005e0034073805901ba03b43bc877d020b4e8413740ed805e41340d040eb8a1a081a073c175005d034e07080bb01d5018e3ce84aa807f04bc028825f007e0aba025c25f025d00b60828063005e040c022802d0736034c08983ab00a21e340d98ef100963cb42b583a91dfa3c4c11a839d020e0384076829d111a291c444835922aa14ec2dd40d3875a00b6022810300a200bc03181b3023e0ed4091802f008a014408181b300c6047c08a91a9076a00dc0828f8f1cbe04a401683b31f5608d40d98fc3073a041c16e87f501ce439c2dd80d308b90416031802f0206011402881b3020a00dc085811f076604541da91a902463e3c7d58e5f046a00b40988129020e039c87385bb01a60ac2094c26d2846080497941238366047c1d9800d0ace03847d481071f19047e78485671e0d042e1d6802f008a014408181b300c604141d5810b073609b43c6811300963cb41d4856b1dfa3c4c11a810701c203b414e83af06b222dc45d87e70435041ea138765020d044e017804500a2040c0d980630756042c00685670eca03841d481071df5042e1d68eef0ace3bc2082c02f0206011402881b302160eac08283ad1d050416017804500a2040c0d9810502260032083c2350366041a089c76503660ea41d680e11d0a08d4083410b805e040c022805103663a1c75c83b5001a3a7c02881b31d0e0ecc75382350eca0384083c5bd01a612bc0c48ccb01cf00ec0cd4063805e040c022806302f2041c56d80510366039a083c045005e040c0bc810700a206cc75883ad1d11041e0228051073a040c01781790366018c0738aa114e60c0408380e10b7a462c2548a2f16160bdc0d183ad1821041e081804500a200bc0bc800d059504161d68e92820710043cc806316e601140178aa700a22b8c0a88301231628d48d0839d14f247041728b8f02aa040c35e80010216133c0c681e3010e201a081c1030ea209643c684410db2380c162952b1715040ead38b5c80c7040c23080628207) (ReplayFast.packedGroup 6 0xa409284e7012647e200dc14d0029003e0168009001e006c03e4011802243b402183b6801f0644278800f0109006e004901f0d12420c00181910f1e0c14016800f012e015c278802b0322008a004c05f156e006c00a800f00420a0c0168009001e00b484b801b0042025ca13802f156e00541418387002a036c0778587224900be00a828302c5008600d814f00be014400a8393212e003c00180e10042021c0c5818d036600bc50882151489008684b839310464c0c3c7805f098a2adc00d80f906d61d5c3b28387002a003c1d58315005a000c04b802107121df412083c50062013c8928047009a15a430d9208809f240c28985b0808f34dc682841500a2023c54882f304ce02cc11790c080631d5c13580d08043425c1c9882326061e3c02f84c5156e006c07c80e106d61d5c0288015001e0eac0168003006227ec3ed85870b0211240b9804722c610bc02d8059004213fc03940478756023c54886df03ba01a2018c00f0756425c1c9882326060dac3c78757062a017c26292a1114a0764070875900a200540018ab71a0a006c1c3802d094a362c66380310d021afc0239125011e161c37084a500a2418c0274047956e10543b280150fb60224240842b19ee37c402340318f1e229455b80f9002a01348928d3319ee120401891f9146501362c3846507bd00c600a80510366467200dc05f00a2005400783ab07260c5484b802d00061e3c2ad909100361a24348800d10460dac0708ab7054e02440188e1d117a1604026838900a61ddc252848123f2013e8738a328063017c0288015001e000c84882690ab60e4c016801b001a1e3c55b82a706d6105434488230122425c98180e10eae1d9434883ab062a021c9c480a101863c94681809d013e1f0c2d08059039a08d41af8105100a1df440e91b1227200ec01881b3032a150c901889a806317546dd402d834a0eb480f82690d36420c2a8831525fa0ecc007878f09e200548d480f9027a45b49059257084623f427389e7130a03340f791f90bfa00340df95750149003e016804f001e00dc02083ad033d00b6007804f006e010407c84f1005a00c40bb402d801e00b202fc39300d9013e2d9809700de0052016c01500aa00dc02083ad09823564826912480533e841db4011a1da0044905400f805213c43d090970b9a02ec26085cf002a1644016804f209a43b400783b6809f425c01684f107560ea40278015209a03e4905808300c2017c02c942108ee27ec35c80be809f00542788051212e000c04b937d209a482c4fd806100be016407291630ec2283c47a8e05032e2b04506402d802a1e3c84886890d2200b41ad8e1c805b4244344801500061d4c9c48016805302ec04b8143009d00460a083b68007000c86a807f203100266ac85812249000e80c816b21aa0c548da878f00220eac014808b075a0e2482680030fb6018c23c400380521e3c0b5801101161d5c18a88a5236a40641d68263209a0dac86a802d071201041d5909710464c0c0ec87650882005405c858702f601ac9de82c1044a002423585731a6e000c04c406b80d6406204cce17220e0bca045c0290082025ca134029808200548da80e1005203640068186806301d40184089850e1f6c0b44085801a005203fc3ab01a211e2039c2671c2e04dc548406d80aa0052035c3ab08f1018e00a825f091227ea029c3890269013639484eb09d215a41214031802a2adc5f5402b80da005600a80c700c600c403589ad00a600ac84b804d00e6005408b825080e700540218013061a0e4c05b92fd1562043c436404d821a26cc4cd899508120462015c0631336022c026802a80d700c44d9806b134e014c08687b7131501ae00a80bb00d601cc003801501ae018c4cd807f083203f41318429062a2e141c8407f8062018c2c0893913661d344cd801500861b1410e897b029644f407b4073802a035c01889b30e9a018c4cd80130176043462b898a809b0cf4026406ba12e001c9628031212e001c30689a71672079c4454063802a0384035804113660054021898b0b0e0c2c06c843b029618ac03984e300c64b0419a80fe80e726cc2048c2e80d7409400a804310b6215c015899502b6014401889b308121cbc029810d0a5630bc31587710b7616dc0d881b5036e12942088c8d02ae208422680e901ae12d44d394971315014e00a80ba8063038400ac031002a4fac01540318062013e029802b009e0e4c987807306c601ac7034053825600c6027803109e2022a018c04f06ea00c2027c007212e013c20c86c3082e001c00a893928fa0b44a5e8085134e18ac0f180530f4254f408695db12f5014e0278419082e001c00a8939042a021ca5e947d134e0014a13811b0082033c4cd89952282071c4bd404f809e1a84003801513661b640fc8052809f001c027908b075601ca027c007002a098c027899b00fe053c1c683150d1d01fe00a91e31315013e00380151272013c029c3e71359013e0038015082e14044d3874301c501360958050808b00dc0158bbb224901063ce804501760ab43d0858b000a13448118729008251e41d983ad06ca0d0c09f80068083162c2208045009e02ec3d0800509a20ab4811818f00a602c455b8041088a0fec43f9162808313ac38e871509a2014422084a51b9a362c892802b083243b4096909702e6125c26f89170d86)) (q (ReplayFast.packedGroup 5 0x158c70e4011874610dc2768757003d003e02a830d00be04ac05785b3050606a409381ad02421d5c890800107560eb4005800f086e006c829805d00b612fc00e83a30022007e1e18581120201c200ec47118de05849d6842f07f9006e2d9801f00222adc033401189da0e8a007c757061a1e341d18071047e102c27480ad004e0254032400180be04ac05785b300aa0c341d583ad0016003c0088127003644843ab8587004206a401194670146028402e805b003e007403c8077004a1e3455b904907d2384431e8271000100962c3846904461b4424e84ed02c20e8c6758c830dbe335a011c5871c39008609580af0b6601542c38021081626e2010c12b015e16cc02a85870042339c1d14021835e04ac126401b80be04ac05785b3001e0a0c97194268023015400d843f284e102c0d68020801f017c09580af0b66015418683ad01c2004414193df0036003c0d381270326009434d8447004e078419d89c2801f16cc0d3812706a6064c223800e8043161c4dc401b8b0605fc0f64011875a0a0c09081af001604ac0c880a7002204ac2a64011a6fa0d3c2c3816902fa09fa007c78d061a004c04684e9020201c2006c00700aa000c028400981920024005801500aa0c7c1708081277a005455b81a71385002655b804880030004254815c8007064400180970f1e425c18a84f1001215448488037002a1a44008800d07561d94411836b01c213141d68ab7009e4c0c0078c0f082a0e242c3825f018611b42d0809d013e00cc2b987730dbe00ec6f740118012064401b837f0006003c0c885cf006d003e00a8ab7184d002600783ad032213c407c8009002a000c80f9257008200347e1400f8322003c00880411ab1004655b8015000613046bb400f8322003c00484f1212e000ca588015001a085a007c0110b02003c004819109e200540068011212e000c00d920b00b2508410b401b8ad6049407d801b0802161c3a483d10d7211d200dd42100ba0f3c01e400f801206442788015001a2adc00780030e1a4e2403e4011801206442788003002a00347f1400f801206440019019002a2adc141800f0172092a007d0190756098c07c80970f1e161c00782c9006a0f7c06883530d721d24135400fa84e037a004c00901f2064400187a1075a2adc00781770756425c0708011284252c402c920b01f61df42ce8f72802300541d680031aee159c05a400f802a05cc03a85811aed002684b819109e2208c981836b062a000c04b878f22ae4bf480f908304d241345188011076a508c1228a1280071e3c001802d212e0c5400492fd0aa2407c841826900360144007882300231d5c1b580f90022) (q (ReplayFast.packedGroup 4 0x9dc0928519085a1a14346869700f60904197849d277a1604a6b40118012002c1d683a900020144001804b000a001c1869177001e0a0c009878d06620414046829f156e101c1ec855f081601642b1961b055e389482c85fb00722baa007c007061a004c1bf859101e200443c6808d1b5e003a008c179001f0abc61393bd002d00163ab8005001e05e40f68179156e0062007c04105050026000805100060eb401f80410012003c3ae8757284d003e00080090ec2014400183ad007e001c19883ab0752002c0b8803726fa001c01f8331006e0c7c55b93bf07f20d4c20a80c1019500260288003000e0eb401f8331006e2374009837b044e2adc2b480448003017c09580af001e32e4008800f00be04ac05785b300aa0004259942680030eb4007812b00be02bc2d980110a9a00245f88001001605940af4009875204ac02f80af0b6600442a6800f000201541d583ad0016160421f942700364ef42338d030011006e06a83ab07520eb469b800980120fda008c00f0002017c09580af0b66015400883a3061a049c09087572242004c02f83a9075a002c1ec8071047e102c05686b908720f3cb0d8091048e251c4808569049900460958cb9015d003e000805f025602bc2d98055075a0a0c09081270352003c008878d0b022a92008c3a30022) (ReplayFast.packedGroup 1 0xa800d1abe0eb400480d30012012c00080510006001c00983a9075a002c0029177001e0a0c00885b10a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31234 : (runProg 6 (evenMask 217) (s31234,get4 s31234 0) p31234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h63 h64 h75 h78 h91 h95 h96 h103 h106 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R (R Z7843 u46 46) u47 47),(R u1 Z4 1)⟩,⟨Z911,(R Z5046 u63 63),Z911,Z911⟩,⟨(R u4 Z1822 4),Z6149,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2604,Z7055,Z2604,Z2604⟩⟩,⟨⟨(R u65 Z218 65),(R Z4187 u63 63),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1107,(R Z5309 u63 63),Z1107,Z1107⟩,⟨(R u103 Z2008 103),(R Z6478 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2737 117),Z7294,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4678,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5669 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R Z6728 u47 47),Z2191,Z2191⟩,⟨(R u57 Z2914 57),(R (R Z7444 u30 30) u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z653,(R (R Z4861 u78 78) u106 106),Z653,Z653⟩,⟨(R (R Z1473 u61 61) u157 157),(R Z5834 u63 63),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6870 u46 46),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3095 128),Z7637,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R Z5154 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1860 68),Z6274,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,(R Z7073 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),(R Z4310 u63 63),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1127,(R Z5396 u63 63),Z1127,Z1127⟩,⟨(R u103 Z2028 103),(R (R Z6554 u30 30) u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7334 u95 95),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),(R Z4734 u78 78),(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1290,(R (R Z5760 u63 63) u106 106),Z1290,Z1290⟩,⟨Z2242,Z6767,Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z7471 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z735,(R Z4889 u78 78),Z735,Z735⟩,⟨(R (R (R Z1576 u27 27) u32 32) u63 63),(R Z5867 u63 63),(R (R (R Z1576 u27 27) u32 32) u63 63),(R (R (R Z1576 u27 27) u32 32) u63 63)⟩,⟨Z2440,Z6919,Z2440,Z2440⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7683 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3971 u63 63),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R Z5189 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6330,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2678,(R Z7109 u95 95),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1174,(R Z5542 u106 106),Z1174,Z1174⟩,⟨(R u103 Z2061 103),(R Z6618 u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2807 53),(R (R Z7366 u46 46) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R Z4776 u78 78),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨Z1336,(R Z5779 u106 106),Z1336,Z1336⟩,⟨Z2267,Z6787,Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R Z7518 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4936 u63 63),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),(R Z6016 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R Z6943 u47 47),Z2481,Z2481⟩,⟨Z3382,(R (R Z7736 u30 30) u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4067,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z5271 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,⟨Z2706,(R Z7135 u30 30),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z373 68),Z4602,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z5569,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z6678 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2880 u64 64) u184 184),(R Z7420 u47 47),(R (R Z2880 u64 64) u184 184),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨Z619,(R Z4817 u78 78),Z619,Z619⟩,⟨(R Z1420 u32 32),Z5804,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6827,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7564 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z859,(R Z5018 u106 106),Z859,Z859⟩,⟨(R Z1760 u106 106),(R Z6086 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2502,(R Z6979 u47 47),Z2502,Z2502⟩,⟨Z3491,(R (R Z7788 u47 47) u95 95),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,(R Z5055 u63 63),Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z6156 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R Z7059 u95 95),Z2610,Z2610⟩⟩,⟨⟨Z236,(R Z4249 u63 63),Z236,Z236⟩,⟨Z1114,(R Z5362 u63 63),Z1114,Z1114⟩,⟨(R u103 Z2012 103),(R Z6498 u95 95),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2741 117),(R Z7298 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z456,(R Z4690 u63 63),Z456,Z456⟩,⟨(R u57 Z1254 57),(R Z5679 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u75 Z2219 75),Z6736,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u57 Z2926 57),(R (R Z7450 u30 30) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4865 u78 78) u106 106),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u95 95),Z5840,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2428,(R (R Z6878 u46 46) u47 47),Z2428,Z2428⟩,⟨Z3102,(R Z7644 u30 30),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R u4 Z976 4),Z5162,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z6284 u47 47),Z1871,Z1871⟩,⟨Z2665,(R Z7078 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z303 u39 39),(R Z4381 u106 106),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1135,Z5403,Z1135,Z1135⟩,⟨Z2044,(R Z6562 u30 30),Z2044,Z2044⟩,⟨(R u53 Z2759 53),(R Z7344 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),(R Z4744 u78 78),(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨(R (R Z1311 u30 30) u154 154),(R Z5764 u106 106),(R (R Z1311 u30 30) u154 154),(R (R Z1311 u30 30) u154 154)⟩,⟨Z2247,Z6772,Z2247,Z2247⟩,⟨(R u121 Z2944 121),(R Z7479 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u75 Z744 75),(R Z4894 u78 78),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5966,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u103 Z2444 103),(R Z6923 u95 95),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3319,(R (R Z7693 u30 30) u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3987 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5225 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z6340 u47 47),Z1924,Z1924⟩,⟨Z2683,(R Z7114 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),(R Z4561 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1179 u95 95),(R Z5546 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u103 Z2066 103),(R Z6638 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2834 117),(R Z7385 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4781 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R (R Z5785 u63 63) u106 106),Z1340,Z1340⟩,⟨Z2276,Z6791,Z2276,Z2276⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7525 u30 30),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4951 u63 63),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u128 Z2486 128),(R Z6955 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3413,(R (R Z7755 u30 30) u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4105,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R (R Z5276 u63 63) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨Z2715,(R (R Z7142 u47 47) u95 95),Z2715,Z2715⟩⟩,⟨⟨Z384,(R Z4619 u63 63),Z384,Z384⟩,⟨(R u96 Z1213 96),(R Z5576 u63 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),(R Z6694 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2890 128),Z7426,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z638,(R Z4822 u78 78),Z638,Z638⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5813 u63 63),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2328,(R (R Z6839 u30 30) u95 95),Z2328,Z2328⟩,⟨Z3062,(R Z7575 u47 47),Z3062,Z3062⟩⟩,⟨⟨Z873,Z5025,Z873,Z873⟩,⟨(R Z1764 u106 106),Z6094,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7004 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z5081,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),Z6236,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2634 u179 179),(R Z7064 u46 46),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z250,Z4265,Z250,Z250⟩,⟨Z1119,(R Z5376 u106 106),Z1119,Z1119⟩,⟨(R u103 Z2018 103),Z6514,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2745 117),(R Z7303 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z466,(R Z4706 u63 63),Z466,Z466⟩,⟨(R u121 Z1270 121),(R Z5701 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z6740,Z2226,Z2226⟩,⟨(R u121 Z2931 121),(R (R Z7457 u46 46) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z705,(R Z4872 u78 78),Z705,Z705⟩,⟨(R Z1499 u95 95),Z5847,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u103 Z2432 103),Z6887,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3243 128),(R (R Z7656 u46 46) u95 95),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5172,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6302,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2669,(R Z7085 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R u103 Z316 103),Z4405,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1151 u151 151),Z5408,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z2050,(R (R Z6586 u46 46) u95 95),Z2050,Z2050⟩,⟨(R u53 Z2763 53),(R (R Z7353 u30 30) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4760 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1320,(R Z5769 u106 106),Z1320,Z1320⟩,⟨Z2252,(R Z6776 u47 47),Z2252,Z2252⟩,⟨(R u57 Z2948 57),(R Z7486 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R (R Z4900 u63 63) u78 78),Z758,Z758⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5982,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2450,Z6932,Z2450,Z2450⟩,⟨Z3352,(R Z7709 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4033 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,Z5232,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u166 166),Z6358,(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨Z2693,Z7123,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z352 4),(R Z4573 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,Z5552,Z1186,Z1186⟩,⟨Z2071,Z6653,Z2071,Z2071⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7395 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z602,(R Z4792 u78 78),Z602,Z602⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5791,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2291 u106 106),(R Z6815 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z7535 u46 46) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4993,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z6050,Z1724,Z1724⟩,⟨Z2491,Z6966,Z2491,Z2491⟩,⟨Z3441,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4117 u63 63),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1079,(R Z5284 u63 63),Z1079,Z1079⟩,⟨Z1971,(R Z6440 u47 47),Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z7155 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4646 u63 63),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1221,(R Z5583 u63 63),Z1221,Z1221⟩,⟨Z2140,Z6716,Z2140,Z2140⟩,⟨(R u128 Z2896 128),(R Z7431 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z644,(R Z4840 u78 78),Z644,Z644⟩,⟨(R u96 Z1438 96),Z5820,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2342,(R (R Z6845 u30 30) u47 47),Z2342,Z2342⟩,⟨(R (R Z3075 u64 64) u188 188),(R (R Z7594 u30 30) u47 47),(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨Z885,Z5032,Z885,Z885⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨Z2560,(R Z7018 u46 46),Z2560,Z2560⟩,⟨Z3547,(R (R Z7812 u46 46) u47 47),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z952 91),(R Z5137 u63 63),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1853 68),(R Z6254 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2639 u179 179),Z7069,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨Z270,Z4285,Z270,Z270⟩,⟨Z1123,Z5387,Z1123,Z1123⟩,⟨(R u103 Z2024 103),Z6526,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2750 117),(R Z7317 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4719 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5755 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u75 Z2233 75),(R Z6745 u47 47),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z2935 121),Z7463,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z719,(R Z4880 u78 78),Z719,Z719⟩,⟨(R u96 Z1537 96),(R Z5856 u63 63),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2436 103),(R Z6892 u95 95),(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7675 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5179,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z6314 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,(R Z7098 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z323 103),(R Z4418 u63 63),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1161,(R Z5414 u63 63),Z1161,Z1161⟩,⟨(R u103 Z2057 103),Z6602,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2785 117),(R (R Z7359 u30 30) u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4767 u63 63) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,(R Z5774 u106 106),Z1328,Z1328⟩,⟨Z2258,Z6782,Z2258,Z2258⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7503 u95 95),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z771,(R Z4927 u106 106),Z771,Z771⟩,⟨Z1659,Z6002,Z1659,Z1659⟩,⟨(R (R (R Z2476 u46 46) u47 47) u176 176),(R Z6936 u30 30),(R (R (R Z2476 u46 46) u47 47) u176 176),(R (R (R Z2476 u46 46) u47 47) u176 176)⟩,⟨Z3359,(R Z7724 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4046 u63 63) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z5257 u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1950 u46 46) u166 166),Z6378,(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨Z2700,(R Z7131 u30 30),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z366 68),(R Z4579 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1198,Z5559,Z1198,Z1198⟩,⟨(R u57 Z2086 57),(R Z6662 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7401 u30 30),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z609,(R Z4796 u78 78),Z609,Z609⟩,⟨Z1410,Z5798,Z1410,Z1410⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,⟨(R u121 Z3036 121),(R Z7554 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5014 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6070,Z1735,Z1735⟩,⟨Z2495,(R Z6972 u30 30),Z2495,Z2495⟩,⟨Z3471,(R (R Z7779 u47 47) u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4161,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1100 u30 30) u150 150),(R Z5297 u63 63),(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨Z1975,(R Z6454 u30 30),Z1975,Z1975⟩,⟨(R u53 Z2731 53),(R Z7164 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4670 u63 63),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u96 Z1226 96),(R Z5665 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2159 u46 46) u170 170),(R Z6721 u30 30),(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨(R u128 Z2903 128),Z7439,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4846 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5825,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2347,(R (R Z6853 u47 47) u95 95),Z2347,Z2347⟩,⟨(R u128 Z3083 128),(R Z7620 u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z899,(R Z5041 u63 63),Z899,Z899⟩,⟨Z1805,(R Z6134 u95 95),Z1805,Z1805⟩,⟨(R Z2585 u178 178),(R Z7027 u46 46),(R Z2585 u178 178),(R Z2585 u178 178)⟩,⟨Z3555,(R Z7830 u47 47),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R Z7844 u46 46),(R u1 Z8 1)⟩,⟨Z913,(R Z5050 u63 63),Z913,Z913⟩,⟨(R u4 Z1825 4),Z6150,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z7056,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z219 65),Z4197,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,(R Z5311 u63 63),Z1108,Z1108⟩,⟨(R u103 Z2009 103),(R Z6480 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z440,Z4679,Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5671 u63 63) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2210 u47 47) u171 171),Z6733,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨(R u57 Z2917 57),(R Z7447 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z654,(R (R Z4862 u78 78) u106 106),Z654,Z654⟩,⟨Z1478,(R Z5836 u63 63),Z1478,Z1478⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6871 u47 47),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u128 Z3096 128),(R Z7639 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u67 67),(R (R Z5156 u63 63) u106 106),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u68 Z1862 68),(R Z6278 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z7075,Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),(R Z4311 u63 63),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1128,Z5397,Z1128,Z1128⟩,⟨(R u103 Z2029 103),(R (R Z6556 u30 30) u46 46),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2756 53),(R Z7339 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u75 Z526 75),(R (R Z4741 u78 78) u106 106),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1291,(R Z5761 u106 106),Z1291,Z1291⟩,⟨Z2243,Z6768,Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z7474,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u75 Z736 75),(R Z4890 u78 78),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),(R Z5870 u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,⟨(R u103 Z2441 103),Z6920,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7688 u30 30) u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3977 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z5191 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6334 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2679,Z7110,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z4498,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1176 u95 95),(R Z5543 u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u103 Z2062 103),Z6622,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2810 53),(R (R Z7367 u47 47) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4777 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,(R Z5780 u106 106),Z1337,Z1337⟩,⟨Z2268,Z6788,Z2268,Z2268⟩,⟨(R u121 Z2974 121),(R Z7519 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4946,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1694 65),(R Z6018 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2483 128),Z6944,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3385,(R (R (R Z7738 u30 30) u47 47) u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4083 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z5272 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6402,Z1963,Z1963⟩,⟨Z2707,(R Z7137 u95 95),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z4607,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R Z5571 u63 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6682,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2881 u64 64) u184 184),Z7423,(R (R Z2881 u64 64) u184 184),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨Z620,(R Z4818 u78 78),Z620,Z620⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5806 u63 63),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2322,(R Z6829 u30 30),Z2322,Z2322⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7567,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z864,(R (R Z5020 u63 63) u106 106),Z864,Z864⟩,⟨Z1761,(R Z6088 u46 46),Z1761,Z1761⟩,⟨Z2507,(R Z6983 u95 95),Z2507,Z2507⟩,⟨Z3493,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5068,Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z6158 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z7061,Z2611,Z2611⟩⟩,⟨⟨Z244,(R Z4250 u63 63),Z244,Z244⟩,⟨Z1116,(R Z5373 u106 106),Z1116,Z1116⟩,⟨(R u103 Z2013 103),Z6502,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2742 117),Z7300,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z459,(R Z4691 u63 63),Z459,Z459⟩,⟨(R Z1256 u27 27),(R Z5686 u63 63),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2220,Z6737,Z2220,Z2220⟩,⟨(R u57 Z2928 57),(R Z7451 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z4867 u63 63) u78 78) u106 106),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u95 95),(R Z5842 u63 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u103 Z2429 103),(R Z6879 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7647 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5164 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z6286,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,(R Z7079 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R Z304 u39 39),Z4391,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1137,Z5404,Z1137,Z1137⟩,⟨Z2045,(R Z6570 u95 95),Z2045,Z2045⟩,⟨(R u53 Z2760 53),Z7348,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),(R Z4748 u78 78),(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨(R (R Z1313 u30 30) u154 154),(R Z5765 u106 106),(R (R Z1313 u30 30) u154 154),(R (R Z1313 u30 30) u154 154)⟩,⟨Z2248,Z6773,Z2248,Z2248⟩,⟨(R u121 Z2945 121),(R Z7480 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z746,(R Z4895 u78 78),Z746,Z746⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5970,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u103 Z2445 103),Z6927,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3321,(R (R Z7694 u30 30) u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3993 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z5226,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1925,Z6342,Z1925,Z1925⟩,⟨Z2684,(R Z7115 u47 47),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),(R Z4562 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1180 u95 95),(R Z5547 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2067,(R Z6642 u47 47),Z2067,Z2067⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7388 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4783 u63 63) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z5787 u63 63) u106 106),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2278,(R Z6796 u30 30),Z2278,Z2278⟩,⟨Z2999,(R Z7526 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z806 u78 78),Z4974,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1718,Z6038,Z1718,Z1718⟩,⟨Z2487,(R Z6961 u30 30),Z2487,Z2487⟩,⟨Z3417,(R (R Z7756 u30 30) u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4107,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1070,Z5278,Z1070,Z1070⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨Z2716,(R Z7143 u95 95),Z2716,Z2716⟩⟩,⟨⟨Z387,Z4634,Z387,Z387⟩,⟨(R u96 Z1216 96),Z5578,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),(R Z6696 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,Z7428,Z2891,Z2891⟩⟩,⟨⟨Z639,(R Z4823 u78 78),Z639,Z639⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5815 u63 63),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2330,(R Z6842 u30 30),Z2330,Z2330⟩,⟨Z3072,Z7576,Z3072,Z3072⟩⟩,⟨⟨Z875,Z5026,Z875,Z875⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7005 u46 46) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7808 u46 46),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R Z5087 u63 63),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),Z6238,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2635 u179 179),(R Z7065 u47 47),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z254,(R Z4273 u106 106),Z254,Z254⟩,⟨Z1120,(R Z5378 u106 106),Z1120,Z1120⟩,⟨(R u103 Z2021 103),(R Z6518 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2747 117),(R Z7304 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z469,(R Z4707 u63 63),Z469,Z469⟩,⟨(R u121 Z1271 121),(R Z5704 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2228 75),Z6742,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z2932 121),(R (R Z7458 u47 47) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,(R Z4873 u78 78),Z707,Z707⟩,⟨(R u96 Z1527 96),(R Z5849 u63 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2433,Z6888,Z2433,Z2433⟩,⟨(R u128 Z3245 128),(R (R Z7657 u47 47) u95 95),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5173,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6306,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2670,(R Z7086 u95 95),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z317 103),Z4407,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1152 u151 151),Z5409,(R Z1152 u151 151),(R Z1152 u151 151)⟩,⟨(R Z2052 u39 39),(R (R Z6588 u46 46) u95 95),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2780 117),(R Z7356 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4763 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1325,(R Z5770 u106 106),Z1325,Z1325⟩,⟨Z2254,Z6777,Z2254,Z2254⟩,⟨(R u57 Z2949 57),(R Z7491 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z762,(R (R Z4902 u63 63) u78 78),Z762,Z762⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5986,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2454,Z6933,Z2454,Z2454⟩,⟨Z3353,(R Z7715 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4035 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z5234 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6362 u30 30),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z2694,(R Z7124 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z353 4),(R Z4574 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,Z5555,Z1189,Z1189⟩,⟨Z2072,Z6654,Z2072,Z2072⟩,⟨(R u117 Z2845 117),Z7398,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z603,(R Z4793 u78 78),Z603,Z603⟩,⟨(R u91 (R u75 Z1387 75) 91),Z5793,(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨(R Z2292 u106 106),(R Z6819 u30 30),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3027 121),(R Z7542 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z5001 u63 63),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨(R u128 Z2492 128),(R Z6967 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3449,(R (R Z7764 u30 30) u46 46),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4118 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1082,(R Z5291 u63 63),Z1082,Z1082⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z7159 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4647 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z5585 u63 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z6717,Z2151,Z2151⟩,⟨(R u128 Z2899 128),Z7432,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z645,(R Z4843 u78 78),Z645,Z645⟩,⟨(R u96 Z1439 96),(R Z5822 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2344,(R Z6846 u30 30),Z2344,Z2344⟩,⟨(R Z3076 u188 188),(R (R Z7601 u46 46) u95 95),(R Z3076 u188 188),(R Z3076 u188 188)⟩⟩,⟨⟨Z887,Z5033,Z887,Z887⟩,⟨(R u103 Z1797 103),Z6122,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2576,(R Z7019 u47 47),Z2576,Z2576⟩,⟨Z3548,(R Z7823 u46 46),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R Z5148 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1854 68),(R Z6256 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,Z7070,Z2646,Z2646⟩⟩,⟨⟨(R Z275 u78 78),Z4287,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1124,(R Z5389 u63 63),Z1124,Z1124⟩,⟨(R u103 Z2025 103),(R Z6538 u30 30),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2751 117),(R Z7323 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4725 u63 63),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R Z5756 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2234 75),Z6746,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u121 Z2936 121),(R Z7464 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z727 u11 11) u47 47) u143 143),(R (R Z4882 u63 63) u78 78),(R (R (R Z727 u11 11) u47 47) u143 143),(R (R (R Z727 u11 11) u47 47) u143 143)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5859 u63 63),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2437,(R Z6897 u46 46),Z2437,Z2437⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7678 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z5180,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z6318,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2674,(R Z7104 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u103 Z327 103),(R Z4419 u63 63),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1162,(R Z5416 u63 63),Z1162,Z1162⟩,⟨(R u103 Z2058 103),Z6606,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2786 117),(R Z7360 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R Z4770 u78 78),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨Z1331,(R Z5775 u106 106),Z1331,Z1331⟩,⟨Z2259,(R Z6783 u30 30),Z2259,Z2259⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7506,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z773,Z4929,Z773,Z773⟩,⟨(R u1 Z1663 1),Z6006,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z6940,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3372,(R (R Z7727 u46 46) u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4047 u63 63) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z5268 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z6382,Z1952,Z1952⟩,⟨Z2701,(R Z7132 u30 30),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4585 u63 63) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R Z5565 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),Z6666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,(R Z7407 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z612,(R (R Z4798 u63 63) u78 78),Z612,Z612⟩,⟨(R (R Z1415 u27 27) u32 32),Z5799,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z6824,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 Z3037 121),(R Z7557 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5015 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨(R u128 Z2496 128),(R Z6973 u95 95),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3472,(R (R Z7783 u46 46) u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4173,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1101 u30 30) u150 150),Z5298,(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,⟨Z1976,Z6462,Z1976,Z1976⟩,⟨(R u53 Z2732 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4671 u63 63),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u96 Z1228 96),(R Z5666 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2161 u46 46) u170 170),(R Z6722 u95 95),(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨Z2904,(R Z7440 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4848 u63 63) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5827 u63 63),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2376,(R Z6854 u95 95),Z2376,Z2376⟩,⟨(R u128 Z3084 128),(R Z7624 u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z903,Z5042,Z903,Z903⟩,⟨(R u103 Z1808 103),Z6138,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2599,(R Z7028 u47 47),Z2599,Z2599⟩,⟨Z3560,Z7835,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3587,(R Z7846 u47 47),(R u1 Z9 1)⟩,⟨Z914,Z5051,Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z6153 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z7057,Z2608,Z2608⟩⟩,⟨⟨Z225,Z4199,Z225,Z225⟩,⟨Z1110,Z5333,Z1110,Z1110⟩,⟨(R u103 Z2010 103),Z6486,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2739 117),Z7296,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z452,Z4683,Z452,Z452⟩,⟨(R u57 Z1245 57),Z5673,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2212 u11 11) u47 47) u171 171),Z6734,(R (R (R Z2212 u11 11) u47 47) u171 171),(R (R (R Z2212 u11 11) u47 47) u171 171)⟩,⟨(R u57 Z2921 57),(R Z7448 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z657,(R (R Z4863 u78 78) u106 106),Z657,Z657⟩,⟨Z1479,Z5838,Z1479,Z1479⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6874 u46 46),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3097 128),Z7641,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z6280 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z7076,Z2661,Z2661⟩⟩,⟨⟨Z281,Z4373,Z281,Z281⟩,⟨Z1129,Z5398,Z1129,Z1129⟩,⟨Z2030,(R (R Z6558 u30 30) u47 47),Z2030,Z2030⟩,⟨(R u53 Z2757 53),(R Z7340 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R Z4742 u78 78),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1302,(R Z5762 u106 106),Z1302,Z1302⟩,⟨Z2245,(R Z6769 u30 30),Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R Z7475 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u75 Z738 75),(R Z4891 u78 78),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨(R u96 Z1643 96),Z5954,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2442 103),Z6921,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7691 u30 30),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3979 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z5201,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z6336 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z7112,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),(R Z4510 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1177 u95 95),(R Z5544 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u103 Z2064 103),Z6630,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2819 53),(R Z7380 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4779 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R (R Z5782 u63 63) u106 106),Z1338,Z1338⟩,⟨Z2273,(R Z6789 u46 46),Z2273,Z2273⟩,⟨(R u121 Z2976 121),Z7520,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 Z790 96),Z4947,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),(R Z6020 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z6947,Z2484,Z2484⟩,⟨Z3386,(R Z7743 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z4087,(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u117 Z1065 117),(R Z5273 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z6418,Z1964,Z1964⟩,⟨Z2713,(R Z7139 u95 95),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z378 68),(R Z4617 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1210 96),Z5572,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2123 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2883 u64 64) u184 184),(R Z7424 u30 30),(R (R Z2883 u64 64) u184 184),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨Z621,(R Z4819 u78 78),Z621,Z621⟩,⟨(R u91 Z1424 91),(R Z5810 u63 63),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2323,(R Z6835 u46 46),Z2323,Z2323⟩,⟨Z3052,(R Z7568 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z869,Z5021,Z869,Z869⟩,⟨(R Z1762 u106 106),(R Z6090 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6992 u30 30) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R (R Z7794 u47 47) u95 95),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,(R Z5072 u63 63),Z924,Z924⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z7062,Z2613,Z2613⟩⟩,⟨⟨Z248,(R Z4251 u63 63),Z248,Z248⟩,⟨Z1117,(R Z5374 u106 106),Z1117,Z1117⟩,⟨(R u103 Z2014 103),Z6506,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2743 117),Z7301,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z461,Z4694,Z461,Z461⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5692 u63 63),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u75 Z2222 75),(R Z6738 u30 30),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R (R u57 Z2929 57) u61 61) u185 185),(R Z7455 u95 95),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4868 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u95 95),Z5843,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2430,(R Z6881 u47 47),Z2430,Z2430⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z5166,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6294,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z7080,Z2667,Z2667⟩⟩,⟨⟨(R Z306 u39 39),Z4393,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1146,Z5405,Z1146,Z1146⟩,⟨Z2046,(R Z6578 u95 95),Z2046,Z2046⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7349 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4750 u63 63) u78 78),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R (R Z1314 u30 30) u154 154),(R (R Z5767 u63 63) u106 106),(R (R Z1314 u30 30) u154 154),(R (R Z1314 u30 30) u154 154)⟩,⟨Z2249,Z6774,Z2249,Z2249⟩,⟨Z2946,(R (R Z7483 u46 46) u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z749 75),(R (R Z4897 u63 63) u78 78),(R u75 Z749 75),(R u75 Z749 75)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5974,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2446,(R Z6928 u46 46),Z2446,Z2446⟩,⟨Z3325,(R Z7700 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4003 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),Z5228,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨Z2690,Z7116,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),(R Z4563 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1181 u95 95),(R Z5548 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2068,(R Z6644 u47 47),Z2068,Z2068⟩,⟨(R u117 Z2836 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4789 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5789,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R Z2289 u106 106),(R Z6803 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3001 57),(R (R Z7527 u30 30) u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,(R Z4978 u63 63),Z811,Z811⟩,⟨Z1720,Z6042,Z1720,Z1720⟩,⟨(R u128 Z2488 128),Z6964,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3418,(R (R Z7759 u30 30) u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4110,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1076,Z5281,Z1076,Z1076⟩,⟨Z1968,(R Z6434 u46 46),Z1968,Z1968⟩,⟨Z2717,Z7146,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z392 1),Z4638,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),(R Z5580 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2131 u106 106),(R Z6702 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2893 128),Z7429,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z640,(R (R Z4825 u63 63) u78 78),Z640,Z640⟩,⟨(R u91 Z1429 91),Z5818,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2334,(R Z6843 u30 30),Z2334,Z2334⟩,⟨(R (R Z3073 u64 64) u188 188),Z7586,(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨Z879,(R Z5028 u63 63),Z879,Z879⟩,⟨(R Z1787 u39 39),Z6110,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7006 u47 47) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,(R Z7809 u47 47),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z945 91),(R Z5114 u63 63),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1848 68),Z6246,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2636 u179 179),Z7066,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z258,Z4277,Z258,Z258⟩,⟨Z1121,(R Z5379 u106 106),Z1121,Z1121⟩,⟨(R u103 Z2022 103),(R Z6520 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2748 117),Z7305,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4717 u63 63),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5706 u63 63),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u75 Z2230 75),Z6743,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z2933 121),(R Z7459 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z708,(R (R Z4875 u63 63) u78 78),Z708,Z708⟩,⟨(R u96 Z1528 96),(R Z5851 u63 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2434,Z6889,Z2434,Z2434⟩,⟨(R Z3263 u95 95),(R Z7670 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3794,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5177 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1893 u39 39),(R Z6310 u30 30),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2671,Z7087,Z2671,Z2671⟩⟩,⟨⟨Z321,Z4410,Z321,Z321⟩,⟨(R Z1154 u151 151),(R Z5411 u63 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z2053 u39 39),(R (R Z6592 u47 47) u95 95),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2782 117),(R Z7357 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4764 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,(R Z5771 u106 106),Z1326,Z1326⟩,⟨Z2255,Z6780,Z2255,Z2255⟩,⟨(R u57 Z2950 57),Z7501,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,(R Z4920 u63 63),Z765,Z765⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5990 u30 30),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2472,Z6934,Z2472,Z2472⟩,⟨Z3355,(R Z7720 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4039 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z5248 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1948 u46 46) u166 166),(R Z6366 u95 95),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨Z2698,(R Z7125 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),(R Z4575 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,Z5556,Z1192,Z1192⟩,⟨Z2082,(R Z6658 u46 46),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7399,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z605,(R Z4794 u78 78),Z605,Z605⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5795 u63 63),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2293,(R Z6820 u95 95),Z2293,Z2293⟩,⟨(R u121 Z3028 121),(R Z7543 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5012 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨Z2493,(R Z6968 u47 47),Z2493,Z2493⟩,⟨Z3469,(R (R Z7766 u30 30) u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4119 u63 63),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z1973,Z6450,Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R Z7160 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4659,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),(R Z5663 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2157 u46 46) u170 170),Z6718,(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R u128 Z2900 128),(R Z7434 u30 30),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4844 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨Z2345,(R Z6850 u95 95),Z2345,Z2345⟩,⟨(R (R Z3077 u64 64) u188 188),(R (R Z7602 u47 47) u95 95),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨Z888,(R Z5035 u63 63),Z888,Z888⟩,⟨(R u103 Z1802 103),Z6126,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2581 u178 178),(R Z7023 u46 46),(R Z2581 u178 178),(R Z2581 u178 178)⟩,⟨Z3550,(R Z7824 u47 47),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z5149 u106 106),Z956,Z956⟩,⟨(R u68 Z1857 68),Z6262,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2647,Z7071,Z2647,Z2647⟩⟩,⟨⟨(R Z276 u78 78),Z4297,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1125,Z5390,Z1125,Z1125⟩,⟨(R u103 Z2026 103),(R Z6546 u30 30),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2752 117),(R Z7329 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4726 u63 63),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R Z5757 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2235 75),Z6764,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u121 Z2937 121),(R Z7465 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u75 Z732 75),(R Z4886 u78 78),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨Z1567,(R Z5861 u63 63),Z1567,Z1567⟩,⟨(R u103 Z2438 103),(R Z6898 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7679 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5182 u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2675,Z7107,Z2675,Z2675⟩⟩,⟨⟨(R Z328 u67 67),Z4478,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1165,(R Z5522 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2059 103),Z6610,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2789 117),(R Z7364 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R (R Z4774 u78 78) u106 106),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨Z1332,(R Z5776 u106 106),Z1332,Z1332⟩,⟨Z2264,(R Z6784 u95 95),Z2264,Z2264⟩,⟨(R u57 Z2954 57),(R Z7508 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4930,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1666 1),Z6010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z6941,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3373,(R Z7728 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4051,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z5269 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z6386 u46 46),Z1954,Z1954⟩,⟨Z2704,(R (R Z7133 u30 30) u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4586 u63 63) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1204 u32 32),Z5566,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2091 57),(R Z6673 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2866,(R Z7408 u47 47),Z2866,Z2866⟩⟩,⟨⟨Z614,(R Z4814 u78 78),Z614,Z614⟩,⟨(R Z1418 u27 27),(R Z5801 u63 63),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z6825 u46 46),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7558 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5016 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z6078,Z1744,Z1744⟩,⟨(R u128 Z2499 128),Z6976,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3488,(R (R Z7784 u47 47) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4185 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1104,(R Z5302 u63 63),Z1104,Z1104⟩,⟨(R u103 Z2005 103),Z6470,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2735 53),(R Z7168 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4674,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1231,(R Z5667 u106 106),Z1231,Z1231⟩,⟨(R (R Z2162 u46 46) u170 170),Z6725,(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u128 Z2905 128),(R Z7441 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4859 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5831 u63 63),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6865 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3089 128),(R Z7633 u30 30),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z905,Z5043,Z905,Z905⟩,⟨(R Z1815 u67 67),Z6142,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2600,(R (R Z7031 u46 46) u47 47),Z2600,Z2600⟩,⟨Z3581,(R (R Z7837 u46 46) u47 47),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3606,(R (R Z7849 u46 46) u47 47),(R u1 Z10 1)⟩,⟨Z915,(R Z5053 u63 63),Z915,Z915⟩,⟨(R u4 Z1828 4),(R Z6154 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,(R Z7058 u30 30),Z2609,Z2609⟩⟩,⟨⟨Z228,Z4223,Z228,Z228⟩,⟨Z1113,(R Z5339 u63 63),Z1113,Z1113⟩,⟨(R u103 Z2011 103),(R Z6494 u30 30),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2740 117),(R Z7297 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z453,(R Z4689 u63 63),Z453,Z453⟩,⟨(R u57 Z1253 57),Z5677,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2215 u11 11) u47 47) u171 171),Z6735,(R (R (R Z2215 u11 11) u47 47) u171 171),(R (R (R Z2215 u11 11) u47 47) u171 171)⟩,⟨(R u57 Z2922 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z663,(R (R Z4864 u78 78) u106 106),Z663,Z663⟩,⟨Z1481,Z5839,Z1481,Z1481⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6875 u47 47),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3098,(R (R Z7643 u30 30) u95 95),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3696,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u4 Z973 4),Z5159,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z6282 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩⟩,⟨⟨Z302,Z4375,Z302,Z302⟩,⟨Z1134,(R Z5402 u63 63),Z1134,Z1134⟩,⟨Z2042,(R (R Z6560 u30 30) u47 47),Z2042,Z2042⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7343 u30 30),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),(R Z4743 u78 78),(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,⟨(R (R Z1310 u30 30) u154 154),(R Z5763 u106 106),(R (R Z1310 u30 30) u154 154),(R (R Z1310 u30 30) u154 154)⟩,⟨Z2246,(R Z6770 u95 95),Z2246,Z2246⟩,⟨(R u121 Z2943 121),(R Z7476 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u75 Z742 75),(R (R Z4893 u63 63) u78 78),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨(R u96 Z1644 96),Z5958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2443,(R Z6922 u30 30),Z2443,Z2443⟩,⟨Z3317,(R Z7692 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3985 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R Z5207 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z6338 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,Z7113,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),(R Z4554 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1178,(R Z5545 u106 106),Z1178,Z1178⟩,⟨(R u103 Z2065 103),Z6634,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2833 117),(R Z7384 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4780 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,(R Z5783 u106 106),Z1339,Z1339⟩,⟨Z2274,(R Z6790 u47 47),Z2274,Z2274⟩,⟨(R u121 Z2981 121),(R (R Z7522 u30 30) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 Z792 96),Z4949,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1706,Z6022,Z1706,Z1706⟩,⟨Z2485,(R Z6949 u30 30),Z2485,Z2485⟩,⟨Z3388,(R (R Z7744 u30 30) u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z175,Z4091,Z175,Z175⟩,⟨(R u117 Z1067 117),(R Z5274 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z6422,Z1965,Z1965⟩,⟨Z2714,(R (R Z7141 u46 46) u95 95),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z379 68),(R Z4618 u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1212,Z5573,Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R (R Z6692 u46 46) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2885 u64 64) u184 184),(R Z7425 u95 95),(R (R Z2885 u64 64) u184 184),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨Z637,(R Z4821 u78 78),Z637,Z637⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5811,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2325,(R Z6836 u47 47),Z2325,Z2325⟩,⟨Z3060,(R Z7574 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z871,Z5022,Z871,Z871⟩,⟨(R Z1763 u106 106),(R Z6092 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6998 u30 30) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),Z5076,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),Z6234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z7063,Z2623,Z2623⟩⟩,⟨⟨Z249,Z4257,Z249,Z249⟩,⟨Z1118,(R Z5375 u106 106),Z1118,Z1118⟩,⟨(R u103 Z2016 103),Z6510,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2744 117),Z7302,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z462,(R Z4705 u63 63),Z462,Z462⟩,⟨(R u121 Z1268 121),(R Z5697 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u75 Z2224 75),(R Z6739 u95 95),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z2930 121),(R Z7456 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4869 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1498,(R Z5846 u63 63),Z1498,Z1498⟩,⟨Z2431,Z6886,Z2431,Z2431⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7649 u30 30) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z5171 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),Z6298,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z7084,Z2668,Z2668⟩⟩,⟨⟨Z315,Z4395,Z315,Z315⟩,⟨(R Z1150 u151 151),(R Z5407 u63 63),(R Z1150 u151 151),(R Z1150 u151 151)⟩,⟨Z2047,(R Z6582 u95 95),Z2047,Z2047⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7350 u47 47),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4759 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1319,(R Z5768 u106 106),Z1319,Z1319⟩,⟨Z2250,(R Z6775 u46 46),Z2250,Z2250⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7484 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z755 u95 95),(R Z4898 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2447 103),(R Z6929 u47 47),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3351,(R (R Z7701 u46 46) u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4019 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1018,Z5231,Z1018,Z1018⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨Z2692,(R Z7118 u30 30),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z351 4),(R Z4570 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,(R (R Z5550 u63 63) u106 106),Z1182,Z1182⟩,⟨Z2070,Z6646,Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R Z7393 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,(R Z4790 u78 78),Z599,Z599⟩,⟨(R u91 (R u75 Z1377 75) 91),Z5790,(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨(R Z2290 u106 106),(R Z6809 u95 95),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z7528 u30 30) u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4992 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨(R u128 Z2490 128),Z6965,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3420,(R (R Z7760 u30 30) u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4111,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1077,Z5282,Z1077,Z1077⟩,⟨Z1970,(R Z6438 u47 47),Z1970,Z1970⟩,⟨Z2718,(R Z7154 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z404 1),(R Z4645 u63 63),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1219 96),Z5581,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2138,Z6713,Z2138,Z2138⟩,⟨(R u128 Z2894 128),(R Z7430 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z641,(R (R Z4839 u78 78) u106 106),Z641,Z641⟩,⟨(R u96 Z1433 96),Z5819,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2336,(R (R Z6844 u30 30) u46 46),Z2336,Z2336⟩,⟨(R (R Z3074 u64 64) u188 188),(R (R Z7588 u30 30) u95 95),(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨Z882,Z5029,Z882,Z882⟩,⟨(R Z1788 u39 39),Z6114,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7007 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,Z7810,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z948 91),Z5134,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1851 68),Z6250,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2637 u179 179),Z7068,(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨Z264,Z4281,Z264,Z264⟩,⟨Z1122,(R (R Z5381 u63 63) u106 106),Z1122,Z1122⟩,⟨(R u103 Z2023 103),(R Z6522 u47 47),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2749 117),Z7309,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4718 u63 63),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5753 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2232,(R Z6744 u46 46),Z2232,Z2232⟩,⟨(R u121 Z2934 121),Z7462,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z713,(R Z4879 u78 78),Z713,Z713⟩,⟨Z1531,Z5853,Z1531,Z1531⟩,⟨(R u103 Z2435 103),(R Z6891 u30 30),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 Z3295 128),(R Z7674 u46 46),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5178,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6312 u30 30),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2672,(R Z7091 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u103 Z322 103),(R Z4417 u63 63),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1158,Z5412,Z1158,Z1158⟩,⟨(R Z2055 u39 39),(R Z6594 u95 95),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2783 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4765 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1327,(R (R Z5773 u63 63) u106 106),Z1327,Z1327⟩,⟨Z2256,Z6781,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7502 u30 30),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z767,Z4923,Z767,Z767⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5998,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z6935,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3357,(R Z7723 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4045 u63 63) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z5251,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1949 u46 46) u166 166),Z6370,(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨Z2699,(R (R Z7128 u30 30) u95 95),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),(R Z4578 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1195,(R Z5558 u63 63),Z1195,Z1195⟩,⟨Z2083,(R Z6660 u46 46),Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z7400,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z607,(R Z4795 u78 78),Z607,Z607⟩,⟨Z1394,Z5797,Z1394,Z1394⟩,⟨(R Z2294 u106 106),Z6821,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7549 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5013 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z6062 u30 30),Z1734,Z1734⟩,⟨(R u128 Z2494 128),Z6971,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3470,(R (R Z7773 u47 47) u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4141,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1098 u30 30) u150 150),Z5293,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨Z1974,(R Z6453 u30 30),Z1974,Z1974⟩,⟨(R u53 Z2729 53),(R Z7163 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4669 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z5664 u106 106),Z1224,Z1224⟩,⟨(R (R Z2158 u46 46) u170 170),Z6719,(R (R Z2158 u46 46) u170 170),(R (R Z2158 u46 46) u170 170)⟩,⟨(R u128 Z2902 128),(R Z7435 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4845 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1459,Z5824,Z1459,Z1459⟩,⟨Z2346,(R (R Z6852 u46 46) u95 95),Z2346,Z2346⟩,⟨(R (R Z3078 u64 64) u188 188),(R Z7615 u47 47),(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨Z897,Z5039,Z897,Z897⟩,⟨(R u103 Z1803 103),(R Z6130 u30 30),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2582 u178 178),(R Z7024 u47 47),(R Z2582 u178 178),(R Z2582 u178 178)⟩,⟨Z3551,(R (R Z7827 u46 46) u47 47),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R Z5150 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),Z6270,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,(R Z7072 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z277,(R Z4309 u63 63),Z277,Z277⟩,⟨Z1126,Z5394,Z1126,Z1126⟩,⟨(R u103 Z2027 103),(R Z6550 u30 30),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2754 53),(R Z7333 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u75 Z523 75),(R Z4727 u63 63),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1288,(R Z5758 u106 106),Z1288,Z1288⟩,⟨Z2236,Z6766,Z2236,Z2236⟩,⟨(R u121 Z2938 121),(R Z7470 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R (R Z4888 u63 63) u78 78),Z733,Z733⟩,⟨(R (R (R Z1575 u27 27) u32 32) u63 63),(R Z5865 u63 63),(R (R (R Z1575 u27 27) u32 32) u63 63),(R (R (R Z1575 u27 27) u32 32) u63 63)⟩,⟨Z2439,Z6917,Z2439,Z2439⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7682 u46 46) u47 47),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5186 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6329,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2677,(R Z7108 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z334,Z4483,Z334,Z334⟩,⟨Z1167,(R Z5531 u63 63),Z1167,Z1167⟩,⟨(R u103 Z2060 103),(R Z6614 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2806,(R Z7365 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R Z4775 u78 78),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨Z1335,(R (R Z5778 u63 63) u106 106),Z1335,Z1335⟩,⟨Z2266,Z6786,Z2266,Z2266⟩,⟨(R u57 Z2955 57),Z7510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z780,Z4933,Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z6014 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6942 u46 46),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3375,(R Z7730 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4057,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z5270 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R Z6390 u47 47),Z1959,Z1959⟩,⟨Z2705,(R (R Z7134 u30 30) u47 47),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4587 u63 63) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1205,Z5567,Z1205,Z1205⟩,⟨(R u57 Z2093 57),(R Z6674 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z7411,Z2878,Z2878⟩⟩,⟨⟨Z615,(R (R Z4816 u78 78) u106 106),Z615,Z615⟩,⟨(R (R Z1419 u27 27) u32 32),Z5802,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6826 u47 47),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 Z3039 121),(R Z7562 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5017 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z6082,Z1750,Z1750⟩,⟨(R u128 Z2500 128),(R Z6978 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3489,(R (R Z7787 u46 46) u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4186 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1105,(R Z5306 u63 63),Z1105,Z1105⟩,⟨(R u103 Z2007 103),Z6474,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R (R u53 Z2736 53) u61 61) u181 181),(R Z7170 u47 47),(R (R (R u53 Z2736 53) u61 61) u181 181),(R (R (R u53 Z2736 53) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z4677,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5668 u106 106),Z1235,Z1235⟩,⟨Z2189,(R Z6727 u46 46),Z2189,Z2189⟩,⟨Z2908,Z7442,Z2908,Z2908⟩⟩,⟨⟨Z651,(R (R Z4860 u78 78) u106 106),Z651,Z651⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5832,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6866 u47 47),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 Z3090 128),(R Z7634 u95 95),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z908,Z5044,Z908,Z908⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨Z2602,Z7053,Z2602,Z2602⟩,⟨Z3583,(R Z7838 u46 46),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31234 ok31234)
