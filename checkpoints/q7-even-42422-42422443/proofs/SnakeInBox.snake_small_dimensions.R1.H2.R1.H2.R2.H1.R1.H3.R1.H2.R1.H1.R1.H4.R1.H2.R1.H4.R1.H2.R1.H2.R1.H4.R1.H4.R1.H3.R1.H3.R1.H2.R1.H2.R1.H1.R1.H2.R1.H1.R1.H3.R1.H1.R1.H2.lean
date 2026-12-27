import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 123155906297902) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 9298122883533751631926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 17181409379) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812045835) (lf 9060384812) (lf 1812045835) (lf 1812045835)) (node (lf 3959840803) (lf 1144034162723766362) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332425) (lf 8412679180088710447180) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915598835820) (lf 6789122476433113088020) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 810731505810817156) (lf 1035927978913873974) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639145) (lf 1026938369496236076) (lf 12416639145) (lf 12416639145)) (node (lf 123709890896033) (lf 9371981940512506298464) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162395) (lf 140749300875302) (lf 3162395) (lf 3162395))) (node (node (lf 12684894357) (lf 1035945571099918422) (lf 12684894357) (lf 12684894357)) (node (lf 15503794375) (lf 8412535051706494795828) (lf 15503794375) (lf 15503794375)) (node (lf 1941675) (lf 140752723329050) (lf 1941675) (lf 1941675)) (lf 3539277))) (node (node (node (lf 1597579) (lf 126452897726469) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1135006072748081204) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226405969936) (lf 9371981917422762115126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800663) (lf 124809335472216) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 98964972404782) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363716797751741530148) (lf 102258474074156) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733439131) (lf 1035940071998275660) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249067247) (lf 6789122477532624715798) (lf 17249067247) (lf 17249067247))) (node (node (lf 2214797335) (lf 1026922976333217799) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 139646433361964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 124807321583628) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 118760007925848) (lf 3326247) (lf 3326247))) (node (node (lf 88521357615247) (lf 1026943867054456839) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399367) (lf 8486421107193269551156) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 124806382256164) (lf 7315693645) (lf 7315693645)) (lf 3293529))) (node (node (node (lf 319495) (lf 10603888647) (lf 319495) (lf 319495)) (node (lf 3020251147) (lf 981886983952089146) (lf 3020251147) (lf 3020251147)) (node (lf 64327403610133) (lf 8043744288718243676218) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001657) (lf 792721504742932492) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805715087) (lf 819754097153851444) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 837769590141796396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843415) (lf 1144037459110920276) (lf 1843415) (lf 1843415)) (node (lf 3416479) (lf 882802294323183642) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1008918473160097799) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044446) (lf 981886979388424238) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 1022431474152505358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 140753059053672) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1135033558256893959) (lf 12819095703) (lf 12819095703)) (node (lf 13758980235) (lf 9371927873127721943092) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 124806919225400) (lf 17114718439) (lf 17114718439)) (lf 3457381))) (node (node (node (lf 1253511) (lf 138549069389948) (lf 1253511) (lf 1253511)) (node (lf 11142328842320922066958) (lf 123155906297940) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14564384967) (lf 9298185936127558189114) (lf 14564384967) (lf 14564384967)) (node (lf 1153056760108089528) (lf 792721504877150222) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14161191059) (lf 98963563118597) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 112155823800364) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 1035945569556414550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 828759099465728036) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 125351037140997) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 981902372551442478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 103364160151574) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 10603888684) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 918834385179476022) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1022431476971077688) (lf 811091) (lf 811091)) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 138549069316142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1958097) (lf 8486484158687564480566) (lf 1958097) (lf 1958097)) (node (lf 8389566517) (lf 15235514558) (lf 8389566517) (lf 8389566517))) (node (node (lf 5033287691) (lf 119855827861548) (lf 5033287691) (lf 5033287691)) (node (lf 12148170915) (lf 1144037461258649696) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 9371909871923351961676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104127525053) (lf 7231862348601457147924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10256777044238889312262) (lf 1144014369836744758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 833265998702641304) (lf 1008926169741606956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345441441) (lf 1135033558256975974) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211553) (lf 936849889374634040) (lf 3211553) (lf 3211553))) (node (node (lf 14832607393) (lf 1144031961552699399) (lf 14832607393) (lf 14832607393)) (node (lf 1646665) (lf 7896044232040197341236) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 1022418281220735008) (lf 1859787) (lf 1859787)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 10604306476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 100066162016310) (lf 12416524455) (lf 12416524455)) (node (lf 6107603027) (lf 8043699252721969889338) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 127558584336488) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 8926167086) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 125351036829740) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766861) (lf 981902372551442516) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099734106302) (lf 103365905399830) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 1008905279020367918) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 1022435872064864268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 972885283463430212) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 1144037459715145824) (lf 10805829783) (lf 10805829783)) (node (lf 14564270277) (lf 1008905279020630068) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1022431475628900388) (lf 7315497005) (lf 7315497005)) (lf 3473755))) (node (node (node (lf 1368199) (lf 119857371365383) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 102265185501242) (lf 12550758563) (lf 12550758563)) (node (lf 12544308434414017740820) (lf 963872582355566650) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985305) (lf 828759097855115276) (lf 17248985305) (lf 17248985305))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968597014) (lf 981884780365135916) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 17114603679) (lf 139646433362004) (lf 17114603679) (lf 17114603679)) (node (lf 3383707) (lf 990906277566218266) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 1026932871938015239) (lf 50031738707987) (lf 50031738707987)) (node (lf 2621472) (lf 1144016568389681198) (lf 2621472) (lf 2621472)) (node (lf 9076870067985174806694) (lf 1022408384810631188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326265) (lf 1044956072177893432) (lf 3326265) (lf 3326265))) (node (node (lf 6509830169) (lf 138547391594608) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 9371954894725486215220) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 124807858749510) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3457383))) (node (node (node (lf 1253509) (lf 8925855788) (lf 1253509) (lf 1253509)) (node (lf 1450152) (lf 138549069316180) (lf 1450152) (lf 1450152)) (node (lf 135804250415255) (lf 9371981919621785370682) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 828759097989333006) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 1144013269854748677) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1026932871938015276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305049) (lf 8412724223781565628506) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 936845490522816548) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 7516880901) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 1008926169741606958) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 1022431474689376278) (lf 892971) (lf 892971)) (lf 3260741)) (node (node (lf 29140078370853) (lf 125354929586220) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 8412634131997808754742) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 12752224355) (lf 2023669) (lf 2023669)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 918833290633904180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1958031) (lf 8486511180285328752694) (lf 1958031) (lf 1958031)) (node (lf 2072821) (lf 1022431477910601798) (lf 2072821) (lf 2072821))) (node (node (lf 11476787339) (lf 126450682658821) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 126454441312358) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 981896876469731404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9335178535360133824700) (lf 882802293920530452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 963872583764852794) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414197357163462682) (lf 1026943867054456876) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 843875) (lf 1022398488668962828) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 12752224432) (lf 3178789) (lf 3178789))) (node (node (lf 14832607373) (lf 1026940570734198874) (lf 14832607373) (lf 14832607373)) (node (lf 7047028807) (lf 8486340042399976734772) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022424878290599968) (lf 1663147) (lf 1663147)) (lf 3539285))) (node (node (node (lf 303109) (lf 98966650789940) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1026920781202620470) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 9298077849736501100602) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 7674485122781442850828) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 126450682675205) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 918833285130780716) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305037) (lf 1008926169741606996) (lf 15101305037) (lf 15101305037)) (node (lf 141304291885280) (lf 140749300744214) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5973155865) (lf 1144016568389681159) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 918834384642424878) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 1022399588314824718) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440943) (lf 140750777352262) (lf 3440943) (lf 3440943))) (node (node (lf 87421577519247) (lf 1135032459349426276) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638143177) (lf 8265105214304626065460) (lf 15638143177) (lf 15638143177)) (node (lf 138554371768524) (lf 124806382272550) (lf 138554371768524) (lf 138554371768524)) (lf 3375457))) (node (node (node (lf 204817) (lf 123155906617440) (lf 204817) (lf 204817)) (node (lf 1351104630041640972) (lf 981896879556739148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 8486484160886587736122) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248887001) (lf 936845488912203788) (lf 17248887001) (lf 17248887001))) (node (node (lf 14027202705) (lf 963869282075574277) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 918836583665713196) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794207) (lf 9371927891819419615318) (lf 1794207) (lf 1794207)) (node (lf 3260681) (lf 936845490254381088) (lf 3260681) (lf 3260681))) (node (node (lf 1270064576834265106) (lf 112159246647372) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13356277955) (lf 1008918473160097838) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 124807321649172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473723) (lf 140751985426520) (lf 3473723) (lf 3473723))) (node (node (lf 1008894837821472912) (lf 1144052852273938437) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 1035926877858742324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792527921232) (lf 127558583976040) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309929))) (node (node (node (lf 1384593) (lf 100059182366725) (lf 1384593) (lf 1384593)) (node (lf 11879645328) (lf 117658348290134) (lf 11879645328) (lf 11879645328)) (node (lf 16577650887) (lf 1008918473160163404) (lf 16577650887) (lf 16577650887)) (node (lf 2056411) (lf 936845489046421518) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 837769595309211702) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772813353) (lf 117653516222508) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272273) (lf 1026940569324912730) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 990893084097576996) (lf 3277077) (lf 3277077))) (node (node (lf 14832378011) (lf 139646433132549) (lf 14832378011) (lf 14832378011)) (node (lf 1026932878448541828) (lf 1144037459110920238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909355) (lf 124806382174234) (lf 909355) (lf 909355)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 139648580960300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960629957) (lf 1008906378532257846) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007219) (lf 114361826566224) (lf 2007219) (lf 2007219)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1008905283181477940) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 1026920778115612726) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549813) (lf 1022435876628267088) (lf 16980549813) (lf 16980549813))) (node (node (lf 7453250302387237781643) (lf 138547391594540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 139648580960368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558312547386998810) (lf 1008918474234003532) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 210015244730486) (lf 140749300727828) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 7896026205551489900678) (lf 1008908577555300359) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105016045559963) (lf 1135032458745249836) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 124806382059532) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 14765490352) (lf 3162407) (lf 3162407))) (node (node (lf 990895282853200012) (lf 1135026961925505114) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5973352521) (lf 7896125296833490157620) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 124809335013408) (lf 8389533805) (lf 8389533805)) (lf 3178841))) (node (node (node (lf 1351813) (lf 102265185689658) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1144014371514466358) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1026922976333430842) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 792714907673067532) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 138547391594542) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1008905279020367916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101288663) (lf 1144034160575987796) (lf 15101288663) (lf 15101288663)) (node (lf 3227907) (lf 792721505682456602) (lf 3227907) (lf 3227907))) (node (node (lf 14563877015) (lf 963882476215304197) (lf 14563877015) (lf 14563877015)) (node (lf 140200551833759) (lf 1144014369366392878) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003056068993060733092) (lf 124806382075918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 120960776011864) (lf 3424565) (lf 3424565))) (node (node (lf 10671579279) (lf 126451354222597) (lf 10671579279) (lf 10671579279)) (node (lf 6107521091) (lf 9371909858729212428340) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 1022431475763118118) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 598041) (lf 10604118021) (lf 598041) (lf 598041)) (node (lf 11068532857727317475340) (lf 112160790151244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419557713690646) (lf 8486511182484352008250) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153056760913527000) (lf 104466222252044) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1812127763) (lf 1008905281637974068) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 1008908577555300396) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114521759) (lf 8486529212276024311894) (lf 17114521759) (lf 17114521759)) (node (lf 3195149) (lf 7969822190140798730272) (lf 3195149) (lf 3195149))) (node (node (lf 12550660251) (lf 117656804573268) (lf 12550660251) (lf 12550660251)) (node (lf 14161633475) (lf 123151745450030) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 140752723279892) (lf 15638257893) (lf 15638257893)) (node (lf 3375425) (lf 1153035867104346182) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 98966650126380) (lf 11208532131) (lf 11208532131)) (node (lf 12248998395249496195084) (lf 9372080995515052818484) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958515) (lf 17181925552) (lf 958515) (lf 958515)) (lf 3441003))) (node (node (node (lf 1646761) (lf 102258474057733) (lf 1646761) (lf 1646761)) (node (lf 3557187619) (lf 1026940572411920474) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1135019264605585484) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 990906276760911886) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840614172431630340) (lf 1008906378532012039) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 7516880940) (lf 3825639449) (lf 3825639449)) (node (lf 17248821409) (lf 1144034160576168026) (lf 17248821409) (lf 17248821409)) (node (lf 3211543) (lf 828759099599945766) (lf 3211543) (lf 3211543))) (node (node (lf 12684845197) (lf 1008923973335646294) (lf 12684845197) (lf 12684845197)) (node (lf 12027736542807803314182) (lf 139646433361966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133264657432618) (lf 1022431474957811738) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375437)) (node (node (lf 1026913085091496068) (lf 112160789856302) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 8043744286519220420662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 14765490275) (lf 2056419) (lf 2056419)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 30239724199971) (lf 125354929586222) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712331) (lf 9371909859828724056118) (lf 1712331) (lf 1712331)) (node (lf 2007157) (lf 17181728956) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 117656670355500) (lf 2885787659) (lf 2885787659)) (node (lf 3959840787) (lf 1026943870946803808) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 8486466156383682871372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719037) (lf 7674566191972782178324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 100064484524086) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1035945568885194796) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474209) (lf 1144037459111051360) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195163) (lf 1044938478783889446) (lf 3195163) (lf 3195163))) (node (node (lf 14832378005) (lf 117656670568534) (lf 14832378005) (lf 14832378005)) (node (lf 15503777987) (lf 9371765743541136310324) (lf 15503777987) (lf 15503777987)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115)) (lf 3178833))) (node (node (node (lf 1335443) (lf 10603560965) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1144013272002838580) (lf 7046897705) (lf 7046897705)) (node (lf 1008921229187940496) (lf 1144014369366868022) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 1044959922616074328) (lf 8523800631) (lf 8523800631))) (node (node (lf 13758472331) (lf 100064484048942) (lf 13758472331) (lf 13758472331)) (node (lf 11363716797751741530132) (lf 112155286683692) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698569883) (lf 9371981929517390020684) (lf 14698569883) (lf 14698569883)) (node (lf 17249067199) (lf 7305631311597431685142) (lf 17249067199) (lf 17249067199))) (node (node (lf 3825410071) (lf 1035930177802911802) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 1144052852273938476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 1022424876948422668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 14765506736) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 1026943869403299936) (lf 10805829787) (lf 10805829787)) (node (lf 14564270279) (lf 918833287546896436) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1022418281489170468) (lf 7315693613) (lf 7315693613)) (lf 3359067))) (node (node (node (lf 581639) (lf 10604306516) (lf 581639) (lf 581639)) (node (lf 3154468899) (lf 1008908581716361274) (lf 3154468899) (lf 3154468899)) (node (lf 12544308436063486623812) (lf 8265105217603160948794) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577798361) (lf 7674566187574735667212) (lf 16577798361) (lf 16577798361))) (node (node (lf 11879456911) (lf 837768495663366196) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 918834384642424876) (lf 1499191) (lf 1499191)) (node (lf 15101255839) (lf 1144039658134208596) (lf 15101255839) (lf 15101255839)) (node (lf 3482023) (lf 936845489851727898) (lf 3482023) (lf 3482023))) (node (node (lf 14563942553) (lf 1008918475777507404) (lf 14563942553) (lf 14563942553)) (node (lf 139650796011678) (lf 1035930175722176558) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266394310) (lf 124809334865934) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 120959031246904) (lf 3424567) (lf 3424567))) (node (node (lf 12819095695) (lf 1135033558995271782) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 8412724202890844700724) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 12617908323) (lf 1958119) (lf 1958119)) (lf 3506533))) (node (node (node (lf 1384583) (lf 138549069406332) (lf 1384583) (lf 1384583)) (node (lf 1360147563759878158) (lf 125354929586260) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16577667287) (lf 9371972912422530613306) (lf 16577667287) (lf 16577667287)) (node (lf 1153055660596461752) (lf 7674566188674247294990) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10403111059) (lf 98964972896308) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 963882476215304236) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556769360) (lf 9298194958719975735382) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162383) (lf 103365905514532) (lf 3162383) (lf 3162383))) (node (node (lf 14698111115) (lf 125353251864660) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 1035945568885194798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 124807187447830) (lf 909421) (lf 909421)) (node (lf 3178821) (lf 140752254074968) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 117658348077100) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 7896125297933001785398) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 1022435875017654328) (lf 811059) (lf 811059)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 139648580960302) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712271) (lf 981884781841825846) (lf 1712271) (lf 1712271)) (node (lf 7852564565) (lf 1022431477776384068) (lf 7852564565) (lf 7852564565))) (node (node (lf 9597722763) (lf 123154362794028) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1035953269224816740) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 8265123241897275113548) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131228) (lf 990882087907393556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985504407) (lf 918836587491065914) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 1026940568519524396) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1144040757645934694) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244321) (lf 120958628528184) (lf 3244321) (lf 3244321))) (node (node (lf 12684796045) (lf 1144031962157006934) (lf 12684796045) (lf 12684796045)) (node (lf 4899528773) (lf 8043618184630142189620) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 103364831240224) (lf 1859755) (lf 1859755)) (lf 3424597))) (node (node (node (lf 1089541) (lf 10604290094) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 963870386419318838) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 8412634134196832010298) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 17181728988) (lf 2089207) (lf 2089207))) (node (node (lf 1215980696489771014) (lf 9060384814) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 99517816152213) (lf 139646432821292) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 1008923970718318676) (lf 14832853197) (lf 14832853197)) (node (lf 17249067261) (lf 104465417027606) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 1026919677798285358) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132933) (lf 124809334849548) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 120959433834564) (lf 3522861) (lf 3522861))) (node (node (lf 105014166282383) (lf 1035953265466703877) (lf 105014166282383) (lf 105014166282383)) (node (lf 15638012101) (lf 1026919677798547508) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 124809335046180) (lf 16980484325) (lf 16980484325)) (lf 3490139))) (node (node (node (lf 1630343) (lf 119857371734106) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1144016570537721914) (lf 12550758539) (lf 12550758539)) (node (lf 12544308436063486509076) (lf 9371909862027747311674) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985273) (lf 103365905317900) (lf 17248985273) (lf 17248985273))) (node (node (lf 14026940557) (lf 918833285130780679) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 100063074762796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794263) (lf 1144052852273938516) (lf 1794263) (lf 1794263)) (node (lf 3178761) (lf 792723705108398112) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707979) (lf 1035940071326973957) (lf 50031738707979) (lf 50031738707979)) (node (lf 21475295264) (lf 112155823800366) (lf 21475295264) (lf 21475295264)) (node (lf 1908841) (lf 124806382125076) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 14765506748) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 138547525812336) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 1026919678603984948) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 124808529838160) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178857))) (node (node (node (lf 1384581) (lf 98959536521221) (lf 1384581) (lf 1384581)) (node (lf 11879645328) (lf 139648580960340) (lf 11879645328) (lf 11879645328)) (node (lf 14430134471) (lf 1144016568390123578) (lf 14430134471) (lf 14430134471)) (node (lf 1007675) (lf 103365905334286) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 1144013270325116980) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1035940071326973996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305041) (lf 8486511200076538052698) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 120958091558948) (lf 3178773) (lf 3178773))) (node (node (lf 10805797013) (lf 8926396500) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 119854284357678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 1022435872735952918) (lf 909411) (lf 909411)) (lf 3293509)) (node (node (lf 55528357437477) (lf 126454441230380) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306960662733) (lf 918834387058524214) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056437) (lf 107764756799556) (lf 2056437) (lf 2056437)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 1035927981128999046) (lf 98966650388532) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071971074081079438) (lf 1008906379606097974) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007269) (lf 1022435875957178438) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 7516553221) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 1135033560538775654) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9371927886321861476428) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 936845489449074708) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 981886979388424197) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414197357163397146) (lf 123152819290156) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 811075) (lf 1022405085738827788) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 107764757430340) (lf 3195173) (lf 3195173))) (node (node (lf 846764701211852940) (lf 1035947767908483077) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5436416069) (lf 837768494254080052) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1022425977802244128) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408215))) (node (node (node (lf 565253) (lf 98966650806324) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1035927980457377846) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 9371864826031473524794) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 7969633027961332547596) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140973581) (lf 126452763508782) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 98961684070444) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980386013) (lf 1026940568519524436) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 120958896750614) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 112155823800325) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309471) (lf 981884780365135918) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229124) (lf 1022405085873045518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 972891880533196880) (lf 3457327) (lf 3457327))) (node (node (lf 105014032031895) (lf 1135032458745249799) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663051) (lf 8486466143189543338036) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 103365233893414) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 335889) (lf 125354929856612) (lf 335889) (lf 335889)) (node (lf 1351139264859291684) (lf 1008918477321011276) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12618104419557713788998) (lf 981886980865081402) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248886969) (lf 972874285931233292) (lf 17248886969) (lf 17248886969))) (node (node (lf 1204243) (lf 963869285229969460) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 102260219002924) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114554527) (lf 8412724221582542372950) (lf 17114554527) (lf 17114554527)) (node (lf 3293449) (lf 120958091526176) (lf 3293449) (lf 3293449))) (node (node (lf 1270064576834265098) (lf 1135019265209892940) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13624713411) (lf 112157702848558) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1022431474555158548) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 17181671614) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 1144052852743716988) (lf 1335331) (lf 1335331)) (node (lf 59928820162629) (lf 9298194940028278063156) (lf 59928820162629) (lf 59928820162629)) (node (lf 974965) (lf 17181311075) (lf 974965) (lf 974965)) (lf 3342697))) (node (node (node (lf 1646737) (lf 100064484048940) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 1135024764445753430) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1026932871938080844) (lf 14430036119) (lf 14430036119)) (node (lf 2056379) (lf 1044931880103510030) (lf 2056379) (lf 2056379))) (node (node (lf 46732801155093) (lf 918834388467810358) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 119852807913516) (lf 3825655849) (lf 3825655849)) (node (lf 17248821465) (lf 9371972930014716657754) (lf 17248821465) (lf 17248821465)) (node (lf 3293461) (lf 990910676283883556) (lf 3293461) (lf 3293461))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878649892996) (lf 1144039658134208558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811083) (lf 103364428587034) (lf 811083) (lf 811083)) (lf 3227975)) (node (node (lf 88255274414891845003001860) (lf 98966650126382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793800333) (lf 1026920777310175286) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 124808529936464) (lf 2023651) (lf 2023651)) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1026919681690992692) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192777) (lf 9298185933928534933558) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 124809335406672) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 139646432804869) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1144052854421438588) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 9371954907919625748556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 210015244730478) (lf 7969822183543728963604) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 7896026205551422750854) (lf 1008908580172857402) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916399583387) (lf 1144039658134208556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1022418279878557708) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 17181409456) (lf 3211559) (lf 3211559))) (node (node (lf 990895282450497676) (lf 1144034160575987717) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7047094345) (lf 8043699249423435006004) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1044959918857977888) (lf 7584194637) (lf 7584194637)) (lf 3211609))) (node (node (node (lf 1613957) (lf 112160790323276) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 918836589168787514) (lf 3154485291) (lf 3154485291)) (node (lf 981902380672499858) (lf 1035930175722389562) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 139646903238702) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1026919677798285356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843419) (lf 1035951066443415636) (lf 1843419) (lf 1843419)) (node (lf 3260675) (lf 828759098794639386) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 963882479369502796) (lf 10805780629) (lf 10805780629)) (node (lf 105015844192414) (lf 918836583665713198) (lf 105015844192414) (lf 105015844192414)) (node (lf 9003074083391570215076) (lf 1022418280012775438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 140751985311832) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 126452763590758) (lf 12819095707) (lf 12819095707)) (node (lf 6107521035) (lf 8265123228703135580212) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143)) (lf 3375461))) (node (node (node (lf 598057) (lf 10604290160) (lf 598057) (lf 598057)) (node (lf 1351139264859242508) (lf 1135019266887614540) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12618104419007622332438) (lf 1008908578629353530) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153056760913526968) (lf 140752253452300) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1026922976333217836) (lf 105015642841239) (lf 105015642841239)) (node (lf 2089119) (lf 1026938370301657174) (lf 2089119) (lf 2089119)) (node (lf 3244301) (lf 120958896832544) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 119852807913477) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 125351037141038) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1022405086409916438) (lf 15638257865) (lf 15638257865)) (node (lf 3408193) (lf 140752253927494) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 100066161770540) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 837769591886659638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 103366441852984) (lf 974947) (lf 974947)) (lf 3457387))) (node (node (node (lf 7379454317793767374980) (lf 102263507337260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187603) (lf 1035947771666677850) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 1144026463994544204) (lf 53332287348821) (lf 53332287348821)) (node (lf 208915598884980) (lf 5903633724897170210836) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10182981059645284720644) (lf 1026920779524898870) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511025036863824265240) (lf 139646433132588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890961617) (lf 1026943867859796064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 936845490657034278) (lf 3227927) (lf 3227927))) (node (node (lf 14832328845) (lf 1026938371710943318) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1022435873004388378) (lf 1958125) (lf 1958125)) (lf 3440973)) (node (node (lf 8412526037914533249156) (lf 10603888686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 8265105215404137693238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 15235514556) (lf 1859795) (lf 1859795)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 126454441230382) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712327) (lf 8265123229802647207990) (lf 1712327) (lf 1712327)) (node (lf 8389566565) (lf 124808529952848) (lf 8389566565) (lf 8389566565))) (node (node (lf 5033271307) (lf 117656804573228) (lf 5033271307) (lf 5033271307)) (node (lf 12282405043) (lf 123155906429024) (lf 12282405043) (lf 12282405043)) (node (lf 12691760790363645214744) (lf 963882477960216652) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224653501) (lf 7969714097152671875092) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256632912558071889926) (lf 100064618741814) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622761) (lf 117655261069356) (lf 12416622761) (lf 12416622761)) (node (lf 141302345441489) (lf 9371981942711529554020) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277083) (lf 103366442483768) (lf 3277083) (lf 3277083))) (node (node (lf 12684894349) (lf 1135024762902249558) (lf 12684894349) (lf 12684894349)) (node (lf 15503909063) (lf 7527109350565335220276) (lf 15503909063) (lf 15503909063)) (node (lf 1958091) (lf 1022408385615937568) (lf 1958091) (lf 1958091)) (lf 3260753))) (node (node (node (lf 1597587) (lf 10604290092) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 837769596852715574) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 918836584202731578) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 140752723837016) (lf 7986798679) (lf 7986798679))) (node (node (lf 13758505101) (lf 102263507337262) (lf 13758505101) (lf 13758505101)) (node (lf 11363716796102272647188) (lf 5637521452) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 1144026463994773580) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783935) (lf 7305658333195195957270) (lf 17114783935) (lf 17114783935))) (node (node (lf 5972893719) (lf 102263507779642) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 837768490630152238) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 127556100948072) (lf 3391789) (lf 3391789))) (node (node (lf 88521357582479) (lf 1035951066443415557) (lf 88521357582479) (lf 88521357582479)) (node (lf 15638012103) (lf 9371864822732938641460) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 103365099675684) (lf 8389501005) (lf 8389501005)) (lf 3391835))) (node (node (node (lf 1171591) (lf 117658348478550) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 1026922980225876026) (lf 3959808043) (lf 3959808043)) (node (lf 12544182333624451366932) (lf 8412679170193105797178) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577667257) (lf 990879888347234316) (lf 16577667257) (lf 16577667257))) (node (node (lf 14026940559) (lf 837768495797583924) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 100061195714604) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089185) (lf 126451354222676) (lf 2089185) (lf 2089185)) (node (lf 3514795) (lf 972874286870757402) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 1026932871938015237) (lf 14564139161) (lf 14564139161)) (node (lf 2621496) (lf 102262098051118) (lf 2621496) (lf 2621496)) (node (lf 9076870068535266394278) (lf 1044959917650018318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 990899682509619256) (lf 3277113) (lf 3277113))) (node (node (lf 7010483411371519295630) (lf 1144040757645852677) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663115) (lf 8486511179185817124916) (lf 1663115) (lf 1663115)) (node (lf 2089199) (lf 15235252400) (lf 2089199) (lf 2089199)) (lf 3539301))) (node (node (node (lf 1646727) (lf 139648581017726) (lf 1646727) (lf 1646727)) (node (lf 1360147563759845390) (lf 126454441230420) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14564384919) (lf 1035930176393625658) (lf 14564384919) (lf 14564384919)) (node (lf 1024123) (lf 990879888481452046) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 98965107114036) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 981896874993221676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769312) (lf 9371981935014948159574) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211535) (lf 104465417142308) (lf 3211535) (lf 3211535))) (node (node (lf 14698373275) (lf 126450682986501) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 117655261069358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 124807321665558) (lf 893027) (lf 893027)) (lf 3195205)) (node (node (lf 29140078338083) (lf 119857371365420) (lf 29140078338083) (lf 29140078338083)) (node (lf 121510062301381) (lf 8043699250522946633782) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 124809335210040) (lf 679987) (lf 679987)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 819754098831573044) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1958087) (lf 9371927874227233570870) (lf 1958087) (lf 1958087)) (node (lf 7852564533) (lf 124809335308356) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403029131) (lf 125351036813317) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1135032461027147876) (lf 12550856883) (lf 12550856883)) (node (lf 14564384969) (lf 8412697194487219961932) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 103365905383444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171548823) (lf 102263507550266) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 119854284357676) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746396616225063072) (lf 1144052852273938544) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277089) (lf 1044936280431722552) (lf 3277089) (lf 3277089))) (node (node (lf 14832279693) (lf 1008926172358901850) (lf 14832279693) (lf 14832279693)) (node (lf 5436416071) (lf 8264979113515059462196) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 124807187529760) (lf 2056395) (lf 2056395)) (lf 3473749))) (node (node (node (lf 106501) (lf 10604306478) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 981884784928833590) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 8486421110491804434490) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 5903597691702104670220) (lf 2023655) (lf 2023655))) (node (node (lf 10671480971) (lf 119852807602181) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447589) (lf 819754091852234796) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 1026938369496236116) (lf 16980353243) (lf 16980353243)) (node (lf 17249067233) (lf 936845489583292438) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825475609) (lf 1144016568389681157) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 98963563118638) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 1044959917515800588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 140750643134532) (lf 3359023) (lf 3359023))) (node (node (lf 10805829775) (lf 125353251962980) (lf 10805829775) (lf 10805829775)) (node (lf 14564335817) (lf 98963563380788) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 1044959919126413348) (lf 15906676941) (lf 15906676941)) (lf 3539291))) (node (node (node (lf 204807) (lf 123155906297861) (lf 204807) (lf 204807)) (node (lf 102266058326154) (lf 112160789921868) (lf 102266058326154) (lf 102266058326154)) (node (lf 1761367) (lf 8265123232001670463546) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 104465416945676) (lf 16443580633) (lf 16443580633))) (node (node (lf 11879587985) (lf 98964972666932) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 1135007169977434156) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698602655) (lf 8265123247394833252438) (lf 14698602655) (lf 14698602655)) (node (lf 3211529) (lf 828759099197292576) (lf 3211529) (lf 3211529))) (node (node (lf 1270046982567772170) (lf 112157702848517) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1597507) (lf 963882476215304238) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 103364025933844) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 120959433932868) (lf 3391803) (lf 3391803))) (node (node (lf 1297089471455625232) (lf 139646903238768) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388921925) (lf 9298185932829023305780) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171728) (lf 124809066709080) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3211625))) (node (node (node (lf 1646725) (lf 98964972404780) (lf 1646725) (lf 1646725)) (node (lf 1450128) (lf 1008923974879150166) (lf 1450128) (lf 1450128)) (node (lf 14430134423) (lf 963882476215369804) (lf 14430134423) (lf 14430134423)) (node (lf 2072827) (lf 882802293517877262) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 1144013269854748679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 112157702848556) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 1008926170815397978) (lf 17248821469) (lf 17248821469)) (node (lf 3195157) (lf 1044931881579905060) (lf 3195157) (lf 3195157))) (node (node (lf 10805797005) (lf 9060614228) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 1144034160575987758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007727) (lf 124809334931478) (lf 1007727) (lf 1007727)) (lf 3342661)) (node (node (lf 55528894308389) (lf 10604118060) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301325) (lf 9371864823832450269238) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 124807724630084) (lf 2007267) (lf 2007267)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 963869286907691060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 9371954895824997842998) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 124809335324742) (lf 2007221) (lf 2007221))) (node (node (lf 11476885643) (lf 8926396460) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1144040759793533030) (lf 1482805) (lf 1482805)) (node (lf 1558312547387064394) (lf 8412724216084984234060) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141422) (lf 972874286468104212) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7895918115861830975622) (lf 981886982408585274) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559987) (lf 1144037459110920236) (lf 105016045559987) (lf 105016045559987)) (node (lf 811043) (lf 1022407284762116108) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 114361827197008) (lf 3227941) (lf 3227941))) (node (node (lf 990879889287708812) (lf 1035947770123173978) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5973286981) (lf 9371783757939645825076) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1022431475360464928) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 1155205) (lf 100066162417718) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 100066162245686) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 981886979388637242) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 5903624713299868942348) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731791) (lf 8926396462) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 963869282075574316) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 119854284357716) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 990906277297782806) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 112159112200268) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866551) (lf 1008906378532012078) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229092) (lf 1022407284896333838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 120960239140944) (lf 3522863) (lf 3522863))) (node (node (lf 10671579287) (lf 1144039658604183652) (lf 10671579287) (lf 10671579287)) (node (lf 5167996995) (lf 963869283820683316) (lf 5167996995) (lf 5167996995)) (node (lf 7584211047) (lf 124807321796646) (lf 7584211047) (lf 7584211047)) (lf 3473761))) (node (node (node (lf 598033) (lf 126454441230341) (lf 598033) (lf 598033)) (node (lf 11068532857727317475340) (lf 1026932875830526028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419557713788950) (lf 9371927876426256826426) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248755897) (lf 120958091362316) (lf 17248755897) (lf 17248755897))) (node (node (lf 1543675923) (lf 981883680853491717) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 963872580610506796) (lf 135802505339063) (lf 135802505339063)) (node (lf 2089175) (lf 1008923971792142422) (lf 2089175) (lf 2089175)) (node (lf 3326217) (lf 1044931881311469600) (lf 3326217) (lf 3326217))) (node (node (lf 10671579283) (lf 1144026464464650316) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 1144026463994478638) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1022435872601735188) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 140752253911108) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1144052852877934716) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9371981916323250487348) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 17181728944) (lf 958563) (lf 958563)) (lf 3359083))) (node (node (node (lf 1384601) (lf 100059182366727) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 1144031963700510806) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1035940071327039564) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 140749300678670) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 100064484294710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655833) (lf 123151745450028) (lf 3825655833) (lf 3825655833)) (node (lf 15101272225) (lf 1035947768579670106) (lf 15101272225) (lf 15101272225)) (node (lf 3326229) (lf 1044956070835716132) (lf 3326229) (lf 3326229))) (node (node (lf 12684845205) (lf 139647037456468) (lf 12684845205) (lf 12684845205)) (node (lf 1630279) (lf 126451354222638) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 124807187480602) (lf 811051) (lf 811051)) (lf 3293511)) (node (node (lf 125906229436579) (lf 100066161770542) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306960629901) (lf 100063075008566) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023635) (lf 118759873077336) (lf 2023635) (lf 2023635)) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 8925855751) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 1035926880945750068) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192721) (lf 9371972910223507357750) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1044959922079203408) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 139646903238700) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 98959536537644) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853203) (lf 1026932872743518284) (lf 14832853203) (lf 14832853203)) (node (lf 1720444884832141422) (lf 990893083023835156) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1253401) (lf 1026922976333217797) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 126451354222636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 103363489062924) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 107764891648068) (lf 3227943) (lf 3227943))) (node (node (lf 990895282853150860) (lf 1144034160575987719) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 7047159881) (lf 8265060178308352278580) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140752723378208) (lf 7584194605) (lf 7584194605)) (lf 3227993))) (node (node (node (lf 122887) (lf 112160790339660) (lf 122887) (lf 122887)) (node (lf 3020251171) (lf 102265185271866) (lf 3020251171) (lf 3020251171)) (node (lf 48933972369429) (lf 102262098264122) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249001705) (lf 792716007184711692) (lf 17249001705) (lf 17249001705))) (node (node (lf 5436088337) (lf 139646432821255) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 98963563118636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114603739) (lf 123152819290196) (lf 17114603739) (lf 17114603739)) (node (lf 3293443) (lf 103365905432602) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 963882476215304199) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044470) (lf 102260219002926) (lf 139650796044470) (lf 139650796044470)) (node (lf 65427989127207) (lf 103363623280654) (lf 65427989127207) (lf 65427989127207)) (node (lf 3506485) (lf 127558114213992) (lf 3506485) (lf 3506485))) (node (node (lf 105014031999119) (lf 126451354222599) (lf 105014031999119) (lf 105014031999119)) (node (lf 1679563) (lf 8486484157588052852788) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 1044959919260631078) (lf 7449927727) (lf 7449927727)) (lf 3391845))) (node (node (node (lf 79791760605869320014184452) (lf 10604118023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1360112928808026126) (lf 1144026466142371916) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14564384979) (lf 9371954898024021098554) (lf 14564384979) (lf 14564384979)) (node (lf 1153056760913395896) (lf 792716007318929422) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094675) (lf 1026919680147488820) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1035930175722176556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465285902494) (lf 9298185951520720978006) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3260685) (lf 990906277968871456) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 119852807913479) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021443) (lf 7516880942) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638241481) (lf 1022408384944848918) (lf 15638241481) (lf 15638241481)) (node (lf 3473729) (lf 1153049061244076102) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 102265185058860) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531337228) (lf 8264979114614571089974) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974931) (lf 124807187726392) (lf 974931) (lf 974931)) (lf 3285391))) (node (node (node (lf 1138699) (lf 112155286667269) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 119857371545690) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 8043744298613848326220) (lf 53332287348809) (lf 53332287348809)) (node (lf 208915598884972) (lf 6789077440436839301140) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12147925139) (lf 1035927976698888197) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 981902372551442476) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345474265) (lf 9371972933313251541088) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 120958091575334) (lf 3277079) (lf 3277079))) (node (node (lf 14832607387) (lf 1026938371845161046) (lf 14832607387) (lf 14832607387)) (node (lf 12027736550504451858438) (lf 819754093865517108) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941731) (lf 124809334964250) (lf 1941731) (lf 1941731)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 117658348077102) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 8412679167994082541622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 127555966140515) (lf 1859763) (lf 1859763)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 10604118062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730823) (lf 8412697182392592056374) (lf 16040730823) (lf 16040730823)) (node (lf 8389566549) (lf 124809066823768) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812062219) (lf 119852807585797) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 1135030262003892320) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 9298122895628379537484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224522429) (lf 792723704303091732) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10256777027746147745798) (lf 1135007170581987382) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1144031961552699436) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 1144039658134306916) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 104465954111544) (lf 3178785) (lf 3178785))) (node (node (lf 14832377997) (lf 1144031961552699397) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 837768492375031860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 124806382223392) (lf 1958059) (lf 1958059)) (lf 3342673))) (node (node (node (lf 1597603) (lf 10603560967) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 918834390145531958) (lf 11879653543) (lf 11879653543)) (node (lf 5839167571) (lf 7896125300132025040954) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 127558113624163) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 112159112134702) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447603) (lf 117653515911212) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305051) (lf 9372081008709192351820) (lf 15101305051) (lf 15101305051)) (node (lf 17114718399) (lf 828759098526203926) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214797333) (lf 102263641997370) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 918833285130780718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598382910851810972958756) (lf 1022431474018287628) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 17181425840) (lf 3440941) (lf 3440941))) (node (node (lf 105014166282391) (lf 1144037459580928096) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399365) (lf 981883680853753908) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 124807187562532) (lf 8389500973) (lf 8389500973)) (lf 3440987))) (node (node (node (lf 1237127) (lf 119857371365381) (lf 1237127) (lf 1237127)) (node (lf 3154468875) (lf 1035930179480633402) (lf 3154468875) (lf 3154468875)) (node (lf 12544308436063486623764) (lf 8486466146488078221370) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248985321) (lf 792723703766220812) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805715085) (lf 918833285130780677) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695334) (lf 963870381587218476) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1843359) (lf 1144040757645852756) (lf 1843359) (lf 1843359)) (node (lf 3547567) (lf 140749300776986) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1269787) (lf 1269787)) (node (lf 21475295264) (lf 1135009369000722478) (lf 21475295264) (lf 21475295264)) (node (lf 9076843046387410583718) (lf 1022405086275698708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 990910677626060856) (lf 3309881) (lf 3309881))) (node (node (lf 1318945) (lf 1144040758250029158) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 1008905280094470196) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913489) (lf 124807724531780) (lf 62129856913489) (lf 62129856913489)) (lf 3424615))) (node (node (node (lf 1187973) (lf 139648581034110) (lf 1187973) (lf 1187973)) (node (lf 11879645328) (lf 10604118100) (lf 11879645328) (lf 11879645328)) (node (lf 119311441649815) (lf 9298194943326812946490) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 792723703900438542) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 1135006071070359604) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1008918473160097836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 1144031961552912470) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244303) (lf 882802294994272292) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 126452897726548) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840311491) (lf 1144031961552699438) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 1022425977131155478) (lf 893003) (lf 893003)) (lf 3227973)) (node (node (lf 55528357404707) (lf 123155906297900) (lf 55528357404707) (lf 55528357404707)) (node (lf 130306155323589) (lf 8265060179407863906358) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 140752723574840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 837768497341087796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630351) (lf 8412724203990356328502) (lf 1630351) (lf 1630351)) (node (lf 7852433461) (lf 1044959921273897028) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403045515) (lf 125353251864620) (lf 10403045515) (lf 10403045515)) (node (lf 12282388643) (lf 1144039660281905252) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 8486484170782192386124) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345000124) (lf 104465417011220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488019) (lf 963872580610506757) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414197357163462698) (lf 1144034160575987756) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 827491) (lf 16845865059) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 140749837828152) (lf 3326241) (lf 3326241))) (node (node (lf 14832607381) (lf 1026940568519524357) (lf 14832607381) (lf 14832607381)) (node (lf 5973286983) (lf 8412553066105004310580) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 124807321747488) (lf 2056363) (lf 2056363)) (lf 3490133))) (node (node (node (lf 172037) (lf 98966650126341) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1008906382693105718) (lf 12416524453) (lf 12416524453)) (node (lf 6107586579) (lf 918836586081779770) (lf 6107586579) (lf 6107586579)) (node (lf 2023639) (lf 792711609138135052) (lf 2023639) (lf 2023639))) (node (node (lf 711647915559436422) (lf 125353251864622) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447573) (lf 837768490630152236) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218701) (lf 1144031961552699476) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 120958091444246) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 1144013269854748718) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 140752723214348) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408175) (lf 120959568052294) (lf 3408175) (lf 3408175))) (node (node (lf 12819112095) (lf 1135032458745249797) (lf 12819112095) (lf 12819112095)) (node (lf 15638077641) (lf 1144013269855010868) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 140752723410980) (lf 16980484301) (lf 16980484301)) (lf 3318163))) (node (node (node (lf 204805) (lf 123155906297863) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 963882481047224396) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254343) (lf 8412697184591615311930) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 882802293383659532) (lf 16443449529) (lf 16443449529))) (node (node (lf 14027071633) (lf 98965106884660) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 1144014369366392876) (lf 101717107957911) (lf 101717107957911)) (node (lf 2089179) (lf 981902374027870294) (lf 2089179) (lf 2089179)) (node (lf 3227913) (lf 103365905481760) (lf 3227913) (lf 3227913))) (node (node (lf 1270064574753816586) (lf 112159112429644) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 981896874993221678) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 124807187431444) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440955) (lf 120960776110168) (lf 3440955) (lf 3440955))) (node (node (lf 15100813471) (lf 139647037456496) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 9371972909123995729972) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 15235514544) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3260777))) (node (node (node (lf 1253521) (lf 98965106622508) (lf 1253521) (lf 1253521)) (node (lf 11879645328) (lf 1035945572643422294) (lf 11879645328) (lf 11879645328)) (node (lf 118211661586583) (lf 981896874993287244) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 891809492772634638) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 837769595174993974) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1144026463994478636) (lf 3825655861) (lf 3825655861)) (node (lf 15101304993) (lf 9371954915616207143002) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 140749300858916) (lf 3227925) (lf 3227925))) (node (node (lf 12684894363) (lf 138547391594580) (lf 12684894363) (lf 12684894363)) (node (lf 1026930679425286276) (lf 123152819290158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909387) (lf 1022405086678351898) (lf 909387) (lf 909387)) (lf 3162439)) (node (node (lf 55528894341157) (lf 138549069316140) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 981884780365381686) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 108864268427334) (lf 2007251) (lf 2007251)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 981883685417205812) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 8486529194683838267446) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549861) (lf 1044959921408114758) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624369291) (lf 138546786959365) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 138549069316208) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558312547387064346) (lf 8486511192379956658252) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141422) (lf 120958091427860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7896026202252887867526) (lf 1008908577555300357) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559979) (lf 125351842578476) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 1022408384273760268) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 118759873708120) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853200020) (lf 119855828041818) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7047028805) (lf 918833285667848244) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1022435873407041568) (lf 7584194661) (lf 7584194661)) (lf 3473751))) (node (node (node (lf 1220741) (lf 102265185673274) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1135007172259708982) (lf 15637881001) (lf 15637881001)) (node (lf 14698569923) (lf 1008908577555513402) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957263) (lf 9060614190) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 981883680853491756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232520908) (lf 1135026961187029076) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 140752253534230) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 112155823800327) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866527) (lf 1135007169977434158) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 1022408384407977998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375413) (lf 140751448440912) (lf 3375413) (lf 3375413))) (node (node (lf 105014032031887) (lf 1144039658738401380) (lf 105014032031887) (lf 105014032031887)) (node (lf 6107537483) (lf 9298122882434240004148) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 1022425978204897318) (lf 8523751535) (lf 8523751535)) (lf 3490145))) (node (node (node (lf 335897) (lf 126454441500774) (lf 335897) (lf 335897)) (node (lf 1351139264859291660) (lf 1035940075085283404) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 103367511405016791359471638) (lf 8412724206189379584058) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15638143161) (lf 140749300662284) (lf 15638143161) (lf 15638143161))) (node (node (lf 1812111379) (lf 981883683739484212) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 981886979388424236) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761439) (lf 9371954913417183887446) (lf 1761439) (lf 1761439)) (node (lf 3178765) (lf 140749300826144) (lf 3178765) (lf 3178765))) (node (node (lf 10671579275) (lf 1144026464598868044) (lf 10671579275) (lf 10671579275)) (node (lf 14161600707) (lf 119852807913518) (lf 14161600707) (lf 14161600707)) (node (lf 13282128667113555558440) (lf 124809334915092) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 10603577388) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 1144013269855240244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 17181311099) (lf 958547) (lf 958547)) (lf 3391851))) (node (node (node (lf 1646745) (lf 100064618266668) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 1008926173902405722) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 112157702914124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 120958896685070) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10182981044251920580612) (lf 981884780365135877) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825639465) (lf 125351037141036) (lf 3825639465) (lf 3825639465)) (node (lf 17248821457) (lf 9371981937213971415130) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 140752253648932) (lf 3162391) (lf 3162391))) (node (node (lf 14832328853) (lf 981902372551442437) (lf 14832328853) (lf 14832328853)) (node (lf 12027664485213765386246) (lf 1144040757645852718) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 124807321698330) (lf 614443) (lf 614443)) (lf 3342663)) (node (node (lf 810740302977712260) (lf 102265185058862) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898132676) (lf 1144014369366638646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 124809066807384) (lf 2023603) (lf 2023603)) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 119855827861509) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 98966650617908) (lf 3825541157) (lf 3825541157)) (node (lf 12396644407632368042000) (lf 9298194941127789690934) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 140752723771472) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 139646432804871) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363446580124630417428) (lf 100059182383148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853147) (lf 9371972922318135263308) (lf 14832853147) (lf 14832853147)) (node (lf 17249067255) (lf 120958896734228) (lf 17249067255) (lf 17249067255))) (node (node (lf 1677910037) (lf 1026922978548154426) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1144040757645852716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 124807187365900) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 114361961414736) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615255) (lf 1144034161180262490) (lf 88521357615255) (lf 88521357615255)) (node (lf 13490512069) (lf 8412634130898297126964) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1022408385884373028) (lf 8389501029) (lf 8389501029)) (lf 3277145))) (node (node (node (lf 188423) (lf 10603888645) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 963872585442574394) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 1144016568389894202) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001689) (lf 792718206208000012) (lf 17249001689) (lf 17249001689))) (node (node (lf 9731956877) (lf 139647037456430) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 1144013269854748716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101288607) (lf 1135030259721961556) (lf 15101288607) (lf 15101288607)) (node (lf 3326211) (lf 104465417060378) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 963882479503720524) (lf 14563877013) (lf 14563877013)) (node (lf 1144019321196298398) (lf 963872580610506798) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 57731273252903) (lf 1022425976594284558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 17181671600) (lf 3522869) (lf 3522869))) (node (node (lf 10671546511) (lf 1135033558256893957) (lf 10671546511) (lf 10671546511)) (node (lf 14698520779) (lf 981883682330198068) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 140752723427366) (lf 8523735087) (lf 8523735087)) (lf 3424613))) (node (node (node (lf 1187975) (lf 10604306544) (lf 1187975) (lf 1187975)) (node (lf 1360147563759878182) (lf 119857371365460) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 119311441748119) (lf 1026922977138868282) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019664322756792) (lf 7305586271203111387150) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013707411) (lf 1035926877187244037) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1144016568389681196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 9371972927815693402198) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 1153035864554209312) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 123154362794068) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 139646433132590) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 124806382141462) (lf 15638241449) (lf 15638241449)) (node (lf 3522881) (lf 140752254009424) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 112160789856300) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 8412553067204515938358) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 124807321944120) (lf 974899) (lf 974899)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 5637505029) (lf 1006739467) (lf 1006739467)) (node (lf 3691405347) (lf 1135026963469008986) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348761) (lf 8265105227498765598796) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756268) (lf 792718206744870932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12147957909) (lf 1035927978779656246) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 1008923970718318636) (lf 12416639157) (lf 12416639157)) (node (lf 141302345474257) (lf 1035951067114553440) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 1044931881714122790) (lf 3326231) (lf 3326231))) (node (node (lf 10805747853) (lf 1035945568885194757) (lf 10805747853) (lf 10805747853)) (node (lf 12027736550504384708614) (lf 8264961099116549947444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941707) (lf 140747823931418) (lf 1941707) (lf 1941707)) (lf 3490125)) (node (node (lf 1026919682362613892) (lf 119857371365422) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854107422429315212) (lf 8486466144289054965814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 127558584074344) (lf 1728691) (lf 1728691)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2044396505585fe0af26dec2191b794116822805ca0a734243ac47a38f4620443d884e29f8f3f1c1eb5051851a0b92827c06700d6099a826c7e70f811ad601e86b48d9f1fe4367805c8e1f1e1c0e687570e1d412e3df87fb100d412609b807aa07b40f424346f78ffa1bda3f7c8050fde179a368c6d100b940ee0e6903b0df5122624480f70f361bb63ff86ec89130e54244504780ba027c822d0390d99410e06a81068db304e4089415382a61b623a1c7fb0e85410630687f18ff61fc42f3479d8ff21e7281fc7070dc71ff4371503d8f3a40ee3fc870aa0731ffc36c50378286033403d5035875a1962819c0cf00f540c636c87ff0df11b4636880f70fba1bc27ddc48900ba3eec3cf502f8466099a38ac6e70ff21c524dbc9b5136e01ea816cf6f068940ae0a2807aa05308fc1895027824604c422a46779ee6181c2b38676a04b1d543b087aca04719bc31985c10d513d9e3358f668d3719a434d500da01a1aa23cac7fb0f293de62db86211ef14086068807aa03f1d843aa47c98fce1f22407c80f0e961a5e33386970bbe0c3a80ec7b309c9406e68488009f9319ac7e450198856125280bc5890bf6129280ac54d0b95404e1de83f6878f0eac03d42938ce610dc192843905220a4c1e347018ffa1c02808cfbb00b910de33985910492092c21b47478f5e1d1a807c42b08a91b263648722a01316dc804500d8bee0c7a3edc7db0af1200e33286210d311b0636088029faf19a41db85a51fad402633487a520123f92805c1591ff940263d186950d92174c33f500790221e8a7f2c6690932125c2b78fe4a00b199c34d43238ce60c8a3dbc349100620143ad47a58cca203c40986c90d8220043d290048d8b1b143db50058932125c2b385d70ced400e071811aa00316dc7fb4fff88f611527fec673051a0ccc190426d9f821cb2134c26d00e209a27fdc72304ad3fe62df8ff78cce188c34b4ff58cce19dc39a8ff38cce187c2dd86969fe314642e183850c6e15227f7c5a50d03181c3404fed8456089429a47d58d921f542bc47d78af2097c3eb88050e5d3fae28c851d041d1eae36287aa9fb319cc7ec43c9900a1e921e3c3c9078e00a27f4c69519c333843d24fe78b3a203c36487df0b953f962ee86949fc7146c28e80288efb1f9c3be4fe18b963f7e40188050fc11ad635a86e301550b2617a82c902420d2a7eecf6d0fbd3f6e2ce8fcf0b961cb440887de9fb30cb43484fd790261b043d2880f0d92200433b85d709293f562db86949fa7145c30b85ab0a693f4620a80a90825044631d811105cd1cd67e0880e8d8f1b1c39a47338cce1cca398c7310f8f1fec3e34fcf8476097a7bacf750af13f3620a85cc9f970324137473384761a72361c5790f521f9c3ed469d8d3a205c361873304bd3f2613e830e8d2b199c34a4fc78f4620443bc4fc5848a097a7e1c7a31f8320444004fbf8fce1cca7dec0db02010836024820c9f771f7436842c1807208940ec81fa856f0adc2f882c09f730124113820c9f6f1bb40a9c7ff0e1105460a9800702a1037e07080df0c013ed6143831e9f67044c31d81149f630a14173446388ba118c3004faf81d6128c21d4fad806e04f403d4fab83b207e27d4c61505753e9e2d685609f4b170c238c3bd0b2511ae238846b0c013e8e1848f9f8c2a0afa389c7ff0e253e6e0a081d080030024001800100ba0ddc365876f8ffa1dba7c3c6c90cff200433f4f818cda16ac30b868c9ed30ebc03d45658aca19fc40086c90e961fb418785750bcd15962b285690bce0c3c7a5c7f10ff61d3a73bc06f0921114e213847b08a53426408874a99eb3e5c2714ce18d82204a662c50f0c1a168c7c34bd1850e0afa5bac7a308520d7c364878908851d36548874d09a233d258ec47b09c51d3658e8cc51a12342c333874d1ed21e9436088131f0126f628b85328e9b2c743a689bd18c90c8e19083230be2160434849bd952205646858cc51a122f443368ce10d921c8c7a581af03322dd404d861104761a442ca82568e9b342c5488b1d198a34247cd88130d821d345e88667137a08fc7cf830f062606bc0e181c104fa0a0c0a58edb1cee3acc05a8121020a02ac7d0c6fb0ff21b9a7cfcb1d1a1633146848bd11e953e5631d860097a3199c196832f18ca2f4411f8277061e1d343a986c10d8a204c3d586990d3617747ca4cc58b4e342c67086c91002199c662867899c32a4468587a3101e33827cdc6671f033e0434d4ce18cce134467a84d719c218842158f9a9f3b19b42d783bf0d2217bc2524f9b8d2a3e562b784949ed3199c2568cf51ed23e523afc6c70ebd3e661d486589f2f3db43d84f95895a12d467a8ca1076e1252662c60719893e4e33e8569061d3e4630485a70cf13e2e3338f8b0d9220047c2874d0d82204c34c869b0ba6158c33c4f85862217647c24f8f90263e36402874c9f17199c3a5880f0622177c34c4f8984ee0c3a7c3c1ef0a513e1618985690cf13e0e33387a30f4a1b243608801102619dc2b186949f0316fc5ba4f7f8dc61ff43c14f7d8cce1a6440986c10f4a0edc2d48f7b0bc212527bdc6670b7e08ec7bcc6971eef15e44098f75900a1f5a7b9c669085212527b8c5bf068a1a5c7b7c7591edb20444074f6b8b4e19f27b4c42919893d9e3118698887312942ff8324886f129421b843900513d96037807504e1) (q (ReplayFast.packedGroup 6 0x189c3f850f3850e0c82878c54b0a8943be304867aa1db1b4c40050eb8d9e1b9a7ffc4271ffd43a609c8118a1cf1cfc2f350e58a9614d23f9c57b0b021fca871c5e90be21aa42c3831ea1c301bc21150df850e0aea86ec1350225436e2d6836ea1b3181c7e08fc30ffd435e0b282929f2f188423d86991f2e139286ac3bf09561292869c2870c0143463d588190d31433e25a8690a19b0cb41914f8388523e0a85fc62d217d432e1aa836aa19319e4863c7350d29430e30787f09f07181c33b8f83092a204c86150c59eda1254861c56f0d2943062a58658a17f156485a50bd8f56125a85ac5430a8e15ec7f690b5041942ee39a8678a17307740fb50b78f1e202a85ac1d90a6942ce2d0847b0c16109c1af844307ae40663be878c895f12bc80c50b18b8218cc1d183b10a8542be259868aa15b08ac10650ab87921252854c6150611429e1b0875700b942962d586170d15428e04884128a67157429943698b5a0da44de50a18fde204a821c5ab2085427e1af8f6aa13b023c057509b86560cea84cc6111f25425e11b8560a03b11ec33b901ca12b0ca4192509384660c22848c5610cb120162d088049ed73dac3ff508f90260f243ff508d8b4e19e233bc3c90d8219da845c35f08f6109c3058442a1131adc3725087865a0cea838c6f70d7d410e30b89bca05312cc34750198b5e1a2a80bc3b70fb54036221878f0f853f062d286789f5f3f0c33c4f938b5e12d43454f89876e12527c2c22d03fd3de6308865a9ee308d42b04f6b88861e2c3d3481181c6044a402c35f0a451ffe1db8f728ffb183483847fb8cce3de234ec6670d39159633285648ff319947c94091808a024233bc6650ced1fde3328f848feb199c7b845338a2e14ca3f9c66f20191cce2df8732887319cc21c47ed8cd63e223f3c03f20851f963338fc08fbb19ac81447db8cd240623e7c6651ed51ef62dc8fce88bb11747d743138cd60c4a291c50f0a4503d601780f483e700c40f941f1806207c21b1c03306c50d86019836086cb00cc1b2409f805a027a050c02d0141041e01f8106821300fc0844105807e041207cc02f01f102ae01e80aa840f010410342098082082207dc02f01f503de01780f686f3010c1bc437b80860dea1bbc04306ed0dfe021837e86fb010c1be46998cce1a622a0c5110a811c9640287248f7320143de46d390221b4a3a0c8110e811aee3ee86ba8ed31f743b446dd8fba1b723c2c7dd0f9d1dce3ee87848d731fe435c47678ff21d9a38ec7f90e391bee3fc86fa8ddf1fe437747618ff21dca39fc7610e7d1cae3b0872a8f1f1ee43c7477f8f721dfa3e9c7e70fb51efe3f387e48e731fec39c478b8ff61e2a3b6c7fb0f7d1d5e3ab876c8fa31d5c3e947878eae1e1a3bbc7570eed1ebe3d787d08e3f1ebc38f47178f5e1c5a35bc7ff0d6d1d963ff87648e071ffc38140938ffa024a38cc7fd0e31179e3fb85e68fb31fd42f346d58fe6179a369c7ed0bcd15e63ec857880bb1b5402e46cd8da60172365c6cd00b91afe365805c801b1afc00646bb8d76003235ec6bd00191ae635c800c8d6f1adc006430f8cd60c3a188c66b062119f6332867c893319a424c44958cd2125224bc669092d126e334849a8a4b143c29245278a1e149a294c50f0a511b6602386d89f67011c7d95003844a08327f6c5171fd93ef601b8fbc9f6b011c8014fab8ce63ed27cec2251f55083e024820e842301241084215809208521c3c04b070d1aa633786a88427012410941f9807207e2193c673064d129633884a4895312a47ce468f8cda1a3a2a4c5190a9104560238114822f011c08b411b808e046a08cc047023102be02280ae814f00d40534101806e0402089c047022514d628b85348a73145c29c45478a32151a2a2c5190a89150e28c854283ef00e40fb41ff807207fa0fdc03903f507f601c81fc86db00ec1b6436b80760daa1b8c03b06e10dbe01d836e86e700ec1b9431f8ce60c7a190c67306410c9633983249f2319947c845378a2e14da29dc5170a751a4633686908d1b19b4346468b8cda1a2a7f5c671202d1ace0248fea81271acc0064091815e02440498592a10b017407a86ed0d99420e1c3851b06ae1802840c60101da026283fc58b049609243008435886610d401440998b160262244c12b0066122204cc58901323f8a83ec2e503820ba283bc5ed0be619627ccc5a303de094a331c61f0c42338a330c30320ed14ce3098f990a650f1633085e90cc502b61e280ad013141ee09c81370cb917de2fb85f120f3196432d8145061141de180807aa0bf011c02482ea821718c4181810b05cd1d563aa876120bd3e1e3328f86a0e714442de862720e541d6122880ea0e708142a0480f8b7e1d2e332880e8d931b243a550718a1e1eec39b85250542152c176865a8cff18142cf86650cfd41be302859f0cf3199433c47298fce1ca26eecd4f1b4e0a6c6ee506d865241ae01b80390c2a2f42834c6290ac9419e380814ca0cb09147e4467b8cca19ea7c4c2451f113f062158496901f19e47e0880e9f0f3e1c3a55063901a1d7c1a24489887e122282dc1ef20b5415630a9054a0c319ac122830ea0bf206c7f947c18f821f9c39d505d847e3f2282dc60d0a1e168c11d852504a641663df87fb0e4d0b1e13a82ef058d415e7df87509e973d2c2f35055806e00e414290548e5b) (ReplayFast.packedGroup 6 0x8dc03d4e0b823e45ec7055273833e44c2938c1a303a149be03f80b3015549b68e18114a4d706c492c42d585aa0b34300486590ce219403d51938086464a931c011002e01ea007c00f002a01ea0dac1b524c549468e19250a4d30fcc1b542b382020aa41598600a4cf170c2a25265824e45f2931c46524b149861d6813908ca124292fc225241149760388079014e00841b546d1805e1b4292dc1b72139496609c9130a4af08fc34b52558c460bbc8168694a4a71144083425b81ae0a6c07a425184a215a412d452f8a5e0b02928c13908ca0452073c46d01ce045273bc0731ced493e107801f015d075610c81d503e53ede0e68fb701ed3da60688f68a2ff0e9c8bf524d9a4e1384694524b9c0e13847025249811e3f8a8b0c0b522c1491e6bd84e11af1491617f9212a487160c2c48065008a012c02f84230825490602380e31fc6055c0894e1d9a8e04ac6cb4e0f823e382e06a81049b7b1efc3d44dad9c16383c1c98e1c9b3f367c6de8dac9aab04bc0938d54a47f02fc04580aea47b02e4040809ea47713fc8d152399be613846fb4d9f844208746cf4e0b87360e5c7055237817202f4693523587e60dc2919c6e7015548c615892129ba3010401e8d369b63374410e8db088c30e8c230522f9aaa13846a9522d81ae1222915c0b90102027c0a9c1530399484e28b851d242548a609081069acf010c01f8d66a44f17cc2fd840508ed48966cc8e1b09c238820fdc5170a3a08c40fd4d919b2210fc6cb52238856125a910c5170a360dba90fc7af0d99118628c851b08c20e1a90ec2ed0689486e7128e1f09c2367290cc3e5074e0db290bc3a701960fa421151a38196468a90ac5f30bfa146428e8075028a083c17450358be617b41d79034a42708bc0fd5211844e083a907c5170a3201dc03a856082c7185c348415f82c6057c014447586a20dba237c46f08ea1802906c7090dda03d2905c22904213ef60998fbca41307640fb431f8522092418f50ad8a9242b42a152078a7608c44de51198c5a446430046418c82192c300429382ca12ac14951e786be479a902c22f03fd480e31882e6a40307bc87351ff826a04528fed08d1fbe47b28fdc2750c521b4a8fcc137023147de3108694a24b18c48924fa58a323e92892c673224947d680f881b0d2947ce2a685b523d947c61168266a3df1a542b8830ea3db16742e551eb8fa61b52873c2a104ea439a8f4d04d0f51479e29183d70f871dfc3e151e5846207fa8f1c5b722d9478611f9168a3bf156432f51dd8f56202c33e5053a0a60d128edc66f0c6a47661428600a3af08fc18747b98f721f828eac0cf03a1474e14580fd057547462a68522a39f18c417f8fb0a39b3f7434a51cb82ca472621890d4a20f19cc88351c781ca039c321c64d0c8618028e2c1370cae193c322854505ae045c8e1c0e701ca18028e0c377237f1ddc37451bd803e46ee06091b5834a02ba2c2d1b50d7d100609c8467022903e621f80d501f10fe62bd858507f50fd6200857f07f10f8e1fa83e30b251c3e05e870f083d46e61488249064946661c5834f01ee46641b051b78e160732238c36f06d616b423851b58dee04128d9c02d01761afa295c52b07ce0db28d8c5810b220ff28d7c3af084546b630d853aa3571ddc37f51a986c21d5c37051a79eca12428d2c0d10845468e1f68422a34309bc8cfc07900ea12421f0c3e1084546768cc80f6878b09bc11982350789466e36d80a0a3331d5c37a51978a9a0d8a8cac0870d6945962cc9164a3270e4436751918b32463e304867887df186434843e187c20fbc2c9518d843e00c401f81232021462e11a826aa2bf02fc8af40e981d218028c4c0d501ed461e27d8490a30b16b48c1c6130a69460616c82cf0c0145fe1f2836aa2fb035c07b517b8df245e637680f68e23082438c87108de71c5c3795177858a0754104517580fe02ac3729173a07202828b8c7010dad1a5e7b68d090d2d1d6e3ad87591f1a3db434b516f8bfa17cc174516d8cd645ac3e98751102e1a5a8b5c5db0bc645a634a91679f1e0c3a8b2cfe10cf1458e11781f8854309d417782a085cb18c417251618242455406c86e70df6041a1e3c03b078d457e04580a6a2bb10ec300515b8bbe0c3a8acc0d90209455e05a8ed0a2ab021c0555153817a02dc7305151873238728a7c0c9205d01be03780aea29b3b4c79c84e11e69452e1228262a293030c1334f958ce60a347ca5147884e111a8a2c1350231450e07a86ed0df145062df8694a27f186419582870d1a1604192513d84ea43d289dc28d05cd44e61109010a257181c8465129851a0cd4894912aa26f0a3419a8320a21b1684886513586ae10ea899c3b707b544563189114a263038c08a512f8bba15bc24a512d85fe446a895c635066a1aa2894c587064d449e19d86a8a24b0a3430050c188f2430288ac6152229448e1ad853a8d3b16fc34e51218b8618dc1c28542a23f07bc3068524a23b16fc802511b850a3ea288cc6470a85438e303867a8fe7438c3f9868ca22f184432e511585fe1972889c28505fe0ae2888c59f0b4e2c5a887c429092d44361af8528a2170d0c8844fab86523eaa884c32921e5441e143907f1f55441683f8324a20716b4880c61b137942fe30990bea1ff15cc24a50fd8c5a152287dc133022543e61438324a1ef081412f50f58a22))) (q (ReplayFast.packedGroup 6 0x1efc3af8349025a2db42dc87bd04764b94959821b04c6095c1cd80b7208a4a529bec39b0d9d4dae9a885990d5a181c33c8801200e1ffc25d84c715014bfe11d825282cf059c97f48bd8736107a3a3c577101a1d7c40487bf0e52166445e8aab26ca095c1298349025a02e410f936a8dbf1d1c36f528f872a4a3a9bdc2ef26c93dfe30385990cf220247df8801200e16e43df92e50b9a3dfc1cd8f730aee098c3c1c0b7083e46543c14f7f873610a424d85770776098c05b8f7ea6f3010401e8264a69f0d7c9a7537784d23c8a9bac34506920e6c11180bd025a1c329b9c2ef06894dc680d908ca6ab455409693548acb18a42b2536f8092012c2a4536d828e125a9b5c5770ade0eec98491ed0b9a02841cd9044a6d308143de536783b2083a974c32925d14d96831908ca07f02ac81f81cc82a7020405c8152a6c716b44de5143a28604129b0c0d701e9483606b812724194d7e017803308914d762d68536a6b709a478c53598c363dda9abc54b0cbd4d561cd90eaa6a7144431286d29fb708047ed53518d5a1abc2638a9a8f1f3e7483e46bd8e3e1af239ec78f0e794c96305859b264a20129a7c449226603bc04d8192a69b19ac13e905d0c523d2a9a5c3411e45171e1af860b0a1e0edc2cd904d0efa1f4c40285c707ad444e30a9112a69303bc2235347848a0c4a291c5a3209a1ca4291825706b6026c1fa5345a2ea095a291c5a30a451f0e3e19132a687110c3ecc78f0fb14d062188600a67f009c1b39302a67b18e42a3533b893615dc18952b98b5e4ae2878c72904ad414e82991049f9b3f341fe47318b723efc3df87bd21e247b22a0c25f0e62150299ccfbf0f7e097c2e590f1840243c299bc24520a60c3a99ac5c10c661512999c0dd02011b0e1db86c2a60f4c1c0b451ad879e173229ad1ad0a6a0eac1b55331877a0ff28b9d1730d954cbe0128168a65b03a40b4532b8192029a361c6c3264d4a6e071929aa653026c98453238c160d7c991932788520edc24d53258f72172a991d1e90a514c861af8f2aa54b4a94192531f8b72172a98ec559263718b42a2531983ea00a298bc1e304a54c36981930d06d50d4e1a9836aa62b0d0c1905299a5320172989c6130ab242fc29a8539073e0d442d6836a81d70e6c0755311827e0402987c229041d428e2cb854d23e61ee488f4f478b0e162c2c890a29e8b04e408a4e9d9e8e3a7421f8f4486b30d6421d530da60601e41d5930b83ee14d2984c59d04ad4c1e010843aa60b056497f53038a76481c0fb53019e723a5c21f8f2aa5ff0a341998326a5fb47dc21590ab10254bee8f692f98faa1f7a97bc54b0b954bd606d8114a5cb16e497252d9804e0d5c96c52eb8b2e4bac979c6c922094bc62db9254a5df08ec7cc52ed848a41bc80d8fc8a5d707bc11f8252a5a720042b892d2a5d3129c86b52e784763e447cc91d78e5620328c7d18f20361fb2882c27723ad0f8606583e09eef19cc882458d8cce3dda04bc58d012d42ee2cc90ba890b04ac24242b3827a0aca88cc51922313ede0938fb6a38b14648e2507f8ce641fa841c04b210547d631191f4a5930e7496452b38b324aca972c5990b9549d606c9274a47b036491e52e3824207328b5c56b22d53dae2148f6aa13f182c84f4fdb8b723f6a96cc5c125b140ce023903284b704a412d52e1816e455296fc0b70155494e092925281ef049c07b5175816645d207cc12501f147c606491f088d304e4234452b875e14aa95cc32f257149862789260a4d30ea493452158272485296ec22d03f1455e05b9156a223166488847e7823e1f9a22ec35508b912be35784ae88eb0e7c23a52db87524882801c1d920053e7601c8f9ca3eb47d47e452d98c6642b27bbc5111eee3fca04bc0e9012e05a2960d06323210a2e14592c0a17742ec7fb52d7997a167457a52d5a0a61fb2969cd09061d4b462b1856922d14b3e31c8548a05708cc81552cd845a07da234c469022d4a4e1b5929306dd44060fb910103f14b2e3168542a593088c09886cea58f00cc3b386cf000a0d827bfc0ab1efe107a90fc0cb243d3da611a8f68812b025c04a8592a58b0f2c93f52c381a2462a7f6cfed041d4b061448028a57f034413552bd819e06728bfc35122fd4aee2d283b707ad40ce09a9032a1a719cc86952b9896a0fba95bc16102ba3f8a95ac0c301214ace84692b19fbe1732257c611095d4abe2f785f50cb91e6e8aa80d90f354ab637186f70156001c08252ab8b72098a954c33322114a9e28885b50fa9058e2d58162a54b160434852a390364012950d0230ac1436e86d83fca3a3165c8e8529f83de3b8a705c0d51c15462608f9188a53b11cc08a529b826e0b4c08946e18dc24a663c3841ea52f40e493c521f87d2029a075d21f0aad03a607580e8a52b01fc05980a0a52716b429a5291874601ea91ec081005a02f4090803f0d7e1b2c37b870120720414083814f029a48f4050842b20ba40947c4415382a6028227cc4f903a14a3e808928d8f3e121a945c77700b94a261d383e906d54a1e1e580a0a50b43ac8aa470da0221c340e652838c9218fc8e15179810202ec822927a9f4346ac1bd479b9f420412242c48522f21e6a906d20d03994a061d5836e874b0e941c3527f86a20e7c1b5527d8752124293dc0bb07aa028293cc081014149de1c68376a4eb048481d8106a2f7) (q (ReplayFast.packedGroup 6 0x16321c3c3a1070d3e1e13b86091f0d50ce2ec8678a763109c31085e6a18710a486143dd8a1e4ec21ecc3dd0ace0f62a18c7ed27de4c7aa17c809209a17c28b3c23f0e971d2ca1785d922cd50be34a85d30e9550b63d588190f5a407c8ad542ba0ca081482b825ea8531854801820d04520ae29edc23103f10a461488249064d1f5e11d87d69fcb401c7b68fe4a1cb1a1487285caa683023401446718ce24d02969c5e50bba175c96893db25a619e2a13c615007200dc15e542582b22672a11c61523a603f48b18bd0a843105c2cd93188d731bbc35c804d01e91ede3db908ca83f056453550eb87ee06441fd426d8b7243ac01e826ca83b16441fb541b9e5a148477744e7a836139c05c8256a83702ec12b50c5a00e4312a0cd04d10094e962538165274a2672a0bc5b70b7e2d72a0ac7352009451e23d9146849f15dc12754139fe6291aa08c6212281456e80286990ae2456aa06c42728191b7e05c81c90dbd503e214835f0891503623d84428f870d7c3e190f49e97199c13e8f4b1f913f1e2cb835f076e1ffc20b8fc69f0718847c14fc18b6e4012136c24520de09b41314c3b98763f02875c5b90b2e41bc4048801101a3efc3df8d090ebe3f148a59319263e4d1c1a28349043a02dc2a99155025a43aa9a7c2691e354cb6214934e8d031664340517ba64e3f0c7f74fdfa0ce1baa7d7c27d0fdd3bde40487bf25c9093e12783da98d318448574c679e7e3e1477b4add8ffe47a487a4a4795ba291a632c3a3070d3166317865e98a316942ee85d31f5e3e22623c095265930ee7ef9318985b0ebc8bd4add95ba131c62c4b438b6e4bf256ecc6515ba13446284add95ba135c62390170f5620646164add96862b72616d3c709b631a256ecadd18592e461dd93fc95bb135c6238c3b08f6109c3d8878915ba16bc5c8844306b612d4271841520252e4656e860f25722e4256ecc671686200456e4b4389b631a47b684d7188e18845a1540b84ea183c3f741df83be0ba2a04c1e31fa52d0e8a08b42a80f1b0433e540585de4b0256ec7cf15b9044e08c81130c5e470aa01c6110d1550061d4803b008a030c81553ff9e763a6421f8f2c886f10e42568436a7fb1aec382814ca7f7152c7e953ef8f7e1d429b8c0d50da14cfe9b8905ca23f0edc3e95069885641a22a2cfd324be1512886c5ad267d43d6305910c900b182c40245f18b46447a21cc4ad065a059419285f127de10e22c2c0410b0915e687a85788c6715ec34645438c66150a9fcc41507f94fd619793f4a7ef12cc85253f58966186280cd01907b5115e021803f08ad4fce2d58f16a7e31b2418753ef8afe1a429f6c35b0a96410a9f5cf8d20c12ed664292b917690db61a8836ca7d317847c453e7882e166c2e642cb808200fc16546198c321a3a9f2c5a317954f8e2f0849aa7bf08fc9ef53e187aa054a9efc5b723e94d0e287835f26854f768908a4684ff145413f86d28c3704cc08b45358c3614d29edd2d121914f661228f8684ab08ec12a53d78c6e42d29acc28726b13e1e7c3830ea7ab166433c53d384663eb2867c5af219d4f462cd91ad04a91b0e2d486c2838b011c02281c4a16b26f493f90b4a79f08fc8fa53cd8852109c66653cb8b6e42ea80dc23f2256406c1874323865a0c8a3f9c32d0fe51f963f28ce123ed4f2630c832b220d4f1e2db91f6a78b3e7417450598b2e447c82c8f98a12b18e484a47c18f820a929e1c02500464c328b4c5bf048a45a29e0c4311f290fbe19783eea77f16742cd8ae6a77b1fc43d38494a77734243dd53b98c320cbc34653b78c6a4ed62e286a8a767201c3c58446901f08fc2d3880ea763165c3e953af832e06740468168a75b02d40e653aba4ae1c8a29acf170a694e9e7c685e31ee943de11d90f68647059425683230d461a3c2f785f1274d4c560b28287099a4c529d4cf6d0e454e9e0b284ad064a4e962c884a4857f00e401b82bea747342488252f582664bd2856c3850c6e170c856508fa11e1a629d0d39b14a54e7e31b8f768faf14442de82050fad3fa67f487fea73b1eac3ff50ff879243fa2f3c6670bcd4e6e196900aa73316742e650d1a1a21f929cbc5b70b3243229cac273061d47be3a791ee8bcf45ac2f387f1203e47be40a91eea2d715d48b553938b4e4322954c15925514e461d5922089530cb40b284a885270ca4149443782ca10da18dc31b0b254e3e3518326a71b0ef41fd538b874e0dca8a1c0d5023e450a838d071020d1d063a0875885fb050c0e842bb850a03fc17e82ba8a8717042a1538987520dca9a4c42526914dae30b85ab0a754c662dc85cc9e2f00ec01c853a83eb145c0fa4535a63214d221ac33726d510ce1348f1683eb434c14384331eee14d40b081f508694e1e2a59120a13f10a484f538580be00a2878c5a7211a08ec8788808a70718ec83f538182b20d0a9bfc15914b94dae0ac9108a0d3199413e90688acb09f430385648e8f1d1c35684c715314d463178615050e41fc4ce50958b86150a2f1c5750bc60c3a36fc2fb0dbe02822b2c4270ac9411604986d68dc30e6c3704f7f8c62185417f865e8dc302ec37080a09ee7184c981474789761d1a4cdc6130cbd1d1e9b593510b321ab430384df133610a47bf8679100e20043c5900726be1d1c7b9499d850e42524cdc59913362674587908d26ca202440687291f7e) (ReplayFast.packedGroup 6 0x120c230902f09de13e4a3394810816351469f853f1a6d13be27c83ad242240bc20594670002145c28c8d311a8a34dc69d82c51202305c47f8521206e08b469a44839a4e02cc1bb840b1a650156693837700aa120c28384fb1b31120e05d83771b2a142470f405589820ddc6bc84ef09061e6402a8d5b0a0235b23cccd970a023882241c00106b616242be83ff0a0213fc6ce405589be0ddc02880550002145c28c8d851b0e364c27c9211069e11448a8837b190633643b7835f0f32120a6c2c50b0a0238aa277cd2701760ddc6ca84ef1c3535e669380b301760e1c2078d409a4f34ac1bb8d130312347a68dcfa10fcd346602a80530f5e155a359c1bd015d0dde134837689f30ebc7b84377817a520c68c8dcb1b9e0fb48af4371842e08841bb40019b8e4b6c6e3939100020dc400082170d650dde28b851d03f236821b8c2170a2e14740fc8d9e8153030c92d40019b8e0004910807300f209c46e64001815200040e580a9000252446e384f92432388c6c28d67025e145c28d8d1b005e1b2c02e90390dda1ddc1b88dc709f248646c280a909c238441e583f31a4e0284003800901ee11ec1bb4d1b8152000427094911b8e13e490c8e231b0a359c09782ed0a2e146c91a83711b1e346c69383cb083f4a5c36540019b8e145c28d947709f2371c90c8e23292236146b380a9025e0bb46e392190076145c28d922106e201941f992371a361b2c02e90390f0e107c7088d2724f235e405092950002350422892491ad1346e0178031005a346c6884d679a8651cc6b346d181ae1b426c7cd5302ee35e26c2d48b1b8d158628b85190ac1360e11b83c69a3734549188d1a9a3302e468c4d6b825e04846b54d43808601046db4585803a043c0574503a91e385227ccdc7244201cc27c82711b9d13e603c9220834304b46f14157839a465438340bf842e1acc6cf40a99b8e526405f80a902ae48840d0817f28ad0686060803b28ea4884a2b81a109f1055e05f94990a06371c0548171030e060c91080770182011401d858b0a3a146c0ab81d1015a00a2054c0a91b8e160c2c48d432432525205fc0a91b8e145c28d8d33250251ac6c3851b1b2a02fc05d8d130a2e48d46cc40bfa2c6360c9088d85018602fc96d8d9728f6366c6ca839b044200c4022803b0a3a146c6c78d13011600a406980db1ab604942c282c5205e36226c7cd85008235bc6cd8d950736360c11080310a2e146c0408d8f0d9640e494383709b1f4b6c6cb8131024a36246ad8fbd055e363205fcd9b1b2a0e6c6a380bf1a2602ec6c38d8f025204ac6c494011b2d363e8b18d83242236140208d9b044200c428b851b0d9640e46c78d6f28ee49e26c7c0c324b6363a05fc0450a36147401d808b005202fc2fd85fd015e06fc0aa80eca2c7458ca494fad846e3eb215ac2b503f5068628e851b008a022c0d054999b8e4b6ca4c41a1805217ec2fe81a5034203b20abc0450bf617f40e88157034a03b2a4ccdc7272241daa4bc4f505f9055e0aa81d08153371ca3580a882ab05540ab40a99b8e02a42c18589292b522c2095493a5b652462f985ed0cbd4dc608f93709ee3145c28c8f70a8e70b5ca39548f9c4211446b6548d884e1122a45c51708e949ce09a9272a913011c0719340a90f02e493a44778be617ec023804b08ed51ee022947a870f146428d8386a683147428d8035268146d604591b4a90b035ca42411983520462842c0d52109371e1348dc6a90b049c07a415782ae3f8aa41c0b51a71492e9258d8ea903146428e8227042151fea1388eaa8fb4b1c36d542fa85e41baa3dc0370a3a146c04780dd0051377ea30918a9b6b146428e822b042135966ef8db5058a3592261c4c321f543b6215862921d951e603b807906114546a3c8d929c47388c1ce839b1c31388e8a88e22a433145c28d9218a8f3361429f8d9aa8ef0f2c1b8547580ee4882909c2ad2425511609e9444a8e7146428e920aa2c7145c28e91629a47348c694843f1a2151c611992be9b2336446a35465a8ca3732a34d22d1ae15166683945917ad4eee2c585fd28d13e6e0d58f9a8be317c49dd9104a8df12d41ff4ded9a3e37b41ea8df2a70b147428d8067270951b610f8da0a423146428e9210a8d70e9c9105063a0c641baa34d2b70649519e28c851d242245ba91cd2391b19057e28e851b02bd51966a5843f1b8d518e11586b2a8c3145c28c945f80e601c42b0545d882e2c527f5c7471995057e0af8feaa8b70cb452352dd8a2e147496e545983de2c829f8c23f04ee4fc47cc53db8a2e14749ed4e0d9b56148470654578b12145c2be851b074e0ff41b8545597ae2c84a29c26516f149260719248a8a30ec42b0544f8e8e1ac282cc23b20b1441e30a82bf220d5136066902e84c345d4130544b831e3cfaa24cbaf198e2bec66490a31985511e3278462a88b0abc184544380be0194211544180ca0184248543fa87e0184032849109ae20e2a1fc4c7107108a6114820ca87b08ec2d385bf0cce0edc3e7880910021f4c7b685db228150ee11d8262a873188c1635437a5ea44b2844d08901554d0e50f937b13d940fe03f903ea5230b1410450fb81b643ea7a7c04b25213d3630593429d3f3d3474f843f1e9d50d64098f8d220909963f686c925dd0976132857104b950ae2de942a8e9708fc2c6c5bf0e950e862dd823f0b52)))) (q (q (ReplayFast.packedGroup 6 0x59c11e85bf1eda495c4534167847a203c033806b04de00dc2df802b0d2600e401d81671a624154494887b067a23bc7728f1d1ff214847f3416782ce08f4033806b04de00dc2df886d10f64954439832d1e220ccc41243d18c221abc8144167901e167411e823b00ce01ac13780370b7e199c01a80390076059c7718e4b1e26370c41d81ef0a424bec1d983d1119216bca37483b806e019c035826f101e059c7888507005624a446d92f1120e0ccc4294167806e00ac41d8167065a24a241dcd41006d059e11e806700d609bc01b80390076416c0f781672835203e033806b04de00dc283823d0b7e199c01a8039007626b440789251a62238c44a823b0b46416c0f7941b1c8e3b9c77189010d0e1a141e883b307fe253a407c0370a0e26b411e880f11c6099444a480f847a16fc82a8895279e240a29bc5970b7e40547ee8ff2806f14dc0338035007201ac1378eef006e391a29bc537005620ec473880f113120ee033806b04de3c9c349905520da0cf2407c5370056272411e85bf0cce019c01a803b00d608ec2ce81ef04d626c47968e571ba6184c3018dc70fc2254c1e88f748a6f00dc29b4603807200ec78b85390b2a4bda01bc02b0d26019c035826f0d62180c01d80371d223a5c27f8e9307aa12c44a946038d261ac4033806b04de00ac01d896f0c06203c21f84ed1e55207681e81cc901f00ec7948f39096213fc4a983d51e65180e01a80390076194427e86490a0a14e41fa89b12642254a29bc02b0d26019c01b8035007601ac13786b11c72393c4b7843f1ca613f472a43bf84ee45a215fc23d047616fc464890b1f321a5c391423d847a00ac45c88b50b6e21a415f832b114a4f3c7a542bf847a21a445a85b70c2a00dc01c82bf17a2228c9e788a4847b228401588b90a0e22bc033803900d609bc43481ef1dde3b8c0b3c6871dd500ae4c185b71076180c47981671152415445088691f2220243df8729209a2074033806b04d6166401b8035005600e48fe92b3101e152c120823d077e22bc0f78cc51c8e3a1c1ae927b01e241120b3c8f30a6e059c19482be82cf20ec30189830b6e220c8b2854b11864b9c0b383bf118226444298f8312f50efe01c803b26b9059e441898311864b9c2cc85b71076180c479853727aa20243df85cd082a00d401d83bf07f616042d6816710a5230e4c185990b6e20ec30188f30a6e4f5440487bf0b9a105401a803b1186235c1df83fb0b02059c41848c3919a3e0c46984d71061220e4c1886d1106244440948839306230c9e388829187135c41245379076180c4c185990a6e230c83a887a918721a429bc9830b3216dc29b91671149203e01c803b0b963e642a5935d115d14de479883b0c06260c2cc85b7007200ec4079055118619e49738809123e1efc2d692f70a6d23ce41d860311e623d443946038c06181c3028dc712c523ce4c188f3047620ec2cc85b7006a00ec47a908d25664e4c7fa8809082a187447f83f9267123d69e5898291e7260c2db88a9114621a430386232725230646692e712c5229e4348ff910e520ee453898310762304143942705da23cc3038dc911e923ce4c185b721764d9443948c1907623cc46086091306166401c8ff5279623fc47a931311f523ce41d89830b6e24d44798607217520ee4c19055121a232474d88131faa188449d84d710753a6e4c189118d824642486d0551306243440986c11fde4644466490d9f82260a453c90d114e22a44528fef10023db47cd88a111523fbc4008d091d3523064c188c1119a181c9e5490d930616642c6902d130624347f788011eda20243df86070b323fd47ea8a470c4224449c392e4a05b260c2cc858d12153e863df85cc9f37260c8008f4ba0aa228a6b4c62121911636122858c9307260c4b548fb91f621cc6b488c09d3744144344e23848a1a5a4c1c8b51c4620047b691410c42260c26b885a9c47388c481905511c63e4444a4e23916a16fc311860727262252708c205287135a61af8d689bc7184c29c4d5f8c46357a6f0c2ed20c5372681690009b8f00e401d85ad0a7536de81690049b5316dc2e54da18d0e13f43584d8fa85a3e226c2c54b1af316dc8f64d699f22412c6624d5f847e3d2a6a9c03f26e135162db91ed1fba40026a0c32d118525ee26b897a8bbb17747ea4d3f877a0ffa69dc50f208134e62ca859f0b323c5c4d64d378b3219f269ac3d5252934ce198819c9a630cac8354d27825a3a6a60bc8eb050a51fa5bed14308a924a648f85071251241e47d8507120d240628787d50e463e623ccc63b0c2a0a14338475586be3312379c5991fe9141e30b93f289df0cbc15f44838eaa441215fc615050a0afa1b6c39f06d906ae379825a81634484523409d8b42479a02ac05506ee027405881911b1902c61bb8d98813b01540c381851bf501561bb805100020d6c693848300aa489c1c380b11b92361c6af8dcd08a2373c0c18d4b28ca03548cc809d15e104ee21f8e0a816304ec058902e8277015427c84832921015624180551a4e02cc05d8377016200042fe85ed1b2a35a46a08dcb1c3248446dc84ef1bc2519c16281ab0276354c96e82bd087e36a414d8b7c89df3e6c70244839a4e120c02a80bb06ee36540a180b31a8202c40d5c1d103563812241c0551a4e02cc058848309de34e40a181ad03a113be69380b30162) (q (ReplayFast.packedGroup 6 0x8e44dc89c50ff625fa485c855137e4ae44a5802d00623e044d589098f862592483c42926bd21564b2890711be22442d3802d006244ac404872904b208e411f8a47284a2152483c8910b4e00b40188f9110121ca412c823b1161240e3c5873926be17941524255805a00c412a49018ca6410a0aac2c522850046008815491ff004495b415f8022057a47dc0111e9d23d600890d691e700449744437802210da477c01126b123ae008939e91cf00449e448e380224e0a0fac01103e9236e00893508527004414948d7802240ca145c0110515234e008902a919b00447b448c980224902461c0111eed2306008907e91770044840409980220262330c0110cc122e60089036916b00447f14029802200a203dc01100f522ce00893bb112922bea0a93d4915300441d690208d7300bc35c48a78b4a30ea452c6692185228e1439106849f15a412748738046508a2c7c58f10e521b62cb886c8d7b010c35e4561875e1582450c60b281d1f0e2d087c2913b16849914009823e002201dc61500751ace06186b28577185415d48998c2a437a44ac61521a5223e30a91d28bd718548ed42b98c2a0ae22f4c5eb0bda17bc2f482b2910715dc9e8487b86524c52439c5811e8d21b62da901488e3488423848698b3a094a2e3c6690b8d025e2c48096802700441d88235206d002606a80f480070f5496386db0142000c004801290b70d54940452f8c2a14ba419c3d50c0518de2d78fa48953219c31b84dd10a22114025804510be4f1c40b88130d8220b43df9421107a20dc42d88631f1a12a41f7882910724414419485b8d02210a31bc867008a012c41b84cb10b6214441e884b10d2218c628863690d31134030805f002e005402280470d22217c0e884171d6a39e476e91611d920cb40b446379fae3fcc34a88570b6618da430c6111fb11a4630886908c6f18dc9b7485b809601141de84130b86132c433885f10b6205c7f9885690b7017c025804900c61efc425882d10ae210c2148ff310260f2424a856704de4c7c797853f1df9214e19681629077017c00a80a6906f15ec2bf8412906b16ac1f748318656058a402c7ff23d22012415c6810e6a4f1a16dc2db0c010af630a82bc81cf04dc07391810225104620892b4904b004461646bd87220a9a103c0410d7a081a20fc02d083d1b3601680bb0d99203e1c98033017a04b436547fd8c62197a3e4c3ad2349180e05c92788bef00bc0168e348a73167497f44ef998609945af444b872a0d82222c1372152044a0d9c1b325350a9e018913880d70494083403b86562f4201cc44b0bae111201ac753203e1eac406849b0ace19f2015c011008e4122009c03307aa0e4c85340118bee004430a80390076004c45284ef114600ac457853910d222d482e85590ea222cc3df85b50c0500ae2fb8013114a13bc45180350c0a4cfc4344013802600d412280110c2a34e4407906f0cf2176430390610ea21efc4b589630b72180a009c0130bee21ea009c7c9006a00ac2fb8011002601ac3fe891f0c0a418c1769427050a083449285b923fa152c99a82a6901f0044400880d1a121d7c187834504e60bb4a1347fd847600d42d380110ffa4d9433c82ed1002509c68493948ffb1f2401a86070c0a258a3e4c7c90022185401a85a70bee24942dc8603280e1f823e4c011006a169c3fe87c9267e19e4481880d050a1d7c90e94268f9300e401d80110c2a14e42a585d920c21d4482a85590f92240c83989ba8ffb00e401d80110c2a14e42a5880f006900ae2fb8035002218540158039007622ec497889d0ffa26d429c89cd0a96203e2dc860323fa1f842ec93ea8ffb00ac01a8011052a1ff46f08c168ffb00d42fb802b125e22ec97689088bef41b40084507901219f2277d055002100d601a802b13a6136c43043cf9dee464216ac57b0d510a9e491854d123d01a62c883fa8023004401589cd006a274c45d8069232220243df92e50a9600e401d82a71bc626d215fc17d1e7d0a9e01588bb006a274c8c888090e524bbc44e401189b600d443080690c560a9c8c8880d0ebe0d1417682ef09b6464440487bf0b32004c035882b106a463c97288370a9609ac0088543041d0a9e26d885a80d320c401584db11d500460348011066a0a3494e82e684d718d419a905080cf44140f78d090ff900d6033806b04de00d478d86ab04d500d6197803480db0914a154035865a09ac31586ab0c2200d4283806900d601b415382d50672408c26c82be85ab20c42838837105620941328852857f124484842a784d618ac35586110a0e01ac0369079054e0cec95042a789b609ae0158035134e141c4da806700da227482782a704d607bc47592b909de41ac4aa8423067a273420b8f1e854f00ac44e8507136a22ec197832d11d60994497426ba09e00e477141678a96506201ac4b3098a059c257803500ce00ec035826b1e5508f616a8601054e17da0b3c507005601a4033806b00da13144db4035805625541af8972805708f40b3880f0056415401a886d0fda00de80f881b1f8100d611e8167048a0c2c40780370a0e16fc2ce925723c61c8c3ef83b326124c641e78415006a0afc4a34035806a00ec2d783fa8057059c185823d101e019c035826f006e141c2df802b0d2600e401d833d1dca3c7441d87df10e6223c9e7890690e7165c290931e9077) (ReplayFast.packedGroup 6 0x1d843b3919706f125c60ed81f692df088c0178129232525ae095812f02623a022c1c5890b06104a4b4d2e1237e0de229dc5311f39121622880d5090911560a18490868f409c1a38121025e11520eec5170a763dcc01181dd22b9259623d8cf5278d258e50c8a4313ce17c454149618c46187c3108bfe92ab030c03d495392a638ec05e8e3492a702ec05c8e82929f14c48f2494d8f6213924a5c54d192d251e2e18544928b0124115807a9277117c17449358c162dd4993406784ee019a497c60b0c1e2f3a494c1ad106d13be5d78afb09de30fa491c1b10325151631685590a89247e19683d0921f1854143832b2549175e2b385d7092924362d784b510c1242e2df8e22920f241c58c891f1636242c580890d123e2c6c43e84cb1615241e491832f15760cb456d8277123e2c6c4838b0b121e50b44098f8d15ee0c3c21485770929241e48f8b1b12460cb456d832f1576241c58084cd13d1248e4918ae9124b1844867492395ee247c58d83d1162e2c442db859b082e248c58587ff1f421ea2491c4d113d10a2614481f8923f136c4f449138c2a0bfc32d4911865a46e2487cfc1162d242e485890d90261b048718af6921718848a08aa8920f188434c88131f1a1fb4554490384ee0c3a47ec023087523de14282ff057922c60a388b091bf078c17682b891ab2c84a2e8aee91a3166c20b85d091670d7c80690f491631674334823b0b7217343f083c927c63dd2456c5b7047e495c3e0916d0fbe46b244bc60f04ee4ec203bc07721c108de11882370579224e17682bc912316a42e645a58b4a477480b488d86aa0dba443c125071e114424348798b361efc8d687d28ad715bc2b593bc8fab49ec1ea91a883d3145c309860083cb188430f81e509ae07a49cd8ce28bb742f43fc41e98c3e18840f284d70ba62c0c84688011eda44745b141e58c3e22345498887140a16fc3108a6f10ae188c2ed85d30cce236c4f588790b4e423411d87b721e2202440087d5017202143948fbf04a63f3ca1d81e903ca1c76104871d2465223630f88870c4229bc42b828d0c3a184419688c2910f187c0b28a7b14ca2234549832d110d22360a385d30cf63f9440048878c22433c52b887fa73a1fe243cc879143921f63fc8699200a1eac897487989ae2eca435c8052182427a42ac2850571208609f927c903f188c3fc87ab0cce10a424a856f0ae61a54a0588128ff3206434c88190ff240123fdc62d0ab2184c32d47f990323f042df86210ff10c462f283108ff32d9426b8a068f870cb425b47c1847e16dc9d593088f7317649ea4225844a4d9a3c0c2450b3216e433e8809100220347df87bf1a121d7c955825f26324c7c9a38349068a02dc10e93548e9f19a488f47398c7e1862283c5ad0ce6164c125910d00510a7e0168031006600bc7458e3707e63a2212ac59d04a9096612c829f0a0e25a439c88928e7b18ac32e473b805a00c412845078b3200b4018873b04a21ca4283473b90fe181c48390b727a912e634a88131f1a1b0433d85d90ff10a7e12c829f097213144b8861f0b7625a42cc90c70cf912e612c874f0c0e00cc01784b921c6201c400878b1a1200e49af948d08f21cf496987470976235488a88f720ca22b225cc607006600bc25c948d0f161cea25cc60721c6201c3c5935f084a12e440f897711aa18bc19488b2897312e49d288d08e9f181c39d8031005e240a39ec9130972243a39dc80721c51ce63038907216e44aa12cc29f04b21ce21ecc02d00660edc2cd9019120d096612c83d9095e00b4018873b0b5621f444687c321ea221c3dd84bd1eda3fcc44d473b8d5e31a21ecc87f04b30f642578259129a1abc257802d006200cc12887270eda1cec9fb894484b300b401880330b520964899874f0f010966016803104b21cf487a87c50e9f1cac128473d8d5e12cca018581214a263c21c891c84b316a4357802d006208fc12c87270eda43d49fb84bb131d0f664b486af07b24fdc4b04739912e0a7c01680310e72205c394825087b30f643dc91f287b3165c1ec473b8c16474239cc4c51fe6274230cc0df2621149e018802f10d6223443c860d04ee1f0448443d9806200cc2a68526853f20841ec899310aa26fc21b8a4700620a7c4e28891137208fc43485b727550a7e1ec899310aa26fc256861911be0a7c39e88908c3321544df83d9132612b439c86ab0c310a7e42a89bf07b2264c256873902c626ac4108437148e00c4019802f04ee0a7c39d904d198a224239cc82107b2264c42a89bf086e291c2568031005e0cbc46f889104ee08fc39c89c50e7a0a7c39d872910d226e239ec855137e0bb417788fd0c621844355865b137242942a589ab20b222c239cc23f04ee00b4018802f220a1d443a787290e72096415285d325a10f663fd8a4707b2237c13b8031005e2594214860f26be1cf41524909806200cc306852887b321544df802d00664ae4197894b121226ac0b184b3134a242c1ec84171371242e42a89bf12ca4ae44a587798ef2401c3ff490990aa26fc95c894b005a00c448447fb90aa26fc196802d006622443fd88df12ca10a4307935f0f1a41343be8cc51356185c867894b076e16a41ed47fb912221544df92b9129616a44b28855137e0cb4485802d00664ae44a583b707b61de4803877b0f16208448393270baa051c4ce86ab11b6))) (q (q (ReplayFast.packedGroup 6 0x107a299c21b1e050786262919f1cee09bc0f045078cb6037c15941e183c2084c78d43f7896e3cfa1f1c6110d1d07860f0818f04d20fca1e1ca111636277c2f88a3a859b1844197861883c313148cf8e7704e239dc1f884db0426133c6ea83f3096e1f0c0c486110d1206441f18a7b059a07841e182c31dbe39c47498ec31d5a049c3cd43c3842618ac4f442cd8b8a19bc04841e18426136c31584cf276a39dc1f8919f1baa0fcc25b87c303121a249dc861107c6064453d85c5288219bc84382c3059a152c1d88657143a2dd40f08963082e45d473a41e18c2215141e184130b2649fc84181e126050f0e1e18dbd03b90b366ea8f79059a19844bb853303fe2c6ca0d8f4087e7084c79f43f1875a108a1f1c2131baa2bda18fc32b136238e20aacc6902a9084e18f813f1c7e390c35584db063e4bd409f85c50cde133c26286a30d3e208432881d10922467c32a838921620e8c138864907c612dc0c6818f07960ef41fb8a7b1a72104c30c91cf042602bc03e8ecf185a34fc36d80a11cb10f8e8cf82711e450c7e26286a307c6390c8cf8271063e102c1d68423079638d40bd817d1cb245d4735431f9c86136c1f1909d098a1aac1f18e351c5e0ef40be817b0c92390c8cf827109b60bf432a86512882496434f86a3099e17143378461082603a418f81691616007c2d683f103f20a2453d8e311cb23aac7478ae900110c7e33780e902c2338c44c831f03ee141c01483570c0209cc67a8a1b142e288450a8a0d0a1e1814837866921d90f8e35184c509b6390c8cf86510caa0bf4138864907c610142059261075a108c2a189bd143a0f2c791923b07ca4d8c792854f1876391c1118ebf083e39321f1c4c50c92390c8cf827109b61aac34f84cf0cde38d425b83bd07c649442be92db21d637121f1c66f0b8a136c26784c50d461aac32886551c860bf48cf82711c6a0f8c78f923f098a136c72182fd233e09c453d86ab0ca219bc2e284cf0d46195471a83e3081e150c50e84b707960fcc7478f2507363aac2fb924f137517de01f802f0d961afc37686f70012383c1778e49247a3aea1f9ca7b143a17dc6a08ecd1daa3ae472089b50db649e21f1c4b7233e1184537819307c60fcc4b8829f15161af478a8a1d1e4a3a3c755839b19ea38b2537c4b70796064478f8a6f1e4a0e6c7558e4704463afc91e8e4c9c8f39248ba8e689c6b1314721919f04e238d2721c6ad1ced38fe1d68505092138f61de85af07f90a3e04680a683bf0cec126828f03bd01a62c080689c770ca471cc33b11ee0a149e24e37a5b60ada1e0c3f500420f0486d4e358d463c8a718c33119e938be24f84b6938b009c21d43f7856e06344e243f387e606448818288856f15f42c483f685133ea414482b681db17f42fd80ec8c37036c30d4e2d807e4212711cde3093e134c17e81929bc706740cd8dc7828649c24dec03f137936f61d483529a83010c01f8ea29a7f26ec58c86ce9a7300cc0168e4e901f04e44074b759c5e38fc3cd8e3c95172dd477082211e19153e2a7855315152bde09c8af68b0708d44aa446188c2160a698ca330a9a28c257bc66f022a43a431a91c2943b287457b4d27846a45220edc1db03f9003e931800f02d133d67718f0505363a32671c335227531a67498f0905363ba24dec043137930ee20585d095ef2bdc73d81231d0130b6090812d1d4d305e010932e962f2c5c10f82231de92ffe26d923e916b1604a0e40ed81da22d25e8c12d0e1d2c6601f8b18943b049c50e4bb3a2e205325bacb6316cb085c90489ba96c7087c1118eec9637295420b8a829633010c0208ea49297252c64a4b179de208847a44b118092089c03d4b0b8b8a136c6234b0392d6349a0dbc08f036e05a2580c07f25bd2bde0948127023e3a82574c6eb0de21b8c9378e5d1ce639a47338e6d072e46320aac1551d252556022895495b73b1c72b88331e592aee26d86b082ab3c2475681551df52aa65548f6107223d62554c39b071a3d72549ce7522ea395a53dca7b017202f47284a7b9c8202ec7684a6f9cc245d472045d18ba239840598e4094cb299453780bb016e38b2537ce430166398a532c0b9017a02d471849138c62244a50ec12d024239f235ed15722a639c207dc0fb0d7a1bc22e8c0b9016a38ba2e7c5d10ac6173a4f5cd3f084527a62e284db224d274e6de901693a3012c1cf807a8517012414549bd807a397a145c28b005207647cf480f81c6045a3b4d28302291b46376880e88e711cc08d43618c2626f2002c12724ca1b4437880050ed20d824e6c9b50db527261c99178938b15f42c483fa937f02ec35f86e324dd002e7de861500150aae30a82ab0c0126ee4dd8ef9043a3c324ddc21b04463bfa4dcc1d91f7126de09c88fa936b088c9be43eb89d60fac03b437d88a2494c8d5837c91c70a3447147d58852176a16dc0272605002e22f82da800f122421f800700161f524d8c2ff213526b67af8e5b07aa3d524d5c1891e35000e1c98002934f3c9c8d38f50934b41747c78f66932719ac12285b925f24c62364c23f20ba1b2443446338c661aa24c8c3a70845263e11f85a728660c3a2e4c59b0f7e1df41eb93ed0b91260e30a85190c724762412c141019e20924bfc25722ea098a3a5c5a70e9525ee3348417076e17343f083c927d23dd24bbc3a9028a511c2484973869e) (ReplayFast.packedGroup 6 0x1212585c6070c0a18245d54b03849e171a57bc621286a1a623c7c2ff0f1e444a574c61122492aa68a19146952716dc2df8b449517190c4834a6f88f6427a510c5b70fc9287620b8964942328fc5388a4f0c86278a506d45f235d27a6a1b89bd850a0bfc8898631278926ee2cc85b722cd263e7c686c1131d26de75791431d2d26c65b28b16935b00041cb838b1c2d268e4af89a306be250a0afc4ad02bd269e000803300aa35b401f812301b241c24c1d01f2545082e105802892ef035c5d943a1876e0e824b9c4db14cd0fde26a83f68baf19f42eb867a92e318245d449698cce187c8508ff292c708fc57a48bb8c1e3daa457cd0920c11f2686287b087ef041c1fb832d0f910fde1fb84cb020e135c54c8a6714fa10a45248d8f14b122b688288839f1e21f2439c9470e991f2626587c887ef21cc32886b107ee0cb426581071106135c53e8a9922421d34288861f1fe620545248a1f04ee2292441ccc9187a2be45d69105203e206c7f991210e9921ce083909910e6472c3e44873a132041c43984cd2392051c54b8a991f162922439d099020e1f2626b8a67152e29f454c86c38cee168e409887c80cf168c03346a983c6460a353c3bd21d51a7e2cc8fe11a6d1a3e2cc90088d1316649588d36820f09a40834661a1d612da301c38d1a35123e1c68968891b0d3c1c5837a820f123c0c4810688bb088411189bb05823b82083c465091e05f43448ed70d12123c246810723461172083c48f020e064472b445d9cae11347588ec701b248a437c90390c060f2c1f880c50cc1041e76b844d1d8e3cdc7588121290e0364083841708b91a3606c92288d13135424786870d6119868b08e74800702ec001464d8b6e22ba251c127094519260938b028c87166c4564619843245da2fdc32910e517de31a8ce28a0b14143e445f18b424cb22a1c5b9267107d619481f48a0f185c87244c98ade220a20fc0b9083d12f633486c2894702e481f448f9e7e123c26a86b0891f135c19686ab2695118633e860727651176818860287fb0c6419e43f982f227aa1fbc32f0d610fce73291751c890fae765821f1d990f0e7ea8fdd1b51084e116821287832e7c2a68ba086b347342e6431d8b2e1674483423d944627645108a0f0e9627ca109c28903fd0786308868c83bf02dc73a41b78b324ac49ea41698e0e078419840a3a0ae452a04ac0a3012a05cc0db80a3012a05dc06e813f020205a44108491075a0fd20b4c62b097a1324278848f07ea0f0471b845d112a05a20dbc0a3036e06e404784c51cee02ba0dbc0950146037409f81010c2a18ac109866f0b8a133c262919f1cee12441f888fb0762118420983590a0d02562628094812f05142484095812a025c10980a3075a05e41e140958c56084c04b8e770b8a1aa426784db07e20ef41d68491028a510405181b50cde0c7419d9215036e0fac04a81df0b2506de84c83ad233e06dc1f9864d01d2311c11e8fa713060cc21f9c91306610c7631586a90cde0c6418e88ff036e0fac2c941b7a57a378a04bc213036e028c0bc809707620f0e1e1849085fb18ac9da423d89464c1a0dbc4cf0c56025c051866f0762124422a823d04264ed42e281b705fa05f41e1cf651e350bf61d883f523620fcc60b8470836f084c0518e77233e06dc0be82fc863f4b6421d41b7847a18ac10993b50b8a025c32680a30cde0ec4248920f01d211542a581b507e6305c0db8c47275e4a047b285b1063e3cdc4d683c287e70c640ce41b78c9a145c2ac80e9036e305c6238c65106d08f604b80a3042606ec1d88479134d025e051809702f6467c04b82131f963cfa04bc62b0146084c3378097077a4ed48cf823d062f39dc8cf82fd84de3c6a11ec17d06320ff41fa8e370b5e117419886150479025e73b80971c46025c73b919f07e61a9c18b82fd0c56028c109819d096e18443468f790afe051447d909d0825025e1f980a30632025c251849f07ee1854308833087ef467ca20862b042619bc0af823d847a196a04bc3f301460c64109862b1cee467c35383170cde025c308826f07ed025e32d8097028a23ec20980a9036e375407443f38c56084c9da43178426028c18b817b04d23cfa1f0c07106110c5e18b80a3042606ec31586a908f20fe41d489a6862f18ac10980a303761aa42bd84d3233e39dc13783f70c221a340be868a85fb028c73b8dc6841b0d5421d40a384d2028c27483f283c30c2c83340a383c2084ca20862b041a0eb4930849108aa136c2e28145027e0bf41f693b50cde028c0cb80ed07c20c5c0ef42fd842639dc106840b0bee0782106c4db1cee0bf48cf81e10796084c137820d0cae0514763849111f60e241d4854317fe3cdc7988f411e5a39d497089730dcd150e7638ed70796395c30186db1e623d044b98f2c841b39dc8cf84db03c2084c1068bff05fa09bc35e85c5077a104c4db88fb023a04fc76b8ec71e1e3a647588e750f364554373831585de1bbca42420d89b639dc17e81e10be212ac10981e12132467c73b826f1baa136c17e862b079619bc9da85c50bf6103c05780910042007c00e85ad08763d14106813f2622124430a83b10cb5083653d8dd50c5619bc0c98a1d1c760cc48948315041a190c58c8e571d8e2aa42a145fb9cee17de8cf826f07962a4a2f8c3f5104206522a7c5ed0bfa17ec45d45439376)) (q (ReplayFast.packedGroup 6 0x344a06ec23101ba48e404686870d621a8c925423184621af2117c00106b615f428e822f220108c606e808d0d0e1ac43518d7684570ddc6c340dda4361af490d8e12811b17f404680dd056a52442b08075046208ac9998175057108ae15a9491011a158403185ed0be6197427f86af01ba17f411b88ff04565224699422b856a524404685610bda17cc32e84ff0456085c26f8055244e35741c380bf07f90e9628183a487fb35241fe42b5856a13dc0464319863236c21d2c0010a2e24fc4ac835f12f9037604685f30bda037427b865c81bb023415a84ff01ba0e940cc82af1f7a489c1c38653135a359c09280550d5e137c19884c3042e0ff2261c58b0bfa0c9c15a8653011a13fc06e83a503320abc7de9227070e26b46b3923109be51141688d9f12a50e9615a808d09fe03741c5c18b1bf50ad604682198be6145c28c85ed0569037604684df0be617b406e82190cb9037604685f30a2e14642f680dd032a13fc15ac659206a425a10cc4ff12d5037626f896b03221af205fc38b000102360469491017e377c6e2408d9a42137c28c851d011a04f491889a704320374a3d817714ca1434080865305fe482c2618d9f1ba220ca10cc0bf134e06642768218813302648a48dc4843302fc4d3808d2462137c28c851d14f60bfc90584c3024a357410c80550be617b432c8d21000200cc28c851b20220ad43cf844d074a1c346cb8d5b110e364a53dcfbd024a00041ad8d8d1bda347c0a98d74934f02fc046818d1bf5130e261861a92a70154419c12507f908666d782191b7d023605f84df011a001e69080011bee37cc68f80071a9d02364a9800106b602fc26f817b056e0232244c4891aad0a3e02a800106b637fc6a78da71ac63a7c1108d52811b0234147938501a620ca4a9c0bf09be1af2419c0011bee12246a746bd800237dc6a7922d1ae906866e694691a9502fe05f81750d7a52446ef86bd2922518c0d042b59a4200040198832834302fc0d086bd2922063c53d82b5241e137c6b28953134e036c261811692a704546908001006617cc2fe916f20fa0b9406d8d39253a11346a188328d7b02fc7128d2109be146428e865324620abc0c78fbd261e049402a8d9f1aba0ff2092cd6b02490ff600080330e1a36620d0c18b017d04566c481a11b2d02fe69084df07fa02fc0be8e46817f137c1fe8d29017e52449ed8d2112a638946a486af022a36d468b80410d7a348400080330e1934a669080011b2e36546948d46822b5244a30920f2316045235ec21b0432368a08ac5fd29224f6c15e83311a42254ca488d49000200cc2c58329260a07eca318d6522de345c02086bd0b0a04542268833a51e20cc6cb46bd8d7a34860008393072a38621fec1911aa902fe000835b1c4a1ab435784df0ca636b405f8d7b032a354400083fd1a4136c619488ff00c601841844d5185fe0c641984d219c0e354470280071a410c662f985fd11fe0c6482f4d7b817e35560bc84df12d502fe71286530d5e137c13480be9a93355470e495380020ddc4a98d971b2a34a60038d12817f0644000835b1b5a00cc28c851d14f602fc9058db11a2e01046948d971a8e36447224d298a3214749058d17008200040198e429a2f000468b8dbb1b72001c6a44833800200cc365928f207238646bd88331a5102fe0c88a7b02fa00041ad8dad0066162c2fe85190a3a0bfc9228d870662355419380bf261e0b4c6ae870c9c8f00047108e1b1aae001c6954e4582563eea35ec00100661af46c38dd11c8735543864e258a1a063c28684df1c2706440008e25072a00047128e1f1ab2001c6974d9180020d6c6c84d778002381c6a8922d1aed379634386609b8308c4a2849a780aa000428c851b1c4235f46d58de51ada0e5410f918d01b21bf44d39253089a0e9470a4d89826204bc6c44d65a8da3702092cd97024a356a6aec041007e357210aca350a32147410a8d649a73070497a446d8c762c5c2368fb085cf34e4173438b87160e547094e3f820e025271dc1c11e4d38e62df82629c6f3a3c783829b1dc914ce1118532863719cc18d496b8002355c6be922d1c410b6e8a782db1f951926324896b1db204a40968e849c6b30446098537181d38ce2ac836097f30d247b79140929b43144a64983930641822aec54b0cb50da6309855d06d12d8628885bd0e9d1d06100931c858f0bbc10283450e820b1a1c1ccd116c23fe45fc420b8c7242549338383041538c62de90f69c5f169c97f41dd8c260772716c0bb2531388e2db855a9c2f167411d825692d314444b44de3a3c6173404d83b327f1371e9f793189b7b09148b6455b8c423fa21c0c5c30702156c96547f78c423002188c245255500d696980350fee3f0c1884d8f8fc64c7a188c31126751e0e1cd87829a83170c98d4d3f85de1fd2452c815102643fc4524d39a61e0baa67ac09b1c79338e9788c04813b182c04e4c699e3a10fc7474c478cf2169c4834c3b882a173a4b8c60712e130b6316861323bd305e3108bfa96c70a34901445d96c6117478648bb823e45f445d936097ff34dc8718a6687c351e403b83e108452ece95f947105b708d432f41dd85b607721a9c3a706a52eae3188b16803f4cac00f92cc96eb021c0408e3296cb3d8c75b84511eb52c6e06c92528c8f191c31e86009633021404187d2962f18548ec4485887e) (ReplayFast.packedGroup 6 0x297453584b321b22a6a008c1ef002111ae33685ab03b9118e2cd85a916411116826875480030004236431b80020c6a155c001055510460008baa87f3000432343f780022c5a1efc0010c810ebe0008ae8874b000493642cd80020b32005c00100150e2e0008768870f000439c437d80021112073c00101cd0dde000841086e300048c0435380021e621a7c0010ce1044e0008112863300049e0430580024ad2172c001112903a600080e885b7000494142b380020aca15bc00108dd0ad600085ea855f000489242ad8002471a153c0011f290246000809081bf000406f428f800211aa12dc00108c508de000859284630004300422f8b7e10a4802881710263efc3df83c92556443c24a8567263e1e0c98c422b817a4a6210cc7351f8108561a7837a83f7152c35441f58f0a4a320d9d1411fee2cda0d0c001050e190444c415f92c21a520a0c5bf1b7904f62df8982827703444c841258b723f1208ac3df06a503ee7eb8c511fa903e601e89be81db182c2f840dd8c2a07d2067c92909b902fe2cd897a815b04bc40e40998ada15aa02ac38f06f9004630588b2800703441d688d280030154000800500220194001808d89ea1152000c0110096011c0018001017e023404c817f1c4238546b684851aad0266046800106b600442c4857d07fe0262046c00303120044032808d29223dc46e24099808e012c23b83a4811b000c0c481830bfa0044031851d0a2e07e4030804700023e8c1618df71a9e04ec6b14011802201561348dc4802300440028003028617cc2f68055011a196c284818502de060473b80ad03a102360088003289a023202ac0110006004c02a4011800617cc2f68099019e197c83b81410a1647540c28011030202b62c580ad035203b2067c0030132033c000835b0be615f42f683af104a19740c4850b030a27aa04cc0030302015404c8003031200041ad82b725ba145c0c28e211c52386c6958d571c1a0f5421f8c728133377c02ac0030312373a001c26900063712003ce772341000e1348dcf031e000a002c48b07ed000e001800509f60fdc0c8817d075a13ec20580fa800b000c2f985ed0132001c32d84fd07ee145c02a80051f3a000c04a85fd0d460b9426d90e9042900162f985ed0132001c32d800309fa05f434385fd057a001202ac007000617cc2f680991b42196a003c00300aa05f400340558a2e14646e040078132000c32880dd0a32146c00383f718ca015407c40fb8be617e424894410272153a07cc0011b3a387c6d78d591b02379c10f86d104b5037600186511ba902660be8003013213ec1d683f7012d026600186572426195428c851b000e0fdc6328d67032202649088d9f000200cc6ce8e1f1ab23604697812713910266001808d8caa3752003c4e90007026400381750005001e04c80dd0006001ca48808d00020d6c2be817d01f2489206ec003000e524404685fd01ba3ea40fd8ddd11b2004450c40dd8006001c046817d292200041ad857d01ba03e62b083af00e20fe206ec00106b6348415b82b48007001ca4880dd09f2000c6e740dd800e52446ef8dc501ba000c9128007022a03e206ec003244a062c4b54055a422350a001c0551b8a063c00180999b8a01560038ddf2921000e00385ed0be619740468687000652442b085fd046e17b42f9865d000b162c2fe8331271e1ac2001c007292206449ed8ddf000e0454000822b1aca068411880051b2a36440014005800200141ea8dca800b3594690800106b648bc92394650009001e003805502ea03746fd405581ba057c0cc80dd0132001c918813d055e3ef4080922701a60e1c6b380fb0ca602fc09280551c4236ac7148d6d1c2a0a9c37e925282bf03741c5800681f738ac06ec0070132063c1564099800e02640ba8dfb000e05dc04cc00701ba02649128199055e3ef409280f98002366470d8d7d27c234aa04cc0070132063c91c409980020d6c2c4857d01ba0fec003808d031e490c53d830501fa026206ec0dd01f2366206ecd21000e48c404680010066145c1bb80dd0ca603e49128e211b5638a409782210a42268438640f9831a001a06ec007031a38aa003c2191b32037410c80fb000e352404680f9033a0374329822f011a001c07d821901ba352407c9489244e0e1c05f8653051d03e6000835b0b1215f40bc83ff01f21aaca21815f0022137491381b31c1103e690983770632194c19880010066146428e8295060e0bfc90588c91b3e489c6ae8387017e1b2c37680011c42355c07c8d6c855b51c46e24219800e51c407d817d1b8903ee07d82190be617b416d81948433373c07dc5ed01f6001c2f98bb31b8903ee04680fb096a146428b80070be617b43438a0d0cb103ee003808d01f6064c1f684b7011a0ff470140fb800e17cc2f68bb30322001c6a4808d00020374329822b09120f2c07d8d971ade36446cd8d13072a49e41b8947c81f70f2c329858b0bfa146428e8219064e0cc414a82ff055a482c6cf84051ace02fc07d841f1ae103ee000835b1a2a348c6888d2501f634b2244c4b707fb133c35841a18342000210cc6a30d61037610c8007811a00041ad8d21000e0adc91280dd056b391c000851713464d0406984891c4103764b5800781ba0234003921b093e48e4000835b0b1215f46f2400781ba0ad40bd8006856b05f406e4231a49a))))) (q (q (q (ReplayFast.packedGroup 6 0x240a15ec4db14c1098e317834e84bb063c15e4249861a126a117c59d0e521efc28d410382060cb41e8822e84174254025820a845f080c081822f27422f9a117c20300da0924081825d10a612cc2568c8b045e31c212ec2c3040601b431082491faa205c3df8103065a4bc412e85fb04c635e42a58287065a0f4413c894b0c5a0b9421d802706ae50a42a3426387a22b9a12ec3d11739080e210810304f2137c124832d0d2613742db806d25fa0ee41dd8577144210ac3108fd5102a1e54185900b04ba114c22d8933126e2d2c5f080d90d3a080c9fe425d80da0c2c021837504ba09a42db806d25fa0eec1d985670aee28843108fd5102a1e5440b87bf1f7e098c23d8fff0aba259406c81cb082a0534209870522be070c36e80a11c99098e5a593191fa2098a12ed00b1442051c3108fd5102a1d0c2c39425064a09cc2e1825d16962f845cb8e1118e909762db92fd0ace288421586211faa206c3af88150e86205c3df8fbf08f615744b288a50396106c4638b2716f62e8412e931e8843040c13c806d0c4209247ea88150f2a1d0c1968c6f08a60dd4528900b17ca2d3c21085870b8650946478e111735108603686211faa204c1e488170f7e3efc572856126d2152c9658c8e84f310e4256858110c10926081806d0616254421b8c91123e3264310869910321b1440983c9102a1e542158497092a31dc1dd847b1f2e3ffc22984e3039603641c6814d08421dcc382414984f609e49fe41038492040c0a4441d8a4a078c889414984be01b463b8149052a18846488aed047e1a6440a88130f161e547c6905d061e1764223841d193105260368c77084e097c197866d095a0fbc41a857f193a2bb4287860b269a2fac15d8aed00da109c3108c9d0c16179c139850f269a2fac34c88131f1a1f740a384a50bea1e3c28b4103849201b43108fd5102e204c40d87290f7e3e343af8103029224dc188c41f15c1052612f806d029218847ea881b0ebe204c7c688170f7e1ca4188841d8d5e4fd2188cae71282107a117c22f16a1052603684270a9618847ea881b0ebe204c7c688150f2a205c3df872904be0a5423d845308ae0dd420f856b00da18847ea88150f2a3ffc23d881307921e2c40b8fbf15ca1f540a581490fb60ee44b28f970a1210740e4890720862a8c1ad8311024a00e4055879b04061ae4373456b8a9612b41f788350af6241c965854d15d5040e03686211faa204c1e488150f2a205c3df824904be0cbc3338d7915c2109c1e88ae71ffe040c2b084ad106a26f44838ac30a1e182c7d745619af201b457287db0ace4c7c5514509902a1e543108fff084e1e2c40986670a1e182c3f7827d1551097e036862104be2e8c7ea88170f7e14246bc8ab08a13097c0368ba30c423f5440d875f10263e3440b87bf0e52232c558841f8b6e167411f87c10fba21a41a285cd0692087c1cd812d083d09b622385d9061d097e03688970c420efc5a5424980da2cec2df86212282205c3948fbf15a230bca1d91751c2d046e0a387d481cb046c072850880db293c2b68c8904be2d340368c87065e32141368c27284a0a1c954858704922f8c57194290c46167439983c3040a152c98d8c8280db19d40369425050e0ca411c8ae30b4e153c2b5425f84be15b4644425f8ac201b42b08c8717322b8c7c888011eda097c5f18ff91699097e5278ae31f2220047b688091f7e1ca49828b4d0472161c8a085bf25de079412f8741190115865cc8a4f0af2309c26d8c8904db09b42b04579927e10dc9cd8c7d17c615b4644881f18d91576214894c84db0c2c0368b4d190a18441368c890d56025488a873d17320bb496a426d8c6218442ae8c7f0d5e09b42ca90ae8abb0b0c49e89390aba1674571455d8b7209143ad834903960d1409686970fbe4c7c2e682230836404409e874504ee0bea136c6110b7209143ad8697068a1f7c176855d263d01b66138b4d1272321c0368c8104da32122b6c4db149d01b6643806d184e2d342bc856d05da0bfc96a8b988af3152c64292e50fc23e3436087b920c115b630987fd0ada32243a58ae28adb0254642406d984e2d34122893d12722f8c13e8fc90ea234247df87bf0eb215b464285b90b324cdc036834906224b942e682f3025a02d4075456d97c62d349768c268ac32f8c2b08ae28ad7438c6364561a7be32122a8cff30e99153e406875f10121ca412988df0689111e2158fff08f6450c22345218c72499a28ecb9f0c862f3a28dc86903c6141a28cc4e901f5145e3188615074a26f20f4d0cb03d1142e5aa8ba5193e4bbc5774509a1f647e47d44211804e084220cc4191969140e3c0803d062113fe288857889fb21e440b42c98b7e156a117c5b725fa15dc117425d840a1544164928504b913ee5ab9411195113e680088130d8234da27ac329269d03ee26380fa883325744ad8c350f022d5a07dc4c50966129c07d8a7f09da03ec2538a7d09ea03ec2db84a70962137c52f884914a2211c3038fef1012200440687bf1eda1d7c7fb8a2d222a27fc50b88a725ca4b041a4839b0832088c17c870c89eb03ec2538a80898716e434444898c5a21aa236c55927ad03ee25884b308da03ec52d8a4d14b2181c7c185b70de6293c8b2938714ad03ee25980fb14d22a5c242c7ff08ef1eac40c8fc088df182450940fba1b203ec533446d8962) (q (ReplayFast.packedGroup 6 0xaae11d822e842315dc85541df8e520ce20d8c5b7061a47b2089c1df151206c454285b70226290c4f3823f0c861f042ce925723c6294c04d87df076612d42d78fcc83bf019c0d8ca870226290c427884d14021e0454241138222044c15e81df04222a12089c11115122a140d8832d0c22433c52982ab08ee044a155c85115122a140d8843714ee04441968611219e294c7118a6d0c5e236c4618a19051a4bc451741df83be06c454441df93ce0ca450c8a870222181c0ef937b145d077e54389e7022244ac400900710121ca41948a19066a2a140ef828d064e28042c083cf25ce14e42a586a9150508460d88a89150e044430393d51002401c10881df226d0846543860727aa16645178a01280a286414389e70476153a0efc14702ca443c53b41b18d2605a6358815784d201ba089c14702ca4c9c53b409981c6437204bc53110b60aaa047c0db022e11a40ab407780be018c137806e800b001473b406f9e7e023c78d806f057e3b1a037cf1b056605a41088e57028e026479d81df059e3a6406b81131d6201dc0378389075a3cdc56d923d0db61bec168810480df026479d806f0362025a03bcf0f1d32395c21e81131d62084418a92790796051c56d8f37069a026479d806f036201dc24843158db60c5437d849682273a64108814701323cec0e381df00de376409c81131e1e11041a6c43d028e026479d83ad07620e8c79b8f411e622b6c4b786da822704e4322864f06ae044c22f83708423395c0a380991e76071c0ef806f1bb20ea41088eb102720d34220c491000a064a108c0d901323cec1d4835b087a077c167806f0362467c04b88211e1e3a642208105058a0b0c780831524f20f2c9c4836b0ff6084218ac3150db5110606c80810df240e4376870324f222ec0a741b1813206c479d443d83be02e405a8e57247e39d21a6c13f25ea43ec06d8fbd1f66117c1fb42d185e63c3c79382d10cae3d0204ccf1b0566395c05c82bf1d8e3cfc0c78e990132138479b834d24ca1bac371840b088d0d3623c93ff08f612041f2927f08160e9c7988e7506d60d340a9d1c122a9026674c80d7010202e423c81df059e375c6e98fb7241a07340a9922b0936110421e87070e1616a479887010f3a0e3c0a6814f090e08fc13b83b7089e02648f5449b9d32035c0ef82cf0172054c7db83cb24fe4ffa0efc1df1cea070c79342b383223cfa0efc1df0565114e09080b505861e6a0efc16903be114c76b8087016a126c35a870689373a642298ed7024e021c05a81cd2466114c76b8e99024e01bc37786fb24ca4d84346849708f60a54177844d05863cec7878145828a51e424842c5858a125e090915885673b1c15f8f1a83bf38ec75841b1800a3c6a0b4d44b1e35055e22f82b280df3cfc037808f93563b5a037c4df02d23b1c0bd81771cae3a6403784a31ce901be0ab81691d8e077c758808f00de1304898416982d2125c74c4169896206c40ab82cf0966137c0b4920c836302e405a8e5722be39d20b4c1691cae064478d4169839a1c1c38080d7052a03bc0a381c70136020424d819282af12cc0ef8eb109be055c0d88ec7092e3a6409380d71e36064472b80b9010248340e6829502d1126e0a6830b0661055e0ab8497831e3c6a0abce75092e3b1c05a84df1d32049c0ab449782fa3c6a0efcf3f03be13ac79b41df83be3cfc0c68e5703be114c76b80bd0242137c0e687070e121bdc81c849724f6028479683cb24fe3cc479f817709d23b1c58d8f3a892f3cfc04081771d8d077e2298ed7017a3cfc09084df1bae374c74c80d503be395c0e68fb70e0e1c2437b86ed2452383c00484270c5209d430786d30f1203ec23c844307260f5438741df9e7e077c2748f3a83bf114c76b8f3f09be077c0bd8ec683bf02f4971870724ea1b8c22881df1e61114e4d58f3e888f455473a41df881e077c73a42d1844208747778f0105a2400a167cdd9025e04b409081271e763c3c7588e9921f6036c97a82d9059e17a422f823083bf077c8aa443b8476150a08dc6150236230a21cc00518b103e601680f888430fdc142893a883f16f4102854086eb122c04a4357a0f60e921a7c5a7211a475c129432390c6219c41688290e9620e2033c4db00cd028e051906080cf044415e86ab0c56290c191832f1432279c11f909914a6184448180670ea62a0c3d590a50ffe12b453b43238d56426452986110c560f8c7c084ad150621ac53b42bd8c221aac31582bd065a0c8c84c8f8114ee294c4358a82857b0cdc3f94111806e0af46604037806e32fc57a811112e22d642df9393069e1884655403794c2044401b8c3727362fc45d492f1197904465308b590b7e00dc61b92d712be1854143815906524aa4a128bf104722bd431187330d2a081440b881319761ca47df83c911d650ec6558357196210ac1ba8cbf257204421bad43d26890d5e5308037186e4aa45ac85bf17e2188c34a88130d822bd44af84370f9e32fa1a7c4d714c10ce698b82b882233e246384037806e2fc415e8cc1197a4b5c80088171f7e1efc5ac8125263e0804102854b1a8232ea01bccbd006e2ea41428a61069e152c1ab833905fe3dfc088809486af32f41a7854b006e2ea448986b119822bd432192b918e10d3e53084db198232f42db92d71b521f7c92b8af4861b190c20f4037857a330465e8963006e) (ReplayFast.packedGroup 6 0xd845d386091f224b9c13490f123fa0d3c4048cb31b8621e42a581e3230a31ba1b0c4030d6210d452f40e196ae2bcc65a85a704760f1c20186ad19720d845d382870a9e4f542e980e12281100e9a783c786d632e41968329196e0d845d343bd8d56055a1c5c5d90ba647821b5c4db14bd0d8652f8af31f2220047b684d709f50426090903b02110d661cc839d1ead0d0e09c82e8867f078c434433d82720e2a0efc32b106213b47c040e18fea205c17681de801f003c070411b801e046a001c00f00050c8e00793d28613003c6c142e9801e22a2009c00f00250a4e0078fac84df003c47a4267801e23ca130c00f0a69093600788ea846f003c47341c9801e238a06ec00f01b906be00788da8337003c149415b801e234a053c00f119901ee00788a280ef003c1e34065801e230a031c00f1181018600788b88053003c014405f801e01ea025c035146e131408986ab09aa133c5158a2d145211ec84c8a270093405c20b87a2808b11fc0e484e4806b27d42dc84c502260114513803513b608ec3e7869f1012152c3948fbf266a385c1008260808b105c4538607145100d651985b513b61f3c34f88090a9634c439483610c260da429c836703c64a4a00dc5b706b1006634993c70aa1005e3e484e2801f011400784f700ed00563ef9398801f056c00784b528860112007c01902b6003c030805f002e005401a81010036012403188f080930c8c022805f00ca012200dc04b06460064349801b06160cf200dc3230c46056c01a801b119e0bbc3fa88aa8037005c030815b006a0404007805f002a006c03188c4803701840ad8035002e0404007805f002a006c031c32d03362494053401b85de012c007815b0032018c03080350612005c08083230d26011400d8065067e50fc74e836b07d206bc0ca404b801e056c00c806300c200d418490cd009608dc46282ef1e8508de025815b046e22041918035046e21bc40f88971112132c4424237934a0c8a025c15b001e433400c8323008a017c03288f10093108c4828877008f16bc15d4019801e056c11b8061008a47540258323008e006425a8843109621fc41e401982b608dc0078061008a47542048403002e00d40808197032a0cb400c883a808f0c8c2dd80610092005c02384ad006a04040ca883b21aa17fc2fa82e905da36da025c2370096215a11bc15b273608da025c04b0092170c967415b80c6017c13383230d261ac40374035808a4ae4a21400f808a003c27884eb09ee00d413784c1108900d6263800f801e05640ad81470646093401a89151f16266201ac03512561a3c4934035806a0d0c26b8984849b003c0ac8237808a10242019443003319b400a80190b5e093411b400f828e0c8c349806100be01240318065077a003c425843d10ae3fcc40987a50792218c24c832d0c220edc867883c877b051c191816510720ef480f881b1f82217a1dec7dd10510d0e31090d0864701dc22080450646114c02f80150032019421183bd08120d0c4ea866d096a16bc11b886104990d0e19189cf0b3216d41918045082a25d49588680864701dc02284db082a1aac431882d0986217a137c04b008e2d920c2c62d0a8d0116022807682ab08ec5b040458646055433a86b1099e1a840aa84db009601144258843082643641de883c82ab0c8c22786ab02aa273c1a18997030a254443f896c830b01140258837096a4ae443088e5116e249c09ec2770279055619186ab02aa18444d485b7068626340c290cf12860edc97e897904bf135c0894185808a012c41b89a9065e1a1c19684a91236222c26b86430576097a0aac6ab030a05520bcc7df27cd0556191805f0096012400c8045008e018c308883708ee11a425a92b9219e05e4254933103ee09bc0d7818b229a19540aa447786460d0c02f8063133e11dc26b898b0936255c25a826f1e69126e4e9849a88ef0d0c23b84dc868712b41a1449b8b364c6445f447780c2017c031806509ae2192234c05f002a011403185b704e2029c7388e5122ea4f9c101c7df038b3db47e041858d56105c0c28323038a017c03184b5095209bc26b81af288245320e2c4170c2205e40c2c9570406135c41e4179808a012c41b84b5219e12a4998818502f20712227c44f09b6218a227c3230d610d0e26884a88647113c22084f30d5e0c8c4e58343132e12fc42f43439fe6204c33b896c86470c8c2638862864716647f988170f7e16ec2e58ff310261b048c88693009601142a5854d098e20dc2348f7f0096017c1a1858f1f560c8a234c01900c62374309930a88831ab4220444f8d5a1abc229844f138612ec260899513023e0c4b3444f809601242274453809601244e3844f8b8643f20f2c1e5148d111e92b87df1af111063a38974887b3fc426e44378c561aac88b43618b5a0d8220fc22f0ea10ece20b83b713250e1620b889086e30e1485f435788fa1afa1a6c62720e6107c3e385691b1d0ce63159121012a197a18ac59b082e0c366e387ec84bb097415c42e188a60cf216ac621176d0b462978230859f1d4440b915a857f1ea440b85dd09290aee2db859d047e495c3e087df1bc5002e170800b25e9038630a899d11c60ca415d92a90ce6145c17f8329225a19cc20880e1222618c415d8615051a2674477858104960e9429a82e906aa38cc11242bd8446172a159c2d50d15))) (q (ReplayFast.packedGroup 6 0x12d43489455157e028c13e8a2309ae2ee423d8a230cda09a40ab8f390d060e1c79181c1136d028e0418b2f047e0f2c83085b901461d4439491752611001604194550b2e075c9f88b230cda16bc25a800503da0bb4177829b159e1844348863104d22aac74b9431059a4d5a0f6c277266e2aaa002c083013e075c9f88b2304ee51542cb830b0a3e24bc0f882a5000a14a40f687ba83e31cdc0f6cd09020f1fb45554005887e07b425a81f10b5e1a44002810683db12c43a38c66820f0cc425a81ed03e2041c8cf41f19e723e1477941ed83fe09c477541d7861619d419882691e3212c40b4409f8a3e124c079809f187e2ebc306859f04ee4f645af409f975e124c04f41a187720eec04940f38532332a041c1a1010603cc57793f1186503ce28f808309de068414e851f010613bc1af85a1076e07c40d0860d1136227c0798355164503ce04181a103e2147c27780f30c221abc590854d09122c7a079c29d162a03cc5378b0681e7152c8908b1f0a9a2c82041c08303422bbc63d842903e2152c306850f0cd203cc653832d194a153465181d717da480431491211911075e8058a5c81e72bbc0d0851f1f222024394850a810706842498083013f2bec1308ccb1f22202439492ef16bd020e0f881a1054e03cc44f889b06be16841db860d0a3e4c9c44e89350f521e9c0f6839d0efa1e2c1ed83d703ae02ec3659039013e020c2e3945881e70a9c0d081f115ba0d7c2d083b701e61de41ed40f39136227c1af85a1076e03cc3bc83d681e702040f6830b0c1a0e6c05d809f0db61b5c367870105f203cc0eb87910e7e0a8c13d814c86ab19e48bd8809100e41343be878b21ea0f6c95d81d703da02041cd80bb208d0a9e0d0829d83de2b720f8c1f103422d5482d8aee83e320140f881a10926147c14c8ccb079e2d7a0f8c1a103e20a74665942f15f50a760f8851f09260a6601b84ee83e3201465241a183422e920ebc42906be22840958442834316845d7835f076e23a447687ff100a427c56e87a90f4e08841ce877d0f160f5c89988a1017604ac36587130342171c5eb41a183ae093c0f840e197ae2f2420b8ba4817f188c69f403781c200dc05f86150656077c1308b5d05323ff457c8bf50c46068214cc15903bd09860ef80bf006e10d46644251854e18ec212936d00c9077e01b8a66817f00dc05f8cc914ce2eb49cd941724aa2fd20d0d0cf1efa049205fc32d0d564d3a01bc3bd006e03840d08cc30b6e241c3088b5b02ae08ec3578111017e077a0d0c61101c2068448f811103b6077e14c812483b716dc1db83c7057d0686a0f81db15f606842ce85ab0c22038419690cf237231ec9869303076e105c1ad835106aa0f5c157877f217e1fa466385b527cd0686070832b050e09440ef8111053a0684192823916be16e421141a18656058c7c085ab0cda4ae40ae816102ee098444c81a106aa2402211c0bf257231ea14ec1df02220a740a387f90f564ae4211429d8b6e0cac143829c84a3038401b82870656330c2db891f022209440a3829d864a08e405f92b9024909465108cad0c5e0b9421285da806f00dc0edc91f022100de1de80e1006e2bec134815716be16e411d825118f64ae457d85b90a3e19b4a248baf25de1c9c395876d0fd633149cc863706b610540ed88b50d0e4a7a128c5970a1e19a41db92f927cd00de128803685330cb486742519f82205c19685b70f7e18449f390cf024900de48f80368317062c59f84d713ed062e2178b490c422d149e3881710261ca43df83c90d8211045a0842b202e2cec0c58b470d022cf20c5c42f16922d142db86670c22433c95c84b5154209a45929399082a38f404d818b2612094474b8575053a0a643f7444189a227da21ec6af02ad10be26d89f687670ecc5af442d8206326a211d10f09320edc09242d9822233f444e8c9a848f0c545b642438b36105c98c87e1079216e41db80bf1f1212641218247085a10bc9fe4285850a185497a83a505b23ea220cc66d07ee4d2488d441382063292201c0df02010f8e25a82ba833308bc40b412598ee2d2c2098c7b15c20494612819918f216dc20188171f7e1efc7e78d790402152c6a083e318e9100e2098c7b1f8231da092c41318f6049463b4199969631dc0cc8b97232220047b68413223a31ea0ccc41318f6100c612819917c24aa45264199949a31dc2098c7b2002205c394867502d2104c63d8403184a31dc0e794250652056428c8ae104724ca40cc441389b62932204c32d00c909be194826e87c743dc1f18be0862318541438063284904960928ae1048b16dc2234125926e049463a861f18ee3f5440b881310361ca43df8f8d0ebe0c42092cc77024a31cc2a985970aaa2d2c12285b7126624dc57087c10eb60d241a28141017202140969172824b18b42a589370c2631dc2018c790b56410c85a927f267a2d2c10081250e5e3efc3638f8d0e4a1d743f58310880731dc2cc858d16950f8e9cd8a4c878f0edc20b85c886d708fc1a74361878e03860708c3506d632e45798cb50c8631bc2d7836b1972038461a836105750f4635583e286c3038461a864306c10f1e65b80e108310d8625a8c6e81c303841b083bd19710d865ab8cb50b7203841e383d10c2204448678c6f27ce1f7c7b68ff917de402c52f40e196ae2bcc11d8cb70cca0f1c65a85b901c2) (q (ReplayFast.packedGroup 6 0x37c46fa84e1073202f46fa80ad1b15009603b8d3d007a002c30d8d4d005e00ac6c58df1006237d42708399017a00946ed801d236e007496486cf1bfa087c10d8da50a7636ca03bc0771a3a022c3598de880ef002c30d802b1be200c404d80771a7a023c7da8192811f186c49140779b16002c30d8d4d1bea138425140318056362c0128ddb1be2002c6878139075200c46fe82350b0601dc69e80c91a3a023c1568116811f144c22684671bde2c048df9276806304e405e800b003a14542898223073600c46d2822d00be25540648d3d1a3a00f401691b300fe023c04980d3022d00c6111800b0062023c407861b1ae63534030c1ab016900ae0128ddb001600ac6fa83a90026018404c8dfd0a6608b46d2805101e243a2028c0310a22143c028808f1a321dd2015c0cd026a00946ed8df1003a0e640158b1100be36cc10b8235045a01046fe8da500fa00c43e887af00ba1b3405b8d1d236a34f2015c399026a002c289851107560e7c6fe8def00fa1f2c3b7837b089a0462012cdf10016343c2898511026e08cc0128309005627446fe83a91bde04746c5804d1ae60df424781a51a790476119802b0712002c28a85130a22143c08e8d4d0c3611347de837b052a0ac43b88da50e2608840f9411d9be202f4021823300560e2400e85130a2200bc08e8d1d06f21dbc35f8221023f47c46d2411d81de37d46f884e1038e026c2518d3d1246071c09b800b1022064a012cdf1003a030c0648d3d1a3a00946fa8399023a03e2012c1370016343c2898511036a11946b98117091e00946f78c65081a471208ec05b019234740618d3d00fe03346c58df109c204742518d4c823b002c68785130a22186c2268fbd0c2a0aa415b8def06f646fc96f400b80160b4c6f440c786f237ba04bc3a701a200aa027c5571bf9002e0278db3001637d416185150a22376c10d82090e361d9404b8d4d018e37ac071c39500ad031e6ed804f1b66086c16185150a22082438d8713012e353405a8da52236002c6fa87210fa201f44a78dfc816b1454287829b03e5025e0058df51bb60b0c28a8511009e36cc10d82090e421f4403e8dfd1a1e02d46f58fbd10aa18c404b40b585861454288804f1b66082438c8041001637d400e8033072a1afc6fc8183031a362c05c8d1c80fb14442878223073a155a02bc5130a1e10fc1b2400b801601f405a8db305ae376c88d80570446087c2f78dfd1b4a0b040ec853b0a5a38cc7f640b580fa086c10e8ddb0147195c6fe407d8016353401781390586007428a8511009e36cc02082090e321c1c03e8d8b0146031c69e80b50d7e0e2424884df003a4eb2063c0a300fa0b0c28a8511009e36cc10487190e3601040058d4d005e144c9358d7301ae1adc0408d1d018e06f46f440c7a4d6362c6a6802f027200747a28025032e49a46f580af1be202f41c986be815f0eb48c340a385861454288804f1b66082439087770a26028a03ec2c30a2a14440278db304121c843bb851300fa028e226846706fe37ba03ec2c30a2a14440278db304121c6c020800b1a9a00bc28992731ae6035c35b807d010e46ec69e4099844e0182047c4671bde010c00e805107224a2a02cc0bd1be2370c11382e880af343c10d8223043e36cc6fe8da505ba0b8c16840518a26144422684671bde0e441bd404f85be37a2005cd0f1bd20704005401d8a2a144402b801d1b16049c09681211a9a376c6b0804f05860b5c7de8db30e22038a027c01d1b1604846b081271a9a04b46ed812f1bea0474687808e803b02bc00e804d1ac2047c0b58d4c809b067c04c401d815e014402c85131ae600746ed81310252048c6fa8d4d1ac243ec30d81a5089a119c69e81531bdd00766b980db1a9a047c6b0812b1bea035c027804d00ae145428981d71a3a031c11487cb0e32024c0438d3d034a028c00e8db28453195c6fe805900ae1444287855683af35cc06d8d4d025637d432b8dfd01ae013c026805900ae145428985110a1e020435b87cd0aad038e28a850f03ad02be0578df50256038a0ebc2950562075a057c0af1ac2047c0714207810207fe0bf8d1c83e3021c0f6c16b1ae5075e0f98da4815f02bc078c1a71bd1038e6a680db830637e2057c2c3009e013402b85150a2614440788d3d015e034c07180db1ae6353404381290d6e376c38d82d7041236ca057c2c300b2015c08e8d0f0a2a144c28891ff08023ecc226845f1bde0fdc1bd87750e3e082405740f180b2015c08e8d0f0a261444060858523fe10047d9844d08be37bc1fb837b0eea1c7c00e80af9b660b5c6ed8fbd0252353200ec5150a22082416180af003a1b62051c2d7237a08a2000c2ff0001027e2a58fda804f15dc1174023850e046a002c0050106008c0b481d7004605a413480a303da07bc00280830a3e243425a8b4920b2428c2a58a471dd60b046a04023810612c405181ed013e10a43348269095e07bc28f892f1dd60b040fe920503fe479477e80270046074c4d88f0b00f201d479e836f02023cac74b803306ba03c414b81f11fd63cfa0f8c50f1f2219fc40486d30e5214f47cc823b0482081a0f6c00515be020c4868b230cea027ca27815683af12d42d7886118d5028e5118005172a020c05184c71791028e26f826900de24343584005813e00140518bc90e8e055a051c083013e075c0028bd90b5e) (ReplayFast.packedGroup 6 0x35402d807f1a3a05ec6fc40559be2002c6b08d7301b2015469e808700b501566b980590102347402e86ed0e0601546c58009004a15cc2ea85e11bf206346a6926508861e248038d09092a178c0a8405d80aa362c0058d611be202f40128df5007e007437c8497081e38046f78655071a376c17986ca80b301546c5800b1ac2036401f85150a261adc35d86f90e0a125c0058d6101b215cc2f08575029a053c7e49025092901560048deb004a37d41d48df10016358401f801d0a2a144c0a180551ae6036402c8d1d005a02ec04086b701261b5c02e8d3d0182017c10b86cb071a49e49628dee80bb002c6b080d900b501660c38df880ab00246f580251bea0ea402a844d011901560058d61001237ac0b58d4d1be205c40198def08ea49fc2d6816d266100ce28985110c0500960198d8b1be200946a6800b1ac2015406c81ec80ab37c40198d8b004a353402c8d3d00aa01740b582071ae501760058d61007e1454289806b0df2017435b40599be200cc6c580251a9a016402d805d805a07fa02dc0b70016358401f805680b300940f88d4c804b002c6b0803f005e035401280551a7a02dc02b807f010e34740b68d7280af14542899088804b002c6b080d5005e0e6401f85150a2614443f38d1b0df237bc35b8df9030e347403f802480ab002c6b08451081e37ba019cdf109c202f41cc80091bd6002c6b0801d039a1c1c3b7802b1bde49fc1e5870e8057144c288845106f50026289850f001200cc6fa839501c60d8c6a6802b001200cc6fa80e31a9a37e40058d6102ee35cc06c851100aa014e2028dee806700cc6f880090a26143c02983cb06c60e5c6fe92c31b85014e0198df100a6370a019c0090066002c6b0803f003a144c288850f07260d8c1ea8df91a3a015c6ed81871b1602f470086511bfa088c07540578a26143c004839306c60f5468e8df900ae061c6c54057814602f4289850f00120e4c1b183d51a3a00cc0058d61007e007428880eb0442047c6e140538a0a3802026c1771ae500ae6f883d5003f34740c68df8801b194470040098ed61d8c3ab871f0dc61bd4006838900b60e541c983971bea37c46fe80091a9a00ac06280cb003d002637b80088057002c6b085150a2204fc14989451bb64a446d9400980163584707800905de195c6ed401f9a3a49bc69e400d801a362c3b186f7001635840158df5003e353409f804d017a016402b8dc31be236cc6b98003058a376a026cdc30016358401f801d0eae00cc02e8217005637d400f8d4d027e1d8c3b785130a220ba46f8804d1a7a030c47d80c6809b00ac6fa801f1a9a04fc3b386db0ec61dbc01980531bde01340648d351a39014e289851106f1007e0198757001a362c0158df50eca1c243b186f70ede002c6b0803f003a1454289851101aa024c00f805d00c234f46e1807f1a3a03240298ddb02b60e8c06340538016358470782c3043e086c6d289b91b65007e0068d8b0eae1bd43b587170016358402980b9017a370c68e8df1000600246ed82951bf202d41f6801f1b4901860058d610fce113470782c30dea00fc00e805d1b8637a40548d73290a4b8c14a82f109be05146ed402b801a362c3ab86f5001635840158d4d01aa10fc07b4057817205cc68e402b80661d8c0068d8b005635cc028c1771bf100ae37b800b1ac200fc28a85130d1a036422880931bde021c012c40f1a7900363b18033005600346fa843f004a3532006c00d019a370a006c76300660034a4b404d8eae1dac0058d61007e0074288850f074623ec10b805d016e34f46e185831a3237f2018cdb31bb618646d2402b8eae1bd40058d61005646246a6402b8ec600cc012c00b1ac200fc28a851302fe05ac68e8d7301020364049400d8016358401f85150a26068c0d68d731a7a0364015400b8016353406d80308017002c018804d1ae604d40128deb0066145428980d700a2069469e803d010e024c35b87630dca038c6fa8df9001a02bc9708df0801b00946f585130066002c018804d1ae6035c02881a51a7a00f428a808701261d8c0718df5001a1ddc288844d08ce12346f74051801600c40268d7301ae00946f5801d0a22451422680510ee212346f784671bea10fc8ce80e280a3002c018804d1ae6035c0128deb00661454289876501c637d42338def008637e435b8081030e3472018c031038237a2018cd8b001643ec6a680251bd614440188df5072a10fc02b87630eae1dbc37a926501ee35cc0698fb508e6113410a8dee8063002c68780610db100960128dc28057021c0494025801600941d380311bb600ac6c5813511ae029c10b822d1bfa36940288df500fa1f3438980b51a9a37a40d390fa80a304d40058d0f00a2045c030c2db1c0100ae01280311bb6002c015861b1a9a01dc6fa8343101e085c1168d7300c2369203bc0251bf211e41f280fb027500ae01280311bb601446fa802b09be37e41f2813a80a304e41a180a7042e08b46fe80511b4900c61198096805700941d3802b089a00c4045839d1bfa029c086807681170074243407785da3534012801d1a1e016c1c78def06a2101c29580771b4a02d43898709275a0c1469e40778a62084a018c0250f421ebc03e92c31bf900ae22680d1003a04cc19180a700be376c6fe8217045a36940288df5073a07d403e4025805600c4012844d1b16)))) (q (q (ReplayFast.packedGroup 6 0x205c7df843b0f7a15ec2c382010d220c940c284a101d244d202ec02d0a6e16742db808d00ba02ac98c87df1eda1cb47fb81b30f7a307c31082011fe23002055c02d011a01740ab86930d62167405583c30c4618842608c00815700b4046805d02ae1a4c35884df006600b413485370b6e02ac40b8ff7036628dc31084d7180102ae2a9823b0b6e199c7df83dd255602dc04480ab0dce1ba43b08787117a0f2c1da83cd06f23cbc1b68f2a811b055c34986b109be08ec2db824524ae190c3ad85530fbe0d241a28bd1273101760ab86930d621304134802d0a6e16742db808d00ba152c6d4905b07861f8c2e986210eda10745db405d8a420172046c2011f3a1ccc889929f05a9017652386630ce61a5440b872925de2f4c30a89bd1efe04e4805808c805b004c02e869304d2055c0198f18802701742ce85b7002608fc3e0824524ae190c3ad91e306920d143ef8085017204b49cc8611005a433c05089491399004e009805d0176031413c900b03be121453c40c5817610f42db8c5727ce29143ef87bf1eda4f1c62284cd189e0edc15f40bb80ba1844867810309ae2952009c05d0b6e0164800881710261efc1e493990026184405d4013802610f42db841718ae044413c8ce90ab64c9c6698147035d004e3088693219e040c6158125002618bc143811b191902ee80088170f7e4bc421e805d0b6e2f0c9f390cf173d01762db80bb00ba031402c92f1279e2f341968b8e818b017406c832d087a0b0c062859d0d26055c34386850d06018406d80df123a24840c580e3188a18849e387f507862fe4399801b102e205417c82f70396106c07584e11f7e1e5435f853f25564ab422c40e3865a01740ab86870d061a4c03080df031616dc88e8db7102e0bb43df8d850871037e122905300fa152c176843881b7315c32182bb1929036605d85b70d2626bc4d981570d62137c546808109ae1a543108cdc80bb017426b80bb0b6e036434a8621065e337206cc81b0ebe204c7c688170f7e1ca405d832f065226cc0d88c6080bb02ec02e8a8c817703142ce85b701b60a5405d80d9036e47f41a7839b04424d947fa87b70aae04b43e8874905f5036606c860714c502ee2ce85b70cce35146e490010c460bd440b881521921ca43df87430baa176439d930927320b2c05d8879163226d48cd40db81b2286c8c888011eda447450140d98cea031434980d9066219cc0ac84f900b20a3419981570d6200cc0e7863102162c2c9ea88090e524c2404d81951f7a04045b1864b01bd036626b8329137631144158c38818b08ec11f818b047608e41948b2b25e201649828a0280bb1a4c1968907148a017406240d581aa243463140d581a6134454740d382ae1a1c1de80ad077a167406a841501a5035611f859d1c7a026c12b87231a121fb45b940d3861a2dca056c0cb018608fc13b866b052a2d7c5b680ad0c1e10a428885b5141608bc36a862509ae2d9a065c23f0fda16e420f40ad96722ddc3188545081a02b2064c6870e5233d498440c78b6a4a9c0bc40c594aa190c54740c385de414a060c5ab015a49fc71940b583de1ca429c818a816716ec30f8fe9006d02be3298fd2815b15642a3925f1fa502a601b8c3e814f056448840a3a282062a04cc1031865025e21586691eda47ec5f693c717d5023e5338a3d0c862782046d0e90c620e92045c26516d9021e11f8e391f8a095c129926f0e2a0752041c7470d5a29aa040c5b7102e206c3df875f27324dd46bc407f8b6e1d6c34b8349068a1f7c15e812d0b9617342a9822a80fb190c023810280ef09e401b406ba282281a030cb8f008e147202fc6ab178100c60ba803080b7194c965405998320056518801509b6307200ac05b120e005402c8bdf0c862fa402ec5af07c5016e00a805d170100565f980151836181c0e28801188d005695c8be900b6241c60784170b6e071400a40598b6e017c6078059183607143ef93e7121a2fa202fcb81123e017660d890704323e4202dc4af123e2fa45458bde80b3016460384cb17fa2fcc4158c1880b31b0c5f94057850e18543398321093a1a94118405582b2044a014c24b0051014e18380ff113101463559098809f0fec28083fe809b33e40028d06809707a41b940359cfe3b1421f8ec0806713b4358403182ee4d6a017c083193d00ae14280e4804b15341e140218c4210ac86288010cfa158c2b392fc803f136c01a401d8c761082009c35310f5003626d804a80170e3c1ac40098c4e0b1a001c0250006102c69e4003801635840018d4d01aa007c01f80091a3a02cc03f8056801300246f58025251200840128009243e37aa001c0091bd600941d3802b027e000c68e83e90196497402f4003800600246f58025001a37f41c88def22fe37e2006c00d0055000e00987191b8600ac09f80091bd600941d3800b1ac2144400180d105d22c441168030802700bc015801f0016358401f801d0a22143c3e586bf0172362c6e18013009d00be015813f004a085c1748dc2805700940048deb001635846fa802f1bf245fc6f7838f0056060c3bb8d8b0dfe1a34026402f804a002c6b0845100a50096012801f805e00b400f8d4c804b00946fa803309d237e2019c05100aa06e46f88df91c0205dc24f8d4d1bd2002c6b086a309ba103c22680331bdd014602a8df10016358469e80511a9a) (q (ReplayFast.packedGroup 6 0x12d403c8017218a10543c4940d06b6404a03cc4b50b5e023433a890d0d222b5c629803180820212008c42708f6188450e80110c1e427c7b58fe9002e431448383d307aa15c47fd4011811a2c340088cf0801310f4088803101b6002403a844d013e039408185af00f1027e226808d087a19d404f842d01662c24676804116d102ce21e87ff1c461ea4589844519f5027e21e890d112e315c56c8c5b278e02d440b4075811a10f4677800519f9002606d8031087a0444308844d0b56055c06f80790012433c486910d00ea340c58a80c518b901d621e8111089a0234336889715b2316c07193c70b3a16dc3188075102e1efc28390b903ee23f41184079889a10f45e480e5020612d44868078801310f408885ab0c221134046842d278602dc106809f016603a462e82af001103a6046843d1c4603a41d78c4c8167023421e8d0319da316c0598cfe801310f40748d0116e2002460a40e9811a10f47118ce281cb023421e8bc71776388c5e4409f8c1e113421e808d279a19ac13b8897162a340411f85110c4a1b54681859d013d038e21e8c5d171a316c9788bdc81bf0234235863d2085036e21e8066806310f4033803101b6113406f409f887a2c5439487bf10d2027ca0440df887a2c5495c842d011a33bc9df81110ffe1ea43df80df19fa027c821927f01c634042e192ca81c705545b8409f8a96156404f85ca815f0cbc7c08835015e097206fc7ff0f521df41af8b0315b900c621e844d257210b408880db1c4602345848643189a0a1c2db8621065e19d434a88171f7e037c19291b90b0e003c5b48c05285200c49b4931d19d5037e21e805481b710f422692b9085a04446818621087a340c046908f19d9001e21e8006807f010c01f845a81b304f455340c581962dc205cd4531a0d02de31680c080f32e3455c82bb178d01d6318807900ea157c180865f0872124204cc6ab0c5618ca046c4ad0119023e21e862f0c7e0c5a046c4cf011e134413c808d141e023c26884cb087a044c13c92b9013228f45248a4b143a28fa047c4d104f2132c05b84cf017210f408992b913da27c44ef8a11143a023a05cc0b709a202344ec40b7899e1344265808d087a02dc03e8a23257220d405c81130cd629ac51c8a8f14ea2974213847b04fa18a47a640b7811a132c26880b681730cbc4f440b7943e2a6441a832f134a27a451a408d811a134413c84cb099e292454c8a7115ee27b204fc5b51a01023604684ad0996134413c84cf013e01f4055c13d13ad027e13483411e2227c482980c30b3a441411f82ed05f21d4468487291f7e1d6443482570692078c05c8e3725ea05d47558ebf0f364aac505408d84f21344046827904d201bc3558a4a811b062c2dc8269052a19d4349834100de27740208f110556251c40b941280530a440148326804b0cb433a85b704f200940188617219e027c05588170f7e4f9c04684d7144d02ae3498ff3278e21f460483710705027e867827920163f0414685b7102e204c3df83c927ce02341288a50804b16dc01280130c2e02ac867809f140a3fcc40b87bf27ce27e2012c59d0c2202ac867809f140a187c01240ab9f82205c3df8d79270e023204fc27927362ccc598887f006d0216016832d031601fe2ce85b7047e1f0412286430eb6478c8fa92eb010a15541a286df06910106018804100fe18b406d407f82ae1a4c26f86b10d0a1a1c0168537013e291c321807e813f055c349832d0d6101fe016824525d60aec19783c0808300c401680b70082027c03f80c4813f00b40ab8537087a1a1c3428c970576516a020c02d016e027c020861d0b3a02aa020c5b70d2a1ccc40b80410e52095406c40db8b861cc404f407f82ae1a4c358823b0a6e167412c89c101b201fc0f240d98b3a16dc34a83c317f21fd440b85550aa604b439487bf1c2e38b49cc40c5806200b429b85b7018a307c97893cf17a60ca452340c58b6e18b404485c30e62205c7fb87f71fa902de016850f0b6e199c02e809f902e3f02044cff1013e448202ec23b0e5221e470b4031805a08ec29b850f0b3a16dc02e843d0c22080c6bc854b011200c405b80c50c86448471a8a4725e240045e28817050e1d3c1318cea818b00b41018089006235e42a59121016e10f4308802d0a6e433c64b40b78d2600b41018089006218bc6bc85b70c2214dc9f38fc1102e204c40d87291f7e3e343af92ef26f206c486780b7148e0f0405dc237270206ba05bd3871af100c621e86110062023405d80b7103502ee2db8ff7182e3f5205bcd790a961b1c3de82011a8100c621e86110a6e143c2ce85b702be258440b88151026206c3998f7b0efa1ca43c58f8d0ebe010406c92ef0362078c523808d178a0a1c01d82b905da0d2c0e390cf04f200c40818ceb01da0442046c5b727ce0312044c02d040635e42aa85b7273208ec29b8667058602347e0881701761ca47df83dd0f7a4aac05b808901b2079c38e40d98c221324062d0cf020502ee2db8d790a9618443368537102e204c40d87291f7e3e343af92ef26f206c4523828d09ae072418c832503be051c12d8f7f0faa2ef2046c2031af2152c8908631040635e42a5802d04d208ec04680bb1faa177c3108d410b863e743989113253e1d441878b888177167440b80ab8b8610ea046c631040635e42a586110cda16741d7828d1f82) (ReplayFast.packedGroup 6 0x9dc01f4097889a0a5404680df06b6025c05480ad15f5025e307940d0f1a1e248038d090fb615dc2b7822f020e2b7a047c08f02ae185c2d58295003211340468413014e30cc196803700064f0c06f860f041a0d6c157940d012e1e22053c295003210ac334844d04ee029c0018125016e037c3078ca306b618943ec940c814f2bbc0658b54811f006480b87a70f52118c1db83cb0b560a542158669089a02343368051011e11ec3078f6b00c244f41ad8c230c620772047c019076e118c80b87a919920146394877d052a105c2e483d70ae216cc2da835b0a8a2c7c19f936a807f4d4c3c44039800a2f3a003c009002200e401f800702ae10f435580e100a1001e1de8006809311ec024400780721134046843d016639dc8cf83f1000e11541d483a30762410c0478655019e4ee2047c32f011a10f41448183019e0fba003c44d01660cbc003808f014e3b3c78881c11d5206ec75e81c305c239aa053c08d087a1372047c43d065e023c04682e509ba0a1c21e919f065e02340538159284a243c89f85810caa1944447825d041a4402059c009007e11ec197843280fb30b47f64051803211ec215844d09c61ed43d987bf07923e243ed8aef082615bc9cc403f8012004400c8039024a014480b87ad203e023401b807d08f200fc51e89e114d61aac88a905d145100fe0048011003200e409290170f5a407c046803f0166417426d80a881670ef457d403f8012004401c805100fa11e405a803f15f602cc56240b5811a00dc0548bdb01671aac88a403f8012004400c8039024a014419790170f521ca401f86ab047e02ca028c051175d01f600c8125202e401c3d88019011a049401b90170f521eb4394901f00fa2ebc61f8afb065e08fc7e480b397ee3324057c33f222501f6271841712e5014626d8a12807312d405790a5257200442268051128e2f5406f8baf06b612d405790a5001211ec008801910a64ae45ca8abf047e01f40b1842b0c4a16d411787510f1a1e5c82e8b7d007102be95c8011015e01445e740af80124ae4008801900a2001204fc7bf1876148a03ed2b9002201445eb4019811a006403e92b9011601445e0408b811a243484c86ab161e33cc0458c54810b1ca43df8f990ae24f9a03ec157003202343558cf9161e324c679841706c2422c859878d0ade01e63df9398807f0cbc9a74019803200fc02f81570d560234649824719f1017e30b851f011a433c7c986ab161e034c67c403f8c2e023401f92b900be3e4a01fc44d0032055c046866d0d5633e45878c93178208fc1978027181a44b4889841101fa078c106886920861cac2a587eb11a1009e11f8fc90d921d440f187bf1fa6152c4684019802e023400c803708f602341968f810d56324c67c8417161e16a45b693190fd21b142714019811a0ef462a40178c2e023425a8f9310a61aac62a4011801202340088617007e005c0138019096a433c7c9885315ae02146294019804e02341b0844d0206287421386930cce02dc0308bbf14fa314c00c860f2736205489e8c0a804f185c226802700f212d48678f9310a6037c1ad807d187a2b4c042c5b7278e205c155818a80fb10ac310860f218a1e24a0640798d26113408183b703b64bf42dd8061816e1d32013c44d004e02dc081801919c2405a013c617121a433c7c98b93155e16dc9e38817004e4bf200bc03f00121884226869910260f2400b842b1f12040c03088970189018625a86210d32204c7c6844d00c20efc8828aa480c32acc03e8bac802f02341b08009007e023444b8017177d00fe0088009089a4ae4081808d013e113495c81030c4211ec50e80790d2602345868a7d007e314c143939b284a02bc5b590031816161c399931d040a1d3201fc32f011a2c3411f8699134a20544098c0b0f163e3417f8631061e176420c401180120044226890d0206023401f8a1d006d00fe226890d020618840468699102a204c3c583c9202e02cc678401180220024310803f01461134046881510261e2c1e480612572040c04290170165018640983c90c2211340468675155e2e2c2158f890206433c0188b92807f00440048621089a1a6440983c91f1a02d42158f89020612d495c8061007e41748328a9c807f00fc2db85bf16590186349890700c22f2a01fc6210d32204c7c683c9085645ac3338815102e1efc07187f101ca0c4c07493a70772052c1408283018a1e5440d875f068e00fc7c488190d8a1ca482680eb0362149c0d086b70ec61dc437c8105201e116c23e844b23a20de2075c3b9085600fc4708abd03421adc27386f904a604140f58357201d03a618e93e5157903962bb824881c717641c5906115390316310869910263e341e488150f2a1e2c3ed85770ade47d413640b5802e188434c88150f1611340468cf1177e4ae408180b3a1160d8200bc6210d32206c3af88131f1a20543ca88170f7e1ca4226808d06c211ec2138a1d08ae040c0d892b9156d004600486210cce0234008801704ee47bc34c88131f1a44144838d3b08560d8200bc0090022005c046809f86c201e62158f890f561fe200bc009089a040c03c890d010a2a4c310842b002e00fc86287bb0cce47dc97e87e5102a159c1dc83bb1212052469d4085920e004c62f40178f261e541e488150fb615bc8fb40118c42113423d84270c1e225c00881030b5e))) (q (q (ReplayFast.packedGroup 6 0x2340368c2909aa08fc64985b7048a495c03f854b0e463234012c33f1fa5008e046843d19163134676864300ce33ba00cc3bd002a0064003808d004600940368c9117ca18bc97880bb1735009600380150032008c046843d004a33346768c050c5e4bc405d8bba804b001c00a8019004602340128ccf181618bc53e8311177e02fc5b540258b6e4f9c3ef8f6d20020092011c08d19a233e4046843d19de324c20b85a9181a2db498c87df0e5a38c40448cf680330054003808d00324e6c54082c3011a10f40118c8b004a3242011c667087a09a4046832d051a18c43088675004e33346768b69081216dc11d80410046214c05b817b19d6392c28884fd1fe5009e9cd808d0586009453e40198c621844046843d005d0056046843d002a009c3088631003200be19a86ab01321f0c1594019804e0054318861100c20a3421e8019000e00bc66b8d03065a10245b88147047616e400184bc805f18c4308828d000e0cb49cd8a99076e105c53a8a0b11620192013c01910fe0ef40178005004e005400c84290c6200e463180c118d600fc11d818a807300541de802f004e0064003823f00920014046803b016e013401c831516e500ee0028429007600fe2d483b70cd2031c5ea803f1a09012631880050b520edc3348cdf0182339c0638ce4805f006400a85a9076e10a4197802f047e12543d48729262e444a01dc4d7153100be00c8027077a21fc498892d0316090c635402780320ef40038027087a097a013c43d0092335a00ac019005e00542d4887f00760164031862f076e19a40138c2300a2342a013c07518422a541888a47047e417401387510b8e341203ac4170b520edc33485b5018e173411c823f04761f841e49327028e062c19590f880c716a41db8669000e339467380c714ea08e411f94251895016601d80150c2a00bc00c83b70852001c355862b277216ac24a886b0f521efc26a8cd919b616d41c2403b802a1854046866d0c5a0164195828705ca00ec35585c107a244fc0bb92d902c20574145831f051e152201dc01500b20a1c195862d003200bc43f861500f6018c03a824d028e4c9c3d3878b01022b7445081e301de00ea040d425151d01ee18580071312261c673824316cd016600c802f002a21fc003805900f6312c6018ce7047e41743a880270b8e337a03dc007003200bc00a80590b5221fc30a83b700ea01ec6318d07065e105c001899316e501ee03d8c6b1846417489081670ea101ee1db8417270e027203ac5ab08d901663168615076e10a435593b9204616ac24a886b0f5a016480f807520ba311203ac4d90675005600a806190fe006200ac019002a16a41db8669011a0ef4611804d00c201463eb8b78802b00bc00c841700a20ef421e80050072005417780c318c60cb41348f0507c23c52028c0510b5610f435581e100de38fc7b29093086d014601780190b520edc3348051170602dc5ea87d7165d01462d483b7085200fe02887a91f1100be00c85a9087a0edc2148669000e184401780db007e18bc03d80850c1e020403a8c150b56030413a8d031a0214442da913d0c4e13fc873877b03c6448c1274081803210f401780db000e00fc317807b0b520edc334808119f6304c5b780c10fae33fa040c43d005e006406d8007007e18bc03d80850c1e004c1ec92f1018223e40408ff31821021621e85a9076e19a45bf8bc301822f143eb8b2880f710f433a851f000a01ec5e38041165101ee305875503de1f14395873f25de0a8459a403f887a335c5fd8bb125e23352017c43d065e006400380db005e00fc042862f035e4e0403d4085890a335201fc43d000e00fc024cc430c86335201fc43d085200fc02486430b6e004c992854b0a9a02c2024ccfb18b6304c287860b1abd00fe21e803f18b60e841b88cfe807f10f432185b7122e24645ee80811fed00be21e832f0b520edc3348d0319ae30540178c5d047e417400187510fa6171c2da8cfd06e23402017c43d0c5e340c0d78147264e1ea43be802319fa0b642e3835f049d008e2d580dc8033008c00c8429077a00bc01f8b85047e50b416784950e523efc2b3856f12fe2c9a01fc3bd005e008c197803f10fa204c7c68049147641745134049a226078c21487f910fa1eac40b84950e5215dc4348a58807f001c26b806c805f001c01f806c80470cb4003806d00320ef40178023174a4dfc0d740238b3a18bc3088429004601241468b7b0c4640041e188170a963efc8908ba11c622c9a024c065028e176a017c62f1746008c6524019800e10f4036825f0032001c03683bd007e207c01284d714b10066003806d003200bc13b860f085201246508969077a3292024c23f0b3a4bac1de804903c64bcc1294049807e004c9fd8244807f135c52e402f80320a5401783bd016e327c0098c9c805f09949758b528033001c004806c802301040c5400989ae28ea003c007052a00240088019011a0ef401f802f010a341c0248298810b00240088019005e405c3d487bf077a118c1e58007087a021459088d526322aaa042c019202e1ea439492ef010a2de2017c0090022001c1de803f052a006401786110012004400383bd007e0a5400c890d219e023c00280d5120d023e59080b918d500fe14a8019085619a4226861702ae023c48690cf128e037c04b835b199231ac685860f281a) (ReplayFast.packedGroup 6 0xe4c02f89d923f60054030800113b9018602189f10096016c4f18607222219e44008823104e401c2628113100e1e2c8a3922310161b1402287db07720eec80e81cb281a2c741c9805f13b215dc684890280bf035c077829501ea014437586f120d2024c808801503a6085c0fc88f680bb010c4f8860700b6278c2d6861313da4f54403880b0f161b142628113163a503420a835b0d4e4e34903934f014a09c43518f1080b7010c26a89f080af0594885404393da010c4f0404b899e012a02ac16504de0ca402b404f898a044a025c4db13c90126339841105fe44b4447816b02fe267400781af0b021644106804e80870864340402d82ca00b201ec5b900b900d62df890b097220042e9867a806709fc5c8402987921b042eb4017946a0064533856514e1002e07d850d01a20f12000c05f00660cd41468269098a0c2c3378063000244dc884832705223ef400b84d909a6042c08781a9037e00a49bb8191005a0f2c024803506ce11d410683e503fa0f7c1fc829f0c921174790800b007a398472080f91da100f623a81910ba201843868043007a39ba01ac5d1006a31a45ba8e951ca625dc0504049892249841d48068802f0a3419a8001064e1604019806322123ef414891370d4209a4262866f002e016c135804b009204d40e8818900aa4c02024c33500020a4414683270b0219bc019801700b609ac025910924be16440318fbd226e09a426286491e42044c240804918d23c8c030c19100c23c7c1f2938a80c313847308e4107d603e2024c6a1051a19bc2058091229a133c024805588ea01cc038888d2232083a025c61300f9000603186a100660cd413484c50c5619bc02a806102b200040da828d04d2019c980914d242e04541d3819d06360f9c02540019f7a000497a406380661314031806502b206d413481110062019c8a6841514ce130c4fd406782de3c62032c335051a0192031c335051a09a40318065a2120c9c11c858109b6299c4f089fb142600c497383cf0c120d3c0fd8a6280c70cd4030c17d1e21016e32580e6806713542fb805f0caa17dc262805f0c9619bc14683df0ca600cc3508335239e18ac175925f060609a41618061226e0c9c14884030b02164417391830702016c446840500924c047578e0b1d2d0186146816102ba082c4e282e680bf0cd49db40258f7e1ca42bb856f07764c249cc86e123d90026617812500be30cc0128009105601b202fc4db1475016606683c480a3035c7ef93608067134400d4005800a00ca026c005289d01260028660808f001411e4041800a2aea01fc0050d6100ee0028a72807300145044037800a29fa018c00514d100be0028d0c805b001425b4027800a296a012c0051861008e00289ee803f00142d8401b803612ec089401b89be00141fe4019800a2a5a00bc465067900565658005153e2b340ab8015003e1ac200ac005002e2b0456686ad159e005456484cb158e18848a088130d8246441338aac802b0014566801500262ab200ac017158200544ed4017800a2b3443888750f0100560028015086a1ac200ac005159a1ab45678159035e2b147c18ac6802718243264011800a2a6a003c169000b0ef400a8005000e005c55a801115e2004c19680d915a9004e308808d000a10f400a800715fe2bf400890cf160a004c0814017811a001421e8015000e2bfc57e80112572040c582801315e1005626b800513c2001404689e50022001400a887f13bd005695c890d13b202ac4ee401383b63f1c4834011800a27c4002800709ae2c1a002c00500220ef400a8013065e4ae421e8111011a0d840928003199216a41d94015800e001400883bd002608fc335808d0cea32bc0798baf0c2e18bc0ab8cc90b3a005405690ce802b02341b0843d0222049406083b7018e331a009c08d015100460028011002600540468361110644145d64015811a00dc61e4013800a004495c8c770b5202341b083b7006e30f40a08b5c8023001400a85b7011a004495c8361024a0edc20b8079057d0046008801300ee2e1a009c01700fe004a00bc23f0b6e495c12287230a960092008c5b7002208fc92b824525d61c8c2a580250059004603b808d06c200440ed8125096a42940118162802319d40084015800a10f40884005800e00543088017003212d448690cf000a006c0238023831616dc33a823b0082066488e401b802a00640038017000a243400d8023004e317c0c592ef27524472013d105203e206c0139105203e206c04682650b7e1a6c6784027811a21f45b54023802a001c00b83cb09ae2ed200dc015257200640038017000a2434355808d0a3e008c00d8bbf0ff210a43d582cf092a1ca47df85670ade021c596402389ae312200dc48310e50016355800509ae339a002c611219e243495c86ab011a135c6688c4b177200140694019a132005200bc0152132005421e8113121a4ae425a86ab011a006400d8bc1002e022a00dc5af011a290415d8a7c80331844867890d257212d435580190036287c4568a48803710a42d78675057600c42ce8947148e187c7f9801b102e204c20a82110191006630890cf121a4ae404680051446292c0698a98802f017c00b4015802a001c0468019199e135c53e4019802a0064003808d0046310426b8a408047005400c8023000e009c1de8643011a334426b8a80804f)) (q (ReplayFast.packedGroup 6 0x16dc025800b1ad2285400980108017001400c4009801a062c0058113002200140068a0f232220243df87290b320f3c2dc854b27ce002400a92ff03de078c8c28a4480170044002800d141e182400583750916292c00b8a3e80170044002800d141e46444008f6d0016292c88e800d0315002e356800b00dd0016006800f0006007c5258005056a0bfc00d81130d5a0dd4957401b8022003c006801d0fc21b0400d401d801a003c00282ff003e292c33780110006166430a8021148a008c2dc931f27ce152c0048f7f230a0ce404a82250039008e006800f03150086006800f0316004400280030b324c7c436854b00463dfa002c00d001e007c525800300220084522906f10121efc0028009031616e49f3804e800b001400a402380060034007801f14964f7404a4005802200340078021148a000c00280250a96008a012d06f1012181404f857123f9008e0088003001a003c0108a4520de20243df801f149647cc52386151bc20ce2010c00d001e289400f8a4b0cde185400880210d5a008c2a58015004a0da49b19185147a0d9c0f18607069e08e42e28470804b044c006800f00060044004818b082e130a011c00d001e000c00280110cca008c5238559002a00940048d371c4e062c01e8808804b000c006800f0022461451e81e30c0e47f42b8834e804700340078003069a062a010c00d001e007c525833b05f9007e006800f0022007c0258a3e803f007c4008f6d001a1884051401f8022003400dd0e31479005e3109396801f0044194934f0006007c041801b0b32003c002867d0ce6005c01585b70022166426f880910021efc7b691f7200228ac0248eb313fa3b6c08480bd2631007e000803f09e9003e1378005800a003c26a800d0022012c525400f8a32003c14a800d0022044c0028a3f148200a43d9804517fe28f440388010c0e1e2c803914724461f6c1dd8050800b0ca49a780010009003e25384ab0226007c02a802d001e015a00fc01117fe202c362800d147e002451e8b1d082e000a00cc0110c0e11ba006c015001a004400f811300320084535874b13f50086008898f102608fc2d3830b21c620047c38d09008e00848ad8a0a8043004487188070f16181c2d3858d004229d4077914680330c2c00683410022007c11f85a7009629ac505860720363e1c01c936504e6288c0f182ed04ba00fc7a9400d801a210441f801113f61e04001400d8022181c8718809100e3efc3c5802526be00342818002801b0044303933f13ea0034012801f004608fc31a80110226438c403878b10121efc39486070cde169c00188691c7e4c240f188f705fe3dfc04d80ef031e06042a58461089223442e784e106b6105476983f307ea0062006c01121c620243948607267e008c11f800d015e000a006c00d0005009600885e52035008e0118a130006004487188091f7e20bc28189f2804700447c893a31001008611f803903c620343af88011a120c3c1a282731125007e00880031376020c0ab401b8022012c041401180b6001c25d801100b61304003401180b6001c008803100b6009a008c4df0046004401b803b0796000c9e38b43004a205a00cc3771a4e266c00f400184d2055c351800106523c42000c1570d46006426d815700021ab4089800309aa025400694051e42285423d8a1280331a4c26d80108017016400540178652014a001c00309ae005a001c00314ce136c00d80190042010c67340218036006401080031991006e00d800306c1006e00d80031992136c00b401b8d26001c25f801794ce000e01784d50032017401a8bff10023424403878b10121ca4001860714e2005c8a380ef0032281c3f68a1f11ee078c71789ec800700bc267802f0006136c5244003805e136c017801b028e00643038a7d17fe10a440388010f1600cc0008041000646e402f8a1f0d4643ca02fca350032199489e91fb152242b45384041803200041949343146900ce00c80350852401c42c885d028e181c332912909aa28d453891470fb618a406b83b90065006e02084d1003500be01780348037010400c8a49140e2ffc400880d1eda1d7c88e8a990c56006c21882e5143e4dcc0008a34803700645ff88010c0e199453884270002059402a8a35143e47ec00d8d7e8083010400c805d17fe2004803910e80bb00d426f84db000d010601a84df14fa314c0ac826902ae00fc19b8ebe806b00d426384c500322a6402590e314e220043108f6d00d500d601a84db022500d60208c5b0032340c01a8b6e808300640208c9900ba044c26990d919d9017600c804119323fbc4008f6d1a0644745b740418032181c02e8ced0082340c7c1825f19a9010602f82fd0082044a02fc3370225017600c819b23962f1c66a90ef10023db44018d030002304c00c819b178e4dec589402f89be001a00cc01900ba136c017405d8d26001c26380188023016c0084015802a008a01cc5a706d64bfc2ec88af0e45009e0088027007600e4164803680b7013c00c805b09aa00ec04a82691e4211ec018405b8d46055a025c4cb17fe20047b68043223a27fa021c0290b4500564f0805b13c6010c4f8804b002a01742d289de802b016c4f1804313e2012c30391110cf22004803880b0d8a201c3c589070a1e10ac41388230cca131408987db203a2c748a3940d244601141dc83bb0396) (ReplayFast.packedGroup 1 0x10006131c003400389b60006001800500120004535804d02ad00160088599000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25609 : (runProg 6 (evenMask 217) (s25609,get4 s25609 0) p25609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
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
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h31 h32 h46 h64 h78 h86 h87 h96 h103 h106 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4930 u15 15) u87 87),Z917,Z917⟩,⟨Z1976,Z5479,Z1976,Z1976⟩,⟨(R u121 Z2945 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4152 u86 86) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1253 57),(R Z5035 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2253,Z5674,Z2253,Z2253⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7071,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4352,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1429 124),(R Z5159 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2495,Z5846,Z2495,Z2495⟩,⟨Z3441,(R (R Z7577 u24 24) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z690 78),Z4604,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u103 Z1797 103),Z5321,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2741 117),(R Z6290 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z4950 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2053 u39 39),Z5502,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z3011 57),(R Z6674 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4190 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1310 u30 30),(R (R Z5059 u86 86) u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2328,(R Z5698 u120 120),Z2328,Z2328⟩,⟨(R u111 Z3245 111),Z7191,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u4 Z551 4),Z4399,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R (R Z5189 u86 86) u120 120),Z1496,Z1496⟩,⟨Z2576,(R Z5994 u31 31),Z2576,Z2576⟩,⟨Z3506,(R (R Z7655 u24 24) u31 31),Z3506,Z3506⟩⟩,⟨⟨Z733,Z4651,Z733,Z733⟩,⟨(R u68 Z1851 68),Z5358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R Z6354 u24 24),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4083 u15 15) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4971 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2152,Z5551,Z2152,Z2152⟩,⟨(R u124 Z3085 124),(R Z6781 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4254,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1340,(R Z5088 u86 86),Z1340,Z1340⟩,⟨(R u111 (R u103 Z2432 103) 111),(R Z5773 u106 106),(R u111 (R u103 Z2432 103) 111),(R u111 (R u103 Z2432 103) 111)⟩,⟨Z3331,(R Z7335 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z4487,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5227 u87 87),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2635,Z6078,Z2635,Z2635⟩,⟨Z3572,(R (R Z7687 u24 24) u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u111 Z750 111),Z4703,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u117 Z1907 117),Z5396,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z6450 u24 24),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4114 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1152 u24 24),(R (R Z5014 u15 15) u106 106),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨(R u111 Z2220 111),Z5575,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3103 124),(R Z6934 u24 24),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4297 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R (R Z5128 u86 86) u106 106),Z1386,Z1386⟩,⟨Z2472,(R Z5807 u120 120),Z2472,Z2472⟩,⟨Z3380,(R Z7501 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z633 78),(R Z4565 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,(R Z5277 u87 87),Z1734,Z1734⟩,⟨(R Z2715 u120 120),(R Z6193 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3620,(R Z7842 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z5444 u106 106),Z1954,Z1954⟩,⟨(R u57 Z2926 57),Z6510,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z4935 u15 15) u87 87),Z941,Z941⟩,⟨(R u111 (R u103 Z2011 103) 111),Z5483,(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R u57 Z2953 57),(R (R Z6586 u31 31) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4160 u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1270 121),(R Z5041 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u60 60),Z5679,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3204,Z7087,Z3204,Z3204⟩⟩,⟨⟨(R Z518 u15 15),Z4366,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1441 u96 96),(R Z5165 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2499,(R Z5864 u120 120),Z2499,Z2499⟩,⟨Z3470,(R Z7637 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z694 78),Z4619,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1818,Z5331,Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6306,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4052 u15 15) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z4956 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2089 57),Z5524,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3015 57),(R Z6694 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z281,(R (R Z4214 u87 87) u106 106),Z281,Z281⟩,⟨Z1317,(R (R Z5067 u86 86) u87 87),Z1317,Z1317⟩,⟨Z2382,(R Z5753 u106 106),Z2382,Z2382⟩,⟨Z3259,(R (R Z7228 u24 24) u30 30),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1532 78),(R Z5201 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2585,Z6010,Z2585,Z2585⟩,⟨Z3531,(R Z7662 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u111 Z738 111),Z4672,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u68 Z1859 68),(R Z5375 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6378,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4091 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4975 u15 15) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2161 u46 46),(R Z5555 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3090 124),(R Z6818 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1366 u31 31),(R Z5094 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u111 Z2437 111),(R (R Z5785 u106 106) u120 120),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3341,(R Z7384 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z618,Z4491,Z618,Z618⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R Z5234 u87 87),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,Z6118,Z2665,Z2665⟩,⟨Z3587,(R Z7728 u46 46),Z3587,Z3587⟩⟩,⟨⟨(R u32 Z777 32),(R Z4714 u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1917 117),Z5402,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),(R Z6466 u24 24),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4122 u86 86) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z5019 u15 15) u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2225,Z5580,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6971 u24 24),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4309,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z5132 u86 86),Z1391,Z1391⟩,⟨(R u111 Z2481 111),Z5817,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3390,(R Z7506 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R Z4573 u106 106) u120 120),Z651,Z651⟩,⟨Z1750,(R Z5285 u87 87),Z1750,Z1750⟩,⟨(R u53 Z2725 53),Z6210,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩,⟨⟨Z875,(R (R Z4915 u15 15) u86 86),Z875,Z875⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R (R Z6533 u30 30) u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z4940 u15 15),Z967,Z967⟩,⟨(R u111 (R u103 Z2023 103) 111),Z5489,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6630,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4169 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z5047 u15 15) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),(R Z5683 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3209,(R Z7110 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z538,Z4386,Z538,Z538⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5172 u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5958,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R (R (R Z7643 u24 24) u30 30) u31 31),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z698 78),Z4626,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1828 4),Z5335,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6318,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4058 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4960 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),Z5530,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6725,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z334,(R Z4233 u87 87),Z334,Z334⟩,⟨Z1328,(R Z5076 u86 86),Z1328,Z1328⟩,⟨(R u78 Z2389 78),(R Z5761 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7237 u24 24) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4419,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5210 u87 87),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2602,Z6034,Z2602,Z2602⟩,⟨Z3539,(R (R Z7672 u24 24) u64 64),Z3539,Z3539⟩⟩,⟨⟨Z742,Z4686,Z742,Z742⟩,⟨(R u68 Z1864 68),Z5383,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6402 u24 24),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4096 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4994 u15 15),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2198,Z5561,Z2198,Z2198⟩,⟨(R u124 Z3095 124),(R Z6823 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4277,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1372,(R Z5103 u86 86),Z1372,Z1372⟩,⟨(R u111 (R u103 Z2442 103) 111),Z5795,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨Z3355,(R Z7428 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4500 u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5251 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R Z6134 u31 31),Z2673,Z2673⟩,⟨Z3594,(R (R Z7790 u31 31) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z809 u96 96),Z4729,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1931,(R Z5408 u120 120),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z6486 u24 24),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4129 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5025 u15 15) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2232 111),(R Z5665 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6976 u24 24),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z450,Z4316,Z450,Z450⟩,⟨Z1396,(R (R Z5148 u86 86) u106 106),Z1396,Z1396⟩,⟨(R u111 Z2485 111),(R Z5824 u120 120),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3417,(R Z7518 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z682 78),(R Z4585 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1763 u106 106),(R Z5297 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6246 u24 24),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3644⟩,⟨⟨Z885,(R (R Z4920 u15 15) u86 86),Z885,Z885⟩,⟨Z1967,(R Z5466 u106 106),Z1967,Z1967⟩,⟨(R u121 Z2934 121),(R Z6545 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z4945 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,(R Z5495 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2979 121),Z6654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z225,(R Z4182 u86 86),Z225,Z225⟩,⟨Z1296,(R (R Z5053 u15 15) u120 120),Z1296,Z1296⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5689 u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7117 u24 24) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z544,Z4395,Z544,Z544⟩,⟨Z1476,(R Z5181 u86 86),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5982 u24 24),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R (R Z7648 u24 24) u30 30) u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z702 78),Z4644,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1836 4),Z5354,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z6334 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4965 u15 15),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z5545 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3040 121),(R Z6736 u24 24),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4246 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R Z5081 u86 86),Z1336,Z1336⟩,⟨(R u111 Z2428 111),(R Z5767 u106 106),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3321,(R Z7295 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z581 68),Z4477,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1598,(R Z5221 u87 87),Z1598,Z1598⟩,⟨Z2610,(R Z6054 u24 24),Z2610,Z2610⟩,⟨Z3566,(R (R Z7678 u24 24) u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u111 Z746 111),(R Z4693 u120 120),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u53 Z1888 53),Z5389,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),Z6426,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4105 u15 15) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1101 u30 30),(R (R Z4998 u15 15) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2214 u47 47),Z5567,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3099 124),(R (R Z6839 u30 30) u31 31),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4288,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R Z5108 u86 86),Z1377,Z1377⟩,⟨(R u111 Z2446 111),Z5802,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3373,Z7439,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z628 78),(R Z4556 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1703 65),(R (R Z5270 u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2694 124),(R Z6166 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3614,(R Z7822 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4905 u15 15) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1946 u46 46),Z5417,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z6492 u24 24) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4133 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1244 57),(R Z5030 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z5670 u106 106),Z2242,Z2242⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7023 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z464,Z4343,Z464,Z464⟩,⟨(R u32 Z1406 32),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2490 111),(R Z5834 u120 120),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3424,(R Z7567 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z686 78),Z4596,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1788 u39 39),(R (R Z5309 u87 87) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2736 53),Z6270,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3671⟩,⟨⟨(R Z913 u86 86),(R (R Z4925 u15 15) u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1972,Z5473,Z1972,Z1972⟩,⟨(R u121 Z2939 121),(R (R Z6553 u30 30) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z928,(R (R Z4931 u15 15) u87 87),Z928,Z928⟩,⟨(R u111 (R u103 Z2005 103) 111),Z5480,(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2946,(R (R Z6566 u30 30) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z181 1),(R Z4154 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1254 57),(R Z5036 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z5675,Z2264,Z2264⟩,⟨Z3197,Z7076,Z3197,Z3197⟩⟩,⟨⟨Z493,(R Z4354 u120 120),Z493,Z493⟩,⟨(R u124 Z1430 124),(R Z5160 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2496,(R Z5849 u120 120),Z2496,Z2496⟩,⟨Z3443,(R Z7595 u30 30),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z691 78),(R Z4606 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1803 103),Z5326,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4049 u15 15) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4951 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2082 u120 120),(R Z5505 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3012 57),Z6682,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4194 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1311 u30 30),(R (R Z5061 u86 86) u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 Z2334 111),Z5701,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3247 111),Z7195,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u4 Z554 4),Z4402,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z5192 u86 86),Z1497,Z1497⟩,⟨Z2581,Z5998,Z2581,Z2581⟩,⟨Z3527,(R (R (R Z7656 u24 24) u31 31) u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u111 Z735 111),Z4652,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u68 Z1853 68),(R Z5359 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6358,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4084 u15 15) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4972 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2157 u46 46),Z5552,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3086 124),Z6787,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4258,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1341,(R Z5090 u86 86),Z1341,Z1341⟩,⟨(R u111 Z2434 111),(R Z5778 u106 106),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3335,(R Z7337 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z590 68),Z4488,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5230 u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2660,(R Z6086 u46 46),Z2660,Z2660⟩,⟨Z3575,(R (R Z7701 u31 31) u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u111 Z751 111),Z4704,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5397,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6453 u24 24) u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4116 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5015 u15 15) u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u111 Z2221 111),Z5576,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3104 124),Z6940,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4298 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R Z5129 u86 86),Z1387,Z1387⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5809,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7502 u24 24) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z634 78),(R Z4566 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,(R Z5280 u87 87),Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z6194 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3632,(R (R Z7845 u46 46) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z864,(R (R Z4912 u15 15) u86 86),Z864,Z864⟩,⟨Z1959,Z5445,Z1959,Z1959⟩,⟨(R u57 Z2927 57),Z6514,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4936 u15 15) u87 87),Z958,Z958⟩,⟨(R u111 (R u103 Z2012 103) 111),(R Z5484 u120 120),(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z2954 57),Z6606,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4164 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z5042 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2274 124),Z5680,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3205,(R Z7091 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨Z1447,(R Z5166 u86 86),Z1447,Z1447⟩,⟨Z2500,(R Z5865 u120 120),Z2500,Z2500⟩,⟨Z3471,(R (R Z7639 u24 24) u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z695 78),Z4620,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1822 4),Z5332,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z6309 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z4054 u15 15) u87 87),Z35,Z35⟩,⟨(R u68 Z1006 68),(R Z4957 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2095 57),Z5526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6698 u46 46) u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4216 u87 87) u106 106),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1322,(R (R Z5072 u86 86) u87 87),Z1322,Z1322⟩,⟨(R u78 Z2383 78),(R Z5754 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3291 124),(R (R Z7229 u24 24) u31 31),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,(R Z5202 u87 87),Z1533,Z1533⟩,⟨Z2598,(R Z6014 u46 46),Z2598,Z2598⟩,⟨Z3534,(R (R Z7663 u24 24) u46 46),Z3534,Z3534⟩⟩,⟨⟨Z739,Z4673,Z739,Z739⟩,⟨(R u68 Z1860 68),(R Z5376 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6386 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4092 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4978 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2162 u46 46),Z5558,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3091 124),(R (R Z6819 u24 24) u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4267,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1367 u31 31),(R (R Z5098 u86 86) u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u111 (R u103 Z2438 103) 111),(R Z5788 u106 106),(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨Z3351,(R Z7399 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z619,Z4493,Z619,Z619⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z5248 u87 87) u106 106),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨Z2666,(R Z6122 u24 24),Z2666,Z2666⟩,⟨Z3589,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z778 32),(R Z4716 u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1924,(R Z5404 u120 120),Z1924,Z1924⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z6470 u24 24),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4125 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5020 u15 15) u106 106),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R u111 Z2226 111),(R Z5583 u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6972 u24 24) u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5133 u86 86),Z1393,Z1393⟩,⟨(R u111 Z2482 111),Z5818,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3412,(R (R Z7508 u24 24) u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4574 u106 106) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),(R (R Z5288 u87 87) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),Z6214,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3639⟩,⟨⟨Z877,(R (R Z4916 u15 15) u86 86),Z877,Z877⟩,⟨Z1964,(R Z5450 u120 120),Z1964,Z1964⟩,⟨(R u121 Z2931 121),(R Z6537 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u87 87),(R (R Z4942 u15 15) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u103 Z2026 103),(R Z5490 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6634,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4173 u86 86) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R Z5049 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨Z3211,(R Z7112 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z540,Z4389,Z540,Z540⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5174 u86 86) u120 120),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5970,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,(R (R Z7644 u24 24) u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z699 78),Z4629,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1831 4),(R Z5336 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6322,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4060 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4961 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),Z5531,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),Z6726,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4234 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R (R Z5078 u86 86) u106 106),Z1330,Z1330⟩,⟨(R u78 Z2390 78),(R Z5762 u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3317,(R (R Z7253 u30 30) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4473 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1591,(R Z5214 u87 87),Z1591,Z1591⟩,⟨Z2607,Z6042,Z2607,Z2607⟩,⟨Z3540,(R Z7673 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z743,Z4687,Z743,Z743⟩,⟨Z1871,Z5385,Z1871,Z1871⟩,⟨Z2806,(R Z6409 u30 30),Z2806,Z2806⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4098 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4995 u15 15),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2210 u47 47),(R Z5562 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3096 124),(R Z6824 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z387,Z4278,Z387,Z387⟩,⟨Z1373,(R (R Z5105 u86 86) u106 106),Z1373,Z1373⟩,⟨(R u111 Z2443 111),Z5796,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3357,(R (R Z7430 u24 24) u46 46),Z3357,Z3357⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4506,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5254 u87 87) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z6146,Z2678,Z2678⟩,⟨Z3595,(R (R (R Z7793 u31 31) u46 46) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨Z1936,Z5410,Z1936,Z1936⟩,⟨(R u57 Z2914 57),(R (R Z6489 u24 24) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4130 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R Z5027 u15 15),Z1235,Z1235⟩,⟨(R u111 Z2233 111),(R Z5666 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6980 u24 24),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z456,Z4322,Z456,Z456⟩,⟨(R u32 Z1399 32),(R (R Z5149 u86 86) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2486 111),Z5827,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3418,(R Z7557 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1764 u106 106),(R Z5302 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6253 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3645⟩,⟨⟨Z888,(R (R Z4921 u15 15) u87 87),Z888,Z888⟩,⟨Z1968,(R Z5467 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2936 121),(R Z6546 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4946 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2047,Z5497,Z2047,Z2047⟩,⟨(R u121 Z2981 121),(R Z6658 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z228,(R Z4185 u86 86),Z228,Z228⟩,⟨Z1302,(R Z5056 u15 15),Z1302,Z1302⟩,⟨(R Z2320 u46 46),Z5692,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7123,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z545,Z4396,Z545,Z545⟩,⟨Z1481,(R Z5182 u86 86),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R (R (R Z7651 u24 24) u30 30) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z703 78),Z4645,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1837 4),Z5355,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6342,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4074 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4967 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2131 u106 106),(R Z5546 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3041 121),Z6742,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4250 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,(R Z5082 u86 86),Z1337,Z1337⟩,⟨(R u111 (R u103 Z2429 103) 111),(R Z5769 u106 106),(R u111 (R u103 Z2429 103) 111),(R u111 (R u103 Z2429 103) 111)⟩,⟨Z3323,(R Z7332 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z583 68),Z4478,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5223 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2611,Z6058,Z2611,Z2611⟩,⟨Z3568,(R (R Z7681 u24 24) u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u111 Z747 111),(R Z4694 u120 120),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u53 Z1891 53),Z5390,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4106 u15 15) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5000 u15 15),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2215 u47 47),(R Z5568 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3100 124),(R (R Z6880 u46 46) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5109 u86 86),Z1379,Z1379⟩,⟨(R u111 (R u103 Z2447 103) 111),(R Z5803 u120 120),(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨Z3375,(R (R Z7449 u30 30) u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z629 78),(R Z4557 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1712,(R (R Z5271 u87 87) u106 106),Z1712,Z1712⟩,⟨(R u124 Z2700 124),Z6174,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3615,(R (R Z7829 u46 46) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4906 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),(R Z5421 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6493 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4134 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1245 57),(R Z5031 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,(R Z5671 u106 106),Z2243,Z2243⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7038,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4346,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1418 u60 60),(R (R Z5156 u86 86) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2491,(R Z5839 u120 120),Z2491,Z2491⟩,⟨Z3425,(R Z7572 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z687 78),Z4598,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1789,Z5315,Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6274,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3674⟩,⟨⟨Z914,(R (R (R Z4927 u15 15) u87 87) u106 106),Z914,Z914⟩,⟨Z1973,Z5474,Z1973,Z1973⟩,⟨(R u121 Z2942 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R (R Z4932 u15 15) u87 87),Z935,Z935⟩,⟨(R u111 (R u103 Z2008 103) 111),Z5481,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R u57 Z2951 57),(R Z6578 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4156 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1265 121),(R (R Z5038 u15 15) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2266 u60 60),(R Z5676 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3199,Z7077,Z3199,Z3199⟩⟩,⟨⟨(R Z514 u15 15),(R Z4356 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u124 Z1435 124),(R (R Z5161 u86 86) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2497,Z5856,Z2497,Z2497⟩,⟨Z3446,(R (R Z7633 u24 24) u30 30),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z692 78),Z4616,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u103 Z1808 103),Z5328,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2744 117),Z6298,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4050 u15 15) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4952 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R Z5522 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z6686 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4198 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1313 u30 30),(R (R (R Z5063 u86 86) u87 87) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2346,(R Z5704 u120 120),Z2346,Z2346⟩,⟨(R u111 Z3256 111),Z7220,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4406 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5194 u87 87),Z1498,Z1498⟩,⟨Z2582,Z6002,Z2582,Z2582⟩,⟨Z3528,(R (R Z7658 u24 24) u31 31),Z3528,Z3528⟩⟩,⟨⟨Z736,Z4653,Z736,Z736⟩,⟨(R u68 Z1854 68),Z5362,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6361 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4973 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2158 u46 46),Z5553,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3088 124),(R Z6789 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4260,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R (R Z5092 u86 86) u106 106),Z1349,Z1349⟩,⟨(R u111 (R u103 Z2435 103) 111),(R (R Z5779 u106 106) u120 120),(R u111 (R u103 Z2435 103) 111),(R u111 (R u103 Z2435 103) 111)⟩,⟨Z3337,(R Z7338 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),Z4489,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R Z5231 u87 87) u120 120),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,Z6094,Z2661,Z2661⟩,⟨Z3585,(R Z7708 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z752,Z4705,Z752,Z752⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5398,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6454 u24 24) u30 30),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4118 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5016 u15 15) u106 106),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u111 Z2222 111),(R Z5577 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4300 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5130 u86 86),Z1389,Z1389⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5810,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3384,(R (R Z7503 u24 24) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z635 78),(R Z4569 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1736,(R (R Z5281 u87 87) u120 120),Z1736,Z1736⟩,⟨(R u53 Z2722 53),(R Z6198 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩,⟨⟨Z869,(R (R Z4913 u15 15) u86 86),Z869,Z869⟩,⟨Z1961,Z5446,Z1961,Z1961⟩,⟨(R u57 Z2928 57),(R Z6518 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u87 87),(R Z4937 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u111 (R u103 Z2020 103) 111),Z5487,(R u111 (R u103 Z2020 103) 111),(R u111 (R u103 Z2020 103) 111)⟩,⟨(R u57 Z2955 57),(R Z6614 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4165 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),(R Z5045 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2276 124),Z5681,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3206,(R (R Z7108 u24 24) u30 30),Z3206,Z3206⟩⟩,⟨⟨Z526,(R Z4382 u106 106),Z526,Z526⟩,⟨Z1464,(R (R Z5168 u86 86) u120 120),Z1464,Z1464⟩,⟨Z2506,(R Z5871 u120 120),Z2506,Z2506⟩,⟨Z3472,(R Z7641 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z696 78),Z4624,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1825 4),Z5333,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6310 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4056 u15 15) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4958 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),Z5527,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6716,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4221 u87 87),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1325,(R Z5073 u86 86),Z1325,Z1325⟩,⟨(R u78 Z2384 78),(R Z5755 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3296 124),(R Z7232 u24 24),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4417,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1536 78),(R (R Z5204 u87 87) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2599,Z6022,Z2599,Z2599⟩,⟨Z3536,(R (R Z7666 u24 24) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u111 Z740 111),(R Z4678 u120 120),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u68 Z1862 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z6394,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4093 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4992 u15 15) u106 106),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2189,Z5559,Z2189,Z2189⟩,⟨(R u124 Z3092 124),(R (R Z6820 u24 24) u31 31),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4274 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1368,(R Z5100 u86 86),Z1368,Z1368⟩,⟨(R u111 Z2440 111),Z5789,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3352,(R Z7423 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4497 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1659,(R Z5249 u87 87),Z1659,Z1659⟩,⟨Z2667,(R Z6129 u30 30),Z2667,Z2667⟩,⟨Z3591,(R (R Z7744 u30 30) u46 46),Z3591,Z3591⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4718 u120 120),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1925,Z5406,Z1925,Z1925⟩,⟨(R (R Z2883 u24 24) u64 64),(R Z6474 u24 24),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4126 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5022 u15 15),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u111 Z2228 111),(R Z5663 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6974 u24 24),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z436,Z4311,Z436,Z436⟩,⟨Z1394,(R (R Z5134 u86 86) u120 120),Z1394,Z1394⟩,⟨(R u111 Z2483 111),(R Z5819 u120 120),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3413,(R Z7510 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4576 u106 106) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,(R Z5291 u87 87),Z1761,Z1761⟩,⟨(R u53 Z2727 53),(R Z6218 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3641⟩,⟨⟨Z879,(R (R (R Z4917 u15 15) u86 86) u120 120),Z879,Z879⟩,⟨Z1965,Z5453,Z1965,Z1965⟩,⟨(R u121 Z2932 121),(R Z6538 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R Z4943 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2030,Z5493,Z2030,Z2030⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6638 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4174 u86 86) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R Z5050 u15 15),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u47 47),Z5687,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7113 u24 24),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z541,Z4392,Z541,Z541⟩,⟨Z1474,(R Z5177 u86 86),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5974,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,(R (R Z7646 u24 24) u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z700 78),Z4632,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1833 4),Z5339,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6326,Z2753,Z2753⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4062 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4962 u15 15) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z5543 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3038 121),Z6733,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4238 u87 87) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z5079 u86 86),Z1331,Z1331⟩,⟨(R u78 Z2394 78),(R (R Z5764 u106 106) u120 120),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3318,(R Z7279 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z577 68),(R Z4474 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1592,(R Z5215 u87 87),Z1592,Z1592⟩,⟨Z2608,Z6046,Z2608,Z2608⟩,⟨Z3543,(R (R Z7674 u24 24) u46 46),Z3543,Z3543⟩⟩,⟨⟨(R u111 Z744 111),Z4690,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u53 Z1877 53),(R Z5386 u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2807 53),(R Z6414 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4101 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1099 u24 24),(R Z4996 u15 15),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2212 u47 47),Z5565,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3097 124),(R (R Z6825 u24 24) u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4281,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R Z5106 u86 86),Z1374,Z1374⟩,⟨(R u111 (R u103 Z2444 103) 111),(R Z5798 u120 120),(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨Z3359,(R Z7432 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z626 78),Z4510,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1694 65),(R Z5257 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,Z6150,Z2679,Z2679⟩,⟨Z3596,(R (R Z7814 u46 46) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5411,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R (R Z6490 u24 24) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4131 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z5028 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z5667 u106 106),Z2235,Z2235⟩,⟨Z3158,(R (R Z6981 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z461 u14 14),(R Z4330 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1400 32),(R (R Z5150 u86 86) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2487 111),(R Z5828 u120 120),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3420,(R Z7562 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z684 78),(R Z4588 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1765,(R (R Z5303 u87 87) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6254 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3649⟩,⟨⟨Z899,(R (R Z4922 u15 15) u87 87),Z899,Z899⟩,⟨Z1970,(R (R Z5469 u106 106) u120 120),Z1970,Z1970⟩,⟨(R u121 Z2937 121),(R Z6549 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3907 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R Z4947 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2050,Z5498,Z2050,Z2050⟩,⟨Z2999,Z6666,Z2999,Z2999⟩⟩,⟨⟨Z244,(R Z4186 u86 86),Z244,Z244⟩,⟨Z1308,(R (R Z5057 u86 86) u87 87),Z1308,Z1308⟩,⟨(R u111 Z2322 111),(R Z5694 u120 120),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7124 u46 46),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z546,Z4397,Z546,Z546⟩,⟨Z1487,(R (R Z5183 u86 86) u120 120),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5989 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R (R Z7652 u24 24) u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z704 78),Z4647,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1838 4),Z5356,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6346 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4076 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4969 u15 15) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2140,(R (R Z5547 u106 106) u120 120),Z2140,Z2140⟩,⟨(R u124 Z3083 124),(R Z6752 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4251 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1338,(R (R Z5084 u86 86) u120 120),Z1338,Z1338⟩,⟨(R u111 Z2430 111),(R (R Z5770 u106 106) u120 120),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3325,(R (R Z7333 u24 24) u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),Z4479,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5225 u87 87) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2622,(R Z6061 u30 30),Z2622,Z2622⟩,⟨Z3569,(R (R Z7683 u24 24) u46 46),Z3569,Z3569⟩⟩,⟨⟨Z748,(R Z4695 u120 120),Z748,Z748⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5392,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2819 53),Z6442,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4107 u15 15) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5001 u15 15),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u111 Z2216 111),Z5571,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 Z3101 124),(R Z6905 u24 24),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4292,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z5110 u86 86),Z1381,Z1381⟩,⟨(R u111 Z2450 111),Z5805,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3376,(R Z7475 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z631 78),(R Z4559 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1720,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1720,Z1720⟩,⟨(R u124 Z2706 124),Z6182,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3617,(R Z7832 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4907 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1950 u46 46),Z5424,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6494 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3823⟩⟩,⟨⟨⟨Z175,(R Z4141 u86 86),Z175,Z175⟩,⟨(R u57 Z1248 57),(R (R Z5032 u15 15) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z5672,Z2247,Z2247⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7042,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4349,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,(R Z5157 u86 86),Z1423,Z1423⟩,⟨Z2492,Z5842,Z2492,Z2492⟩,⟨Z3427,(R (R Z7574 u24 24) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z688 78),Z4600,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1790 u39 39),(R Z5317 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2738 117),(R Z6278 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3675⟩,⟨⟨(R Z915 u86 86),(R (R Z4928 u15 15) u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1974,Z5475,Z1974,Z1974⟩,⟨(R u121 Z2943 121),(R Z6561 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z4933 u15 15) u87 87) u120 120),Z940,Z940⟩,⟨(R u103 Z2009 103),Z5482,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2952 57),(R Z6582 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4157 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R Z5040 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u60 60),Z5678,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3200,(R Z7083 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R Z515 u15 15),Z4362,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u124 Z1436 124),(R Z5164 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2498,(R Z5859 u120 120),Z2498,Z2498⟩,⟨Z3469,(R (R Z7634 u24 24) u31 31),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z693 78),Z4617,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,(R Z5330 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z6302 u24 24),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4051 u15 15) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4954 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2086 57),Z5523,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3014 57),(R Z6693 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4206 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1315,(R (R Z5064 u86 86) u87 87),Z1315,Z1315⟩,⟨(R u78 Z2378 78),Z5707,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u111 Z3257 111),(R Z7227 u24 24),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4408 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5196 u87 87),Z1499,Z1499⟩,⟨Z2583,Z6006,Z2583,Z2583⟩,⟨Z3530,(R (R (R Z7659 u24 24) u31 31) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z737,Z4670,Z737,Z737⟩,⟨(R u68 Z1857 68),(R Z5374 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z6362 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4089 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4974 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2159 u46 46),Z5554,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3089 124),(R Z6794 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4265,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1363 u31 31),(R Z5093 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u111 (R u103 Z2436 103) 111),(R Z5782 u106 106),(R u111 (R u103 Z2436 103) 111),(R u111 (R u103 Z2436 103) 111)⟩,⟨Z3339,(R (R Z7342 u24 24) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5233 u87 87),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2663,Z6110,Z2663,Z2663⟩,⟨Z3586,(R Z7723 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u117 Z1914 117),(R Z5399 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2865,(R Z6462 u24 24),Z2865,Z2865⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4120 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z5017 u15 15) u106 106) u120 120),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2224,Z5579,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6947 u24 24),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5131 u86 86),Z1390,Z1390⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5813 u120 120),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3385,(R Z7504 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z641,(R Z4572 u106 106),Z641,Z641⟩,⟨Z1744,(R Z5284 u87 87),Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z6206,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩,⟨⟨Z871,(R (R Z4914 u15 15) u86 86),Z871,Z871⟩,⟨Z1962,Z5447,Z1962,Z1962⟩,⟨(R u57 Z2929 57),(R Z6530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),(R Z4938 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u111 (R u103 Z2021 103) 111),Z5488,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u57 Z2956 57),Z6622,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4166 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1276 121),(R Z5046 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2285 124),Z5682,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3207,(R (R Z7109 u24 24) u31 31),Z3207,Z3207⟩⟩,⟨⟨Z531,Z4385,Z531,Z531⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5171 u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5914 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,(R (R Z7642 u24 24) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z697 78),Z4625,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1827 4),Z5334,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z6314 u31 31),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4057 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4959 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2102 57),(R Z5528 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6719 u24 24),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4230 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1326,(R Z5074 u86 86),Z1326,Z1326⟩,⟨Z2388,(R Z5760 u106 106),Z2388,Z2388⟩,⟨(R u124 Z3302 124),(R (R Z7234 u24 24) u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1545 78),(R Z5207 u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2601,(R Z6026 u64 64),Z2601,Z2601⟩,⟨Z3538,(R (R Z7669 u24 24) u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u111 Z741 111),Z4685,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u68 Z1863 68),(R Z5381 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z6398 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4095 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,(R Z4993 u15 15),Z1082,Z1082⟩,⟨Z2197,Z5560,Z2197,Z2197⟩,⟨(R u124 Z3094 124),(R Z6821 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4276 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1370,(R Z5101 u86 86),Z1370,Z1370⟩,⟨(R u111 (R u103 Z2441 103) 111),(R Z5792 u120 120),(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨Z3353,(R (R Z7424 u24 24) u30 30),Z3353,Z3353⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4498 u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5250 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R Z6130 u30 30),Z2672,Z2672⟩,⟨Z3593,(R (R Z7759 u30 30) u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z788 78),(R Z4720 u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1928,Z5407,Z1928,Z1928⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R Z6478 u24 24) u46 46),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4128 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5024 u15 15),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2230,(R Z5664 u106 106),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6975 u24 24),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z440,Z4314,Z440,Z440⟩,⟨(R u32 Z1395 32),(R Z5137 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2484 111),Z5822,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3415,(R (R Z7511 u24 24) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z681 78),(R Z4582 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1762 u106 106),(R (R Z5294 u87 87) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2728 53),Z6234,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3642⟩,⟨⟨Z882,(R (R Z4919 u15 15) u86 86),Z882,Z882⟩,⟨Z1966,(R Z5465 u106 106),Z1966,Z1966⟩,⟨(R u121 Z2933 121),(R Z6541 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z4944 u15 15),Z970,Z970⟩,⟨Z2044,Z5494,Z2044,Z2044⟩,⟨(R u121 Z2977 121),Z6646,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4181 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1291,(R (R Z5052 u15 15) u120 120),Z1291,Z1291⟩,⟨(R (R Z2318 u46 46) u47 47),Z5688,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7114 u24 24) u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z543,Z4393,Z543,Z543⟩,⟨Z1475,(R (R Z5179 u86 86) u120 120),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5978,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R (R Z7647 u24 24) u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z701 78),(R Z4636 u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1834 4),(R Z5353 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6330,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4066 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4964 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2126 121),(R Z5544 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),Z6734,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4240 u87 87) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R Z5080 u86 86),Z1335,Z1335⟩,⟨(R Z2395 u106 106),(R Z5766 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3319,(R (R Z7289 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),(R Z4475 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1595,(R Z5220 u87 87),Z1595,Z1595⟩,⟨Z2609,Z6050,Z2609,Z2609⟩,⟨Z3563,(R (R Z7677 u24 24) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z745,Z4692,Z745,Z745⟩,⟨(R u53 Z1879 53),Z5388,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),Z6422,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4104 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4997 u15 15),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2213,Z5566,Z2213,Z2213⟩,⟨(R u124 Z3098 124),(R (R Z6828 u24 24) u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4282,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5107 u86 86),Z1375,Z1375⟩,⟨(R u111 (R u103 Z2445 103) 111),Z5801,(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨Z3372,(R (R Z7433 u24 24) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z627 78),Z4512,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1700 65),(R (R Z5269 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u60 60),(R Z6154 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3613,Z7821,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R Z5414 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),(R (R Z6491 u24 24) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4132 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z5029 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R (R Z5668 u106 106) u120 120),Z2239,Z2239⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6997 u30 30) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4337,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1405 32),(R (R Z5151 u86 86) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2488 111),Z5831,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3422,(R (R Z7563 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z685 78),Z4589,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1787 u39 39),(R Z5306 u87 87),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2735 53),(R Z6258 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩,⟨⟨(R Z911 u86 86),(R (R Z4923 u15 15) u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1971,(R Z5472 u106 106),Z1971,Z1971⟩,⟨(R u121 Z2938 121),(R Z6550 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4948 u15 15) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2052 u39 39),Z5501,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z3010 57),(R Z6670 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4187 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1309 u30 30),(R (R Z5058 u86 86) u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u111 Z2325 111),Z5697,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u111 Z3243 111),(R (R Z7133 u30 30) u46 46),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u4 Z548 4),Z4398,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z5186 u86 86),Z1495,Z1495⟩,⟨Z2560,(R Z5990 u30 30),Z2560,Z2560⟩,⟨Z3505,(R (R Z7654 u24 24) u31 31),Z3505,Z3505⟩⟩,⟨⟨Z732,Z4648,Z732,Z732⟩,⟨(R u68 Z1848 68),Z5357,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6350,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4081 u15 15) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4970 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,(R Z5550 u106 106),Z2151,Z2151⟩,⟨(R u124 Z3084 124),(R Z6767 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4252 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R Z5087 u86 86),Z1339,Z1339⟩,⟨(R u111 Z2431 111),(R Z5772 u106 106),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3327,(R (R Z7334 u24 24) u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z587 68),Z4480,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1602 u96 96),(R Z5226 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2623,Z6074,Z2623,Z2623⟩,⟨Z3570,(R (R (R Z7684 u24 24) u46 46) u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u111 Z749 111),Z4701,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u117 Z1905 117),(R Z5393 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),(R Z6446 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5013 u15 15) u106 106),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2219,(R Z5573 u120 120),Z2219,Z2219⟩,⟨(R u124 Z3102 124),Z6910,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z5114 u86 86),Z1384,Z1384⟩,⟨Z2454,Z5806,Z2454,Z2454⟩,⟨Z3378,(R Z7478 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z632 78),(R Z4564 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,(R (R Z5276 u87 87) u106 106),Z1729,Z1729⟩,⟨(R u124 Z2707 124),(R Z6186 u24 24),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3619,(R (R Z7839 u46 46) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4909 u15 15) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z5425,Z1951,Z1951⟩,⟨(R u57 Z2922 57),(R Z6498 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4149 u86 86) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1250 57),(R Z5034 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2249,Z5673,Z2249,Z2249⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7056 u24 24),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z478 78),Z4350,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1424 124),(R Z5158 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2494,(R Z5843 u120 120),Z2494,Z2494⟩,⟨Z3430,(R Z7576 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z689 78),Z4601,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1791 u39 39),Z5320,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2740 117),(R Z6289 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3677⟩,⟨⟨(R Z916 u86 86),(R (R Z4929 u15 15) u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨(R u121 Z2944 121),(R Z6562 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25609 ok25609)
