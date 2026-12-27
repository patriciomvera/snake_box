import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37207 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 1144050653250650119) (lf 3959808043) (lf 3959808043)) (node (lf 999913480043151502) (lf 1022418279878557708) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980484269) (lf 855775198732140566) (lf 16980484269) (lf 16980484269))) (node (node (lf 1646745) (lf 837764097616855084) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 1022431476971077688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 855775199403229216) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 131950321729590) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1035945568885194806) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 999895883695128588) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105000128732) (lf 101166210285606) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15100813457) (lf 1008923973201428566) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 1035951066443415628) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205487591464) (lf 127552879132686) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260721) (lf 14765506652) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 963864884029079596) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948553) (lf 127558583386132) (lf 16174948553) (lf 16174948553)) (node (lf 2089199) (lf 882809990636142614) (lf 2089199) (lf 2089199))) (node (node (lf 7453250302387237781643) (lf 1135001672419213319) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526737) (lf 8855274920576303972398) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900403601495359512) (lf 1022431477910601798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 108862389141536) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 963872580610506757) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1135033558256894006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 78069352267790) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 8117396151526836600880) (lf 3162371) (lf 3162371))) (node (node (lf 125905692598437) (lf 1144031962022789206) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 1144050653250650188) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 990882084149297172) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 127557308317776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 963864884029259820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 127553416003606) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473615) (lf 1026916381478387758) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 8855446057362144362542) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 15235514460) (lf 136904298930329) (lf 136904298930329)) (node (lf 1144050661371723990) (lf 828752495416639524) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 483355) (lf 1135009369605242938) (lf 483355) (lf 483355)) (node (lf 12752191664) (lf 8486466146488078221370) (lf 12752191664) (lf 12752191664)) (node (lf 8707908163813707907236) (lf 999887087736193038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260685) (lf 936849882932019256) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427555) (lf 1144037459580928096) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 8855464099248444571744) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164704931299370) (lf 120952453562388) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3260743))) (node (node (node (lf 598041) (lf 3506557) (lf 598041) (lf 598041)) (node (lf 97318524510375) (lf 8855446056262632734764) (lf 97318524510375) (lf 97318524510375)) (node (lf 47834326425623) (lf 1022413883576811558) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 10335256602) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 102258474139655) (lf 14027071633) (lf 14027071633)) (node (lf 11363716797751540088852) (lf 1026922976333217846) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 2072797) (lf 82472767504396) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933496) (lf 12752027684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214780943) (lf 125353386082380) (lf 2214780943) (lf 2214780943)) (node (lf 11953832472922519257092) (lf 9298194943326812946490) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076843046387410583718) (lf 122055320633358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244321) (lf 120958627840056) (lf 3244321) (lf 3244321))) (node (node (lf 7046897705) (lf 1135033558256893957) (lf 7046897705) (lf 7046897705)) (node (lf 14966989003) (lf 9298240002412830916708) (lf 14966989003) (lf 14966989003)) (node (lf 1941613) (lf 15570108436) (lf 1941613) (lf 1941613)) (lf 3211609)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 1144052852877934716) (lf 11745468587) (lf 11745468587)) (node (lf 1071978770662473870) (lf 1044959917515800588) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523751535) (lf 855780696290361366) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812045835) (lf 963864887317676076) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365777) (lf 1008901980485500974) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061472918) (lf 15235219512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 999895885037305888) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838659603) (lf 136348368306230) (lf 5838659603) (lf 5838659603)) (node (lf 1414163272303001642) (lf 1026943867054456886) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123709890961617) (lf 7674674273965792755724) (lf 123709890961617) (lf 123709890961617)) (node (lf 210015244697710) (lf 990896382766972966) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11476967587) (lf 1035945570965700694) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1144037459110920268) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 104463671148564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 120959433146436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 1080958476085542956) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353737) (lf 1022431474689376278) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 122058542596118) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270329483268) (lf 1144008871808172039) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 963865983540887598) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 16845946950) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 1044957170078908448) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 1008908577555300357) (lf 3825475609) (lf 3825475609)) (node (lf 8389107757) (lf 1135043453861691446) (lf 8389107757) (lf 8389107757)) (node (lf 57731139018789) (lf 855766402102116366) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 1044931877553012784) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284114751620) (lf 1035951068523839584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 9298167937122211463254) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 91263491948564) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522875) (lf 127557845188696) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1080958476085723180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836805) (lf 1022431475360464928) (lf 14832836805) (lf 14832836805)) (node (lf 8892402629997261095088) (lf 999887088541499418) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957261) (lf 1080959577006932014) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9150620984139798331438) (lf 12550824083) (lf 12550824083)) (node (lf 190221686292506) (lf 16846225512) (lf 190221686292506) (lf 190221686292506)) (node (lf 66527500640313) (lf 8560118002699601379364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797005) (lf 1144016568860000314) (lf 10805797005) (lf 10805797005)) (node (lf 12349472928) (lf 9371909862027747311674) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 999890386271125518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 12348522552) (lf 3178773) (lf 3178773))) (node (node (lf 1035923583082487942) (lf 1035953267681312868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 8855473106447699329120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 891820483057057812) (lf 1941707) (lf 1941707)) (lf 3457357))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 8486529189186280128556) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 15235072038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 990896381961666586) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 5100716039) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968695334) (lf 1135009369000722486) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 17114587351) (lf 999887087601975308) (lf 17114587351) (lf 17114587351)) (node (lf 1121530463204868280) (lf 14899511332) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 157232310435854) (lf 131950321729612) (lf 157232310435854) (lf 157232310435854)) (node (lf 15369576645) (lf 9372026955618059157562) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755045) (lf 990896381156360206) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 1556540) (lf 3227943) (lf 3227943))) (node (node (lf 15637749927) (lf 1144040758250029158) (lf 15637749927) (lf 15637749927)) (node (lf 14027382927) (lf 9150666050922397696102) (lf 14027382927) (lf 14027382927)) (node (lf 7584194605) (lf 84672461881366) (lf 7584194605) (lf 7584194605)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 8264925065921484406828) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 1022431474152505358) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 828744798835245078) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 1035922479140667397) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 1116988373153005614) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 1859644) (lf 66526963769431) (lf 66526963769431)) (node (lf 958565) (lf 999900283083882528) (lf 958565) (lf 958565))) (node (node (lf 83573018345606) (lf 138547391594550) (lf 83573018345606) (lf 83573018345606)) (node (lf 1414162721943142426) (lf 1144037459110920246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8302034753247350751392) (lf 9395732492) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 210015244697710) (lf 8117504232420335550502) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 8338730055520019054755) (lf 1117010363385823237) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1144039658134208588) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 84666422083604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408183) (lf 114362497499206) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 837764093791649836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 712787) (lf 15234940950) (lf 712787) (lf 712787)) (node (lf 13577312605488510992432) (lf 107762206408726) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 837765197128482862) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 1116988373153185838) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043081) (lf 13959454800) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 747687702123823140) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 1026922978682372154) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 1026922976333365306) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 6789095451536813932558) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761))) (node (node (lf 56628003282983) (lf 1117015860944044037) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143177) (lf 9298194958719975735382) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 11811553300) (lf 893003) (lf 893003)) (lf 3350935))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 8265105209906579554348) (lf 26941189349391) (lf 26941189349391)) (node (lf 120960776290500) (lf 1022408385884373028) (lf 120960776290500) (lf 120960776290500)) (node (lf 974965) (lf 999890387076431898) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1135002771930857477) (lf 9731956877) (lf 9731956877)) (node (lf 4094107685) (lf 9298239972726016966702) (lf 4094107685) (lf 4094107685)) (node (lf 1810525) (lf 738667307118788620) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 936838887815741476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10738679948) (lf 117656670355532) (lf 10738679948) (lf 10738679948)) (node (lf 5570617411) (lf 9150593969139103825978) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 999895883829346318) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 8117450199120411656248) (lf 3293461) (lf 3293461))) (node (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 9150666047623862812768) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958091) (lf 13288128532) (lf 1958091) (lf 1958091)) (lf 3260753))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 9371972904725949218860) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 124809469362224) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 114359544709146) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 123154228576310) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 125351037075510) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 7231862344203410636812) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072701) (lf 8560081975002093977638) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 136347495530503) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883331) (lf 1008923970718318668) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 107761669537806) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457325) (lf 14496235580) (lf 3457325) (lf 3457325))) (node (node (lf 12416589993) (lf 1135039056553410672) (lf 12416589993) (lf 12416589993)) (node (lf 14966939847) (lf 9372081023002843512934) (lf 14966939847) (lf 14966939847)) (node (lf 8389501005) (lf 8117288050842128351254) (lf 8389501005) (lf 8389501005)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 9297942734051098345516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632368042000) (lf 124806918242324) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194287) (lf 101165136543766) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 1116987274514333740) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795126800) (lf 7896044228741662457902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 1859774) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549861) (lf 882809991307231264) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 139647037456438) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 1135032458745249846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013430876934635680) (lf 120955675049996) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555360443678910) (lf 14899527718) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6778363941) (lf 1135024762163740677) (lf 6778363941) (lf 6778363941)) (node (lf 5973352521) (lf 1117024657037197388) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 972865486348091412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 127556637229126) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 8855274919476792344620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761491) (lf 1022435873004388378) (lf 1761491) (lf 1761491)) (node (lf 132507192074417) (lf 118757322850326) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783705509597364358) (lf 963865986695086126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 8855401021365870575662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101272217) (lf 1044959922616074328) (lf 15101272217) (lf 15101272217)) (node (lf 16712130775) (lf 6789194542823244169252) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 1080966174210916410) (lf 14564139161) (lf 14564139161)) (node (lf 12819308705) (lf 1135009369000869946) (lf 12819308705) (lf 12819308705)) (node (lf 128108474179749) (lf 6125039686479826386958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293449) (lf 1044957171152650288) (lf 3293449) (lf 3293449))) (node (node (lf 88858040197222780681601030) (lf 1135030259721961477) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 9298276023513268551766) (lf 614467) (lf 614467)) (node (lf 909355) (lf 1044936275599491092) (lf 909355) (lf 909355)) (lf 3260741))) (node (node (node (lf 598023) (lf 3391869) (lf 598023) (lf 598023)) (node (lf 11142328842871013457958) (lf 9150548925446248644652) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134155184308420) (lf 1022435873675477028) (lf 134155184308420) (lf 134155184308420)) (node (lf 974931) (lf 8560081968405024210970) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 1144009971790233646) (lf 10805715085) (lf 10805715085)) (node (lf 4093943829) (lf 9372080992216517935150) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057741) (lf 6051207673089068548108) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 1044925280483246116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14765211788) (lf 123154362794060) (lf 14765211788) (lf 14765211788)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 855785093800067086) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490079) (lf 999913478834225208) (lf 3490079) (lf 3490079))) (node (node (lf 3825541157) (lf 1080990361923141637) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 9372063005305799114848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 14496235540) (lf 2056395) (lf 2056395)) (lf 3473751))) (node (node (node (lf 1253521) (lf 139647037456389) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 9298239971626505338924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804653068487) (lf 16845766704) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 14899429402) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 126450682740741) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 138546787221558) (lf 8120639529) (lf 8120639529)) (node (lf 1585320401323098144) (lf 747674507984289804) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1711436585126035516) (lf 7305739406784581795878) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1319057) (lf 138546787221511) (lf 1319057) (lf 1319057)) (node (lf 13490512067) (lf 1117010363385823308) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 118756785979406) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440943) (lf 15570108476) (lf 3440943) (lf 3440943))) (node (node (lf 1400875) (lf 1135043454465704056) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 9372081032898448162936) (lf 14966907023) (lf 14966907023)) (node (lf 16980517101) (lf 8560027923010472411158) (lf 16980517101) (lf 16980517101)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 90119) (lf 90119)) (node (lf 3154468875) (lf 1144050653854679160) (lf 3154468875) (lf 3154468875)) (node (lf 1071971074081079438) (lf 1022431474018287628) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1135039063399366828) (lf 7305658333195195957270) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1646761) (lf 94566926090284) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 837765192095285294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1022435875017654328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 91270202834976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3691192343) (lf 131948911968263) (lf 3691192343) (lf 3691192343)) (node (lf 136351858360472) (lf 1080981565829988406) (lf 136351858360472) (lf 136351858360472)) (node (lf 123710025179345) (lf 96766418878476) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000063196) (lf 104464745201702) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1080987063388209228) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 720658405899026452) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 1818814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 1008900880973873196) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 1859604) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 936853186164686870) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1135001673158066220) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 9150422825756193669166) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987383320) (lf 1022435875957178438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147495) (lf 114359947362336) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 963872583764852794) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1117024657037197366) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 9529622542) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 8560118009296671146032) (lf 3195139) (lf 3195139))) (node (node (lf 774711505958748292) (lf 1144031962157006934) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 1144052852273938508) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1044925280483049492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 120960775323736) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 1062946280693907620) (lf 1008900880974053420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832836819) (lf 792721501991600160) (lf 14832836819) (lf 14832836819)) (node (lf 132506789224625) (lf 6789122479731647971354) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 1026916381612605486) (lf 5435957263) (lf 5435957263)) (node (lf 3691405331) (lf 9150593962542034059310) (lf 3691405331) (lf 3691405331)) (node (lf 9150593986187843141784) (lf 1859806) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 7231952429390097743908) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1135009369000722439) (lf 12550627475) (lf 12550627475)) (node (lf 12752191648) (lf 8855401027962940342330) (lf 12752191648) (lf 12752191648)) (node (lf 9003056068993060733092) (lf 87970459942926) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 972878680487854136) (lf 3293453) (lf 3293453))) (node (node (lf 783718705347707014) (lf 1144037459110920199) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140427) (lf 9150612004428334268512) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958125) (lf 127550328635412) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 598057) (lf 3539325) (lf 598057) (lf 598057)) (node (lf 105015240155307) (lf 9150593961442522431532) (lf 105015240155307) (lf 105015240155307)) (node (lf 12618104419557713788998) (lf 1022418281623388198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13651122103079349665842) (lf 882809990904578074) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 102263641554998) (lf 14027202705) (lf 14027202705)) (node (lf 11363716799950563344404) (lf 1035930175722176566) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 15101321431) (lf 855768600991186956) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521802424) (lf 114360215797796) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127759) (lf 126450682920965) (lf 1812127759) (lf 1812127759)) (node (lf 97926681079912863791333380) (lf 9371981919621785370682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 9529950222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 14899675192) (lf 3277089) (lf 3277089))) (node (node (lf 11342766245) (lf 1135033558861054054) (lf 11342766245) (lf 11342766245)) (node (lf 14027415695) (lf 9372026978707803340900) (lf 14027415695) (lf 14027415695)) (node (lf 7584194661) (lf 6789095455934860443670) (lf 7584194661) (lf 7584194661)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 783720896786710572) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 15234859020) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 999895884366217238) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 1008900883457245228) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 1026916379263418414) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 16845832248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 8560081971703559094304) (lf 991349) (lf 991349))) (node (node (lf 5838921751) (lf 136347495350279) (lf 5838921751) (lf 5838921751)) (node (lf 1414163272303001626) (lf 1080987063388209206) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123709890961569) (lf 8117396131735627300876) (lf 123709890961569) (lf 123709890961569)) (node (lf 210015244697710) (lf 122058542727206) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1035953265466703948) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 972859988789870612) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473717) (lf 14899773508) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 1116987273641377836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 1022435872735952918) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 1044939577221775382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11610988683) (lf 1144008872412823596) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 1008901980485681198) (lf 11879686313) (lf 11879686313)) (node (lf 14564384921) (lf 1022435876628267088) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 14899478560) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1008908580038639674) (lf 5972959257) (lf 5972959257)) (node (lf 1423205656064114732) (lf 1144052852273938486) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 107598678076773038304280644) (lf 7305586271203111387150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 11811651632) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 1035951068658057312) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638012101) (lf 9371954913417183887446) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 104464745021460) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244349) (lf 14899970140) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 1116987273641558060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482329) (lf 1044959918857977888) (lf 16443482329) (lf 16443482329)) (node (lf 1085498367919390896) (lf 87971265249306) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 1080959577141149742) (lf 3288604689) (lf 3288604689)) (node (lf 102266595197074) (lf 9298194936729743179822) (lf 102266595197074) (lf 102266595197074)) (node (lf 190221686226970) (lf 639588116927201292) (lf 190221686226970) (lf 190221686226970)) (node (lf 13872496543863466164312) (lf 101166076067876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832378011) (lf 1144016568389681159) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 8412724206189379584058) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 91268994875406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 122058542874680) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583015338118) (lf 1080989263820882020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 9150621011627589025888) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941675) (lf 1044942872669356052) (lf 1941675) (lf 1941675)) (lf 3490125))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 131403519221927) (lf 8855464070661142249516) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 122058542628890) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 9060319286) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245968695318) (lf 1144016568389681206) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139653010940118) (lf 87970325725196) (lf 139653010940118) (lf 139653010940118)) (node (lf 2072827) (lf 127554355527716) (lf 2072827) (lf 2072827))) (node (node (lf 157231907782670) (lf 131950455947340) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026930679425286276) (lf 9298276008120105762874) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 122058542530574) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260711) (lf 13153894460) (lf 3260711) (lf 3260711))) (node (node (lf 11879653541) (lf 1135039055815114757) (lf 11879653541) (lf 11879653541)) (node (lf 16040845521) (lf 9298240003512342544486) (lf 16040845521) (lf 16040845521)) (node (lf 8389501029) (lf 6789122477532624715798) (lf 8389501029) (lf 8389501029)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 8412499018511429255212) (lf 12550791339) (lf 12550791339)) (node (lf 53331750395921) (lf 15234875406) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 7969822184643240591382) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 1035922481221517356) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 1135002771930923054) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 2056252) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 101165807632416) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 138546787041287) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276715) (lf 1035953265466703926) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 12751831052) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204310257855) (lf 114360350015526) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1351717) (lf 1117010364258517078) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1080990361923141708) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 10334978068) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 118760544075846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 97318390292645) (lf 7896044227642150830124) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 16845553686) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510795824) (lf 108861718052886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154255887) (lf 837765197262700590) (lf 3154255887) (lf 3154255887)) (node (lf 132503030833297) (lf 1135002771931103278) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043033) (lf 15235416144) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986667575) (lf 855775199671664676) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 1035930177802911802) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 1035930175722324026) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 855768601125404686) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 114361021104176) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199971) (lf 1117015861816655968) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 101159096746004) (lf 892971) (lf 892971)) (lf 3547567))) (node (node (node (lf 139271) (lf 3187075) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 8412679162496524402732) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184308434) (lf 1022418281489170468) (lf 134155184308434) (lf 134155184308434)) (node (lf 958547) (lf 91269800181786) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 10805715087) (lf 10805715087)) (node (lf 4094107669) (lf 9372026949020989390894) (lf 4094107669) (lf 4094107669)) (node (lf 6510321741) (lf 792710503452540940) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456441) (lf 972867685371576356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120957017735308) (lf 117653516156935) (lf 120957017735308) (lf 120957017735308)) (node (lf 13356277955) (lf 9298167921729048674362) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 8560081961807954444302) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326229) (lf 107764488110136) (lf 3326229) (lf 3326229))) (node (node (lf 3825541159) (lf 1135032459483644004) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 9298240000213807661152) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958059) (lf 122059749982228) (lf 1958059) (lf 1958059)) (lf 3342673))) (node (node (node (lf 1253509) (lf 8925921287) (lf 1253509) (lf 1253509)) (node (lf 96218744414351) (lf 8855473077860397006892) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 1044959919931719728) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 118757591285786) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 123154362794038) (lf 10403111059) (lf 10403111059)) (node (lf 3825655833) (lf 126450682921014) (lf 3825655833) (lf 3825655833)) (node (lf 53332555735073) (lf 7305649320498383061004) (lf 53332555735073) (lf 53332555735073)) (node (lf 1711436585663037532) (lf 96768163708966) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1297089471455625232) (lf 136348502523980) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027664485213765386246) (lf 1026938369496236108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500755017) (lf 108861181181966) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522861) (lf 122060555386940) (lf 3522861) (lf 3522861))) (node (node (lf 15637815465) (lf 1144046255673950320) (lf 15637815465) (lf 15637815465)) (node (lf 13624729743) (lf 9298276037806919712880) (lf 13624729743) (lf 13624729743)) (node (lf 8389500973) (lf 999887088273063958) (lf 8389500973) (lf 8389500973)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9371729710346070769708) (lf 1417261) (lf 1417261)) (node (lf 12396716465226405969936) (lf 15234203668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 104463671459862) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 1116987274648551468) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 8264979110216524578862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900407449987498056) (lf 2056382) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072821) (lf 936853186835775520) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 102263507484730) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078618) (lf 1144039658134208566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827491) (lf 14899314700) (lf 827491) (lf 827491)) (node (lf 1148555360443547838) (lf 127554489745446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274378863047984037892) (lf 1135024762768031830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1135039055815114828) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 122056528363540) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277113) (lf 118761215164496) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 9150422824656682041388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 1044959918455324698) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 120956346138646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 963865986829303854) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 15235481688) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 999895885305741348) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878685320454294) (lf 1116994971095728186) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819243169) (lf 1144016568389828666) (lf 12819243169) (lf 12819243169)) (node (lf 130307497435301) (lf 6789122473134578204686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326217) (lf 14899609648) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614411) (lf 9372062999808240975958) (lf 614411) (lf 614411)) (node (lf 811083) (lf 12348489748) (lf 811083) (lf 811083)) (lf 3342661))) (node (node (node (lf 335889) (lf 3416479) (lf 335889) (lf 335889)) (node (lf 11142328842871013457934) (lf 9298122878036193493036) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 96767358402586) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1144009971924451374) (lf 11879456909) (lf 11879456909)) (node (lf 7852236821) (lf 102259682132022) (lf 7852236821) (lf 7852236821)) (node (lf 16980386013) (lf 6789077436038792790028) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 11006345252) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14765260940) (lf 125351037075461) (lf 14765260940) (lf 14765260940)) (node (lf 8338874188302428700867) (lf 9298185936127558189114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 8117396132835138928654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522847) (lf 114361557975096) (lf 3522847) (lf 3522847))) (node (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 9372081019704308629600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 14764703764) (lf 2056363) (lf 2056363)) (lf 3490135))) (node (node (node (lf 1384593) (lf 783720902088310828) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 9372026947921477763116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 101161714024504) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 127553684439066) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 126452763508790) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 139646433067062) (lf 8120639513) (lf 8120639513)) (node (lf 1585320401323032608) (lf 855775198061051916) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 14020088509751603462204) (lf 7674674288259443916838) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15100813457) (lf 138547525812300) (lf 15100813457) (lf 15100813457)) (node (lf 14430052551) (lf 1135024762163740748) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 120955809267726) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 13289111622) (lf 3457327) (lf 3457327))) (node (node (lf 3154485291) (lf 1135043453861691399) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 1022395190134030348) (lf 16040648847) (lf 16040648847)) (node (lf 16175177901) (lf 90170020102166) (lf 16175177901) (lf 16175177901)) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159822) (lf 1022435872064864268) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 999890386807996438) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767374980) (lf 94567060308012) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 95662612332590) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1044959920468590648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 6789194540624220913696) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 131950455947318) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1117010363385823286) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 828739301277106188) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703836) (lf 882796790993616934) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 1026938371710943318) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1117015860944044108) (lf 15503909063) (lf 15503909063)) (node (lf 136904835916005) (lf 747680004065902612) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375413) (lf 15570813032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1026915279751790636) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 2056212) (lf 15101206673) (lf 15101206673)) (node (lf 1958063) (lf 972881983183716374) (lf 1958063) (lf 1958063))) (node (node (lf 9887652990688889487364) (lf 1144008871808172037) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 15101272279) (lf 1044959921408114758) (lf 15101272279) (lf 15101272279)) (node (lf 8121147479) (lf 118757993938976) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 963872580610506759) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 1135039055815114806) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 6124994650483552600078) (lf 1859747) (lf 1859747)) (node (lf 3260675) (lf 101166881374256) (lf 3260675) (lf 3260675))) (node (node (lf 8412490009117514285188) (lf 1026943869269082208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 11006148628) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 1044957173837004888) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1026915279751970860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587536) (lf 855771900465643546) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731789) (lf 1035923580733145134) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 9298167915131978907694) (lf 3959840803) (lf 3959840803)) (node (lf 6241804315) (lf 2056414) (lf 6241804315) (lf 6241804315)) (node (lf 66528440295481) (lf 7674674287159932289060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 12550627467) (lf 12550627467)) (node (lf 12752126112) (lf 9150548933142830039098) (lf 12752126112) (lf 12752126112)) (node (lf 9003074083391570215076) (lf 90169483231246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 990893079265771576) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 1144037459715145824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 9298185957018279116896) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 491540) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 9298167914032467279916) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788950) (lf 1022425978204897318) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023669) (lf 936853186433122330) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252850316) (lf 5100716037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 1080966172666970166) (lf 31339772796967) (lf 31339772796967)) (node (lf 140202833862871) (lf 84671790792716) (lf 140202833862871) (lf 140202833862871)) (node (lf 9187586568371679461560) (lf 118758262374436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 157232310468630) (lf 126452763508812) (lf 157232310468630) (lf 157232310468630)) (node (lf 11953940559313576148996) (lf 9150666026733141884986) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 936853185627815950) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861))) (node (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 14966988999) (lf 9298276031209849946212) (lf 14966988999) (lf 14966988999)) (node (lf 8389533805) (lf 855768601662275606) (lf 8389533805) (lf 8389533805)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 783720898263105580) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395977) (lf 16845471756) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 8560081966206000955414) (lf 8523735143) (lf 8523735143))) (node (node (lf 5033287691) (lf 1008900883591462956) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688745) (lf 1035923578652377134) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 124808529051708) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 96767761055776) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 136348502523958) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414163272302936090) (lf 1117015860944044086) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 123709622460577) (lf 101164465455116) (lf 123709622460577) (lf 123709622460577)) (node (lf 25636626550) (lf 12752044070) (lf 25636626550) (lf 25636626550))) (node (node (lf 11476983971) (lf 1080981567239487574) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1080989262411497548) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 122055857192980) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 127556503011396) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 1135001672419295276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069898621072) (lf 138003608682518) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 12751912982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021453) (lf 95666437537838) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833321) (lf 1026916379263598638) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930391) (lf 124809469624400) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800631) (lf 127554087092256) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1008908580172857402) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 963872580610654266) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 999881590177972238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 12752126000) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080987064797626464) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 8855473100950141190230) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 882796790993436692) (lf 909421) (lf 909421)) (node (lf 3277117) (lf 127558113624156) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1135001672419475500) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 15235022880) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367650955440) (lf 90170288537626) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 1116988374025961518) (lf 5436088337) (lf 5436088337)) (node (lf 4094107699) (lf 9371981913024715604014) (lf 4094107699) (lf 4094107699)) (node (lf 1558296054108602394) (lf 855762003921321996) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 13872496543863466164280) (lf 104464610983972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832328845) (lf 1144016568994218042) (lf 14832328845) (lf 14832328845)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 792711603769704462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 12752191544) (lf 3227925) (lf 3227925))) (node (node (lf 1384489) (lf 1117018060839911524) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 9298194964217533874272) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 13153894420) (lf 1958115) (lf 1958115)) (lf 3211601))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 105015240155279) (lf 9150611975841031946284) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653084887) (lf 1022431476434206768) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 1044939577490210842) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 117656670355510) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968597014) (lf 117653516156982) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 6789194543922755797030) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 136347495530501) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9372062984415078187066) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1044939576684904462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 13288128572) (lf 3326247) (lf 3326247))) (node (node (lf 12416524453) (lf 1135039056419192944) (lf 12416524453) (lf 12416524453)) (node (lf 14966988943) (lf 9372026979807314968678) (lf 14966988943) (lf 14966988943)) (node (lf 7315693645) (lf 855771900197208086) (lf 7315693645) (lf 7315693645)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 8855220876281263800364) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 16845488142) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 8117396137233185439766) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 1035922481355735084) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 1144009971319881774) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882073) (lf 15235530942) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 122056528592928) (lf 16712114405) (lf 16712114405))) (node (node (lf 117657945956486) (lf 138547525812278) (lf 117657945956486) (lf 117657945956486)) (node (lf 105015911276699) (lf 1080989262411497526) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714698912) (lf 107761535320076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140203773386943) (lf 118758396592166) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3020202019) (lf 1117010363385823239) (lf 3020202019) (lf 3020202019)) (node (lf 5973286981) (lf 1135033558256894028) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 747685501624123412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473719) (lf 120959567364166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 680003) (lf 1022418280818081818) (lf 680003) (lf 680003)) (node (lf 13577312604388730732592) (lf 114359276273686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 95666437718062) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686377) (lf 1144009971320061998) (lf 16174686377) (lf 16174686377)) (node (lf 15101272265) (lf 16846028880) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 8560036937906308562980) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 1035930177937129530) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 1080966172667117626) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 999883789201260558) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227913) (lf 118759067680816) (lf 3227913) (lf 3227913))) (node (node (lf 56628003266595) (lf 1117015860944044039) (lf 56628003266595) (lf 56628003266595)) (node (lf 5167996995) (lf 9298239994716249522262) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 936849882931986452) (lf 909411) (lf 909411)) (lf 3195205))) (node (node (node (lf 204807) (lf 3219847) (lf 204807) (lf 204807)) (node (lf 25841409253391) (lf 8486466138791496826924) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154915823812) (lf 124805576097828) (lf 134154915823812) (lf 134154915823812)) (node (lf 958515) (lf 855780696558796826) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 1135002771930857479) (lf 11879456911) (lf 11879456911)) (node (lf 7852236857) (lf 9298276001523035996206) (lf 7852236857) (lf 7852236857)) (node (lf 8389402717) (lf 882782497342128140) (lf 8389402717) (lf 8389402717)) (node (lf 136905775325369) (lf 990882084149493796) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14765260954) (lf 117656804573260) (lf 14765260954) (lf 14765260954)) (node (lf 13624713411) (lf 9371954898024021098554) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 96766553096206) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 108863999754296) (lf 3162391) (lf 3162391))) (node (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 9372026976508780085344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 13959299092) (lf 1859787) (lf 1859787)) (lf 3408215))) (node (node (node (lf 1384581) (lf 9060319237) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 9298194935630231552044) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976631447) (lf 11811971120) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 120956614574106) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 125353251864630) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 131948912148534) (lf 8120639543) (lf 8120639543)) (node (lf 53332287299617) (lf 999889286625263628) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436585663037500) (lf 828753594928267302) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319065) (lf 138546787221509) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 1035945568885194828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 8117504219226196017166) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 14764703804) (lf 3359023) (lf 3359023))) (node (node (lf 15637881001) (lf 1144046255808168048) (lf 15637881001) (lf 15637881001)) (node (lf 14966939791) (lf 9372063014101892137072) (lf 14966939791) (lf 14966939791)) (node (lf 7315497005) (lf 87970996813846) (lf 7315497005) (lf 7315497005)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 837764092583657516) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078722576) (lf 124808529051668) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958119) (lf 122055857504278) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 1135001672419213317) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 8412553062806469427246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691792317210438467608) (lf 15235317828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 122058542678048) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 102259682131975) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 1080990361923141686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843875) (lf 127552744914956) (lf 843875) (lf 843875)) (node (lf 1148555359906676926) (lf 828759092486406192) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 95119098552483) (lf 1135024762163740679) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 1144046255204073548) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 10737680404) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309881) (lf 120960238452816) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 9297996777246626889772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 15234973722) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 1044957169407819798) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140973581) (lf 1008901982968873006) (lf 1140973581) (lf 1140973581)) (node (lf 450611) (lf 9298122879135705120814) (lf 450611) (lf 450611)) (node (lf 16711884953) (lf 16846094424) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 8560081973902582349860) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 1116994971229945914) (lf 1269787) (lf 1269787)) (node (lf 12416589985) (lf 8265105217603160948794) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229124) (lf 855771899660337166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 127555160834096) (lf 3195149) (lf 3195149))) (node (node (lf 127004935774371) (lf 1135030260460388448) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663171) (lf 9372081014206750490710) (lf 1663171) (lf 1663171)) (node (lf 811051) (lf 114354578489364) (lf 811051) (lf 811051)) (lf 3162439))) (node (node (node (lf 598033) (lf 3441021) (lf 598033) (lf 598033)) (node (lf 11142328842871013425166) (lf 8412724198492798189612) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 48934106587207) (lf 15235055652) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 999900282681229338) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 102258474139653) (lf 14026940557) (lf 14026940557)) (node (lf 11363716799950966112292) (lf 963872580610506806) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1843421) (lf 855766401967898636) (lf 1843421) (lf 1843421)) (node (lf 136904835801273) (lf 990896382632755236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214813719) (lf 125353251864652) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 9371972912422530613306) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 999900281875922958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178785) (lf 999917876880801848) (lf 3178785) (lf 3178785))) (node (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 8855473108646722584676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 127558247841812) (lf 1663147) (lf 1663147)) (lf 3539287))) (node (node (node (lf 1646737) (lf 94566925910060) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 9298276000423524368428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 124806918275128) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 6789140497428692369440) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 126452897726518) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289750265880) (lf 1008923970718318646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585320401054597152) (lf 6789194529629104635916) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703836) (lf 8117396146029278461990) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843361) (lf 139646903238732) (lf 1843361) (lf 1843361)) (node (lf 15503794375) (lf 1144031961552699468) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 1044957168870948878) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 13960200272) (lf 3211569) (lf 3211569))) (node (node (lf 3959791659) (lf 1135043454599921784) (lf 3959791659) (lf 3959791659)) (node (lf 16040845455) (lf 124803965157388) (lf 16040845455) (lf 16040845455)) (node (lf 16980484325) (lf 6494001593950499291158) (lf 16980484325) (lf 16980484325)) (lf 3473761))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (node (lf 3959775243) (lf 1144052852273938439) (lf 3959775243) (lf 3959775243)) (node (lf 1071978771065127054) (lf 124809469067276) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584211047) (lf 91269531746326) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 963864887183458348) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365801) (lf 963865983540707374) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076770979996205891734) (lf 12348842040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 792721499374354464) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691175955) (lf 136347495350277) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1135024762163740726) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025113761) (lf 7231952416195958210572) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 11140562982) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1135030259721961548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 82467398795284) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391797) (lf 114362363281476) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 1035922479140749356) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948497) (lf 1022418280549646358) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 990896381693231126) (lf 1974385) (lf 1974385))) (node (node (lf 9887797105876965343236) (lf 1144008872278605868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 15235334214) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 120957017227296) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893717) (lf 963872583899070522) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 1144046255204073526) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 6789077437138304417806) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 122057602334768) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 1026943869403299936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 828753594659684372) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 14899937368) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 1035922479140929580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832787653) (lf 1022424878290599968) (lf 14832787653) (lf 14832787653)) (node (lf 1085498367919587504) (lf 8117288053041151606810) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 1035923580867362862) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9371954891426951331886) (lf 12550824099) (lf 12550824099)) (node (lf 190221686292554) (lf 15571116136) (lf 190221686292554) (lf 190221686292554)) (node (lf 66528305946681) (lf 8117396144929766834212) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 102264984453258) (lf 1144016568389681157) (lf 102264984453258) (lf 102264984453258)) (node (lf 104465954111648) (lf 9298122885732774887482) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 855775198195269646) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1044936275599523896) (lf 3162383) (lf 3162383))) (node (node (lf 1035920284480454790) (lf 1035953267547095140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458688581) (lf 9371972933313251541088) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056429) (lf 1556500) (lf 2056429) (lf 2056429)) (lf 3375437))) (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 9371954890327439704108) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713690646) (lf 1044959919260631078) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056437) (lf 972881983452151834) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 8926101558) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1116994970222805046) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114603743) (lf 855771899526119436) (lf 17114603743) (lf 17114603743)) (node (lf 1121531562716496056) (lf 120957285662756) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 157232310468622) (lf 126452897726540) (lf 157232310468622) (lf 157232310468622)) (node (lf 15369543875) (lf 9298239979323086733370) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 972881982646845454) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 118760007204924) (lf 3162407) (lf 3162407))) (node (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 16040730823) (lf 9372081021903331885156) (lf 16040730823) (lf 16040730823)) (node (lf 7584194637) (lf 999883789738131478) (lf 7584194637) (lf 7584194637)) (lf 3293529)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 7895990184446622285868) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 1022413881966198798) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 96767089967126) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 1080959575597170734) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332287348809) (lf 811068) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024117) (lf 828750296393383968) (lf 1024117) (lf 1024117))) (node (node (lf 118207768879251) (lf 138546787041285) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584825526706189451290) (lf 1135030259721961526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1013431976714764496) (lf 122055186415628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 25636626542) (lf 108862791794726) (lf 25636626542) (lf 25636626542))) (node (node (lf 12013854883) (lf 1080981567373705302) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1135032458745249868) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 10066509844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 8117504250012521594950) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1144008871808253996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 999906879482658838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774698310208405636) (lf 95666571755566) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1080959575597350958) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509721) (lf 1044959922079203408) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 6789149506826970382372) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1026922978548154426) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 1008908577555447866) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 82472901722126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 1080987064931844192) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 9150621006130030886998) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 11140382740) (lf 893027) (lf 893027)) (node (lf 3309885) (lf 15571075176) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 1144008871808434220) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269854691524) (lf 16845635616) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085497268139327664) (lf 747682204565684250) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 1116988374160179246) (lf 5436219409) (lf 5436219409)) (node (lf 4094058517) (lf 9150666020136072118318) (lf 4094058517) (lf 4094058517)) (node (lf 190221015138330) (lf 78074720927756) (lf 190221015138330) (lf 190221015138330)) (node (lf 13872496543863466033208) (lf 882795691481989156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832377997) (lf 117653516156933) (lf 14832377997) (lf 14832377997)) (node (lf 5570601027) (lf 8855446063959214129210) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563297027211302) (lf 855780695753490446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 7674728341350577111096) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 1117018060974129252) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 9371981940512506298464) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 972886377069330452) (lf 2056431) (lf 2056431)) (lf 3244369))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 131404458762415) (lf 9298185928430976794668) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110881943) (lf 122057602654256) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 12751945754) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 117656804573238) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 123151745384502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332555800657) (lf 738667308729532428) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056379) (lf 999895885439959078) (lf 2056379) (lf 2056379))) (node (node (lf 6509830169) (lf 136348368306252) (lf 6509830169) (lf 6509830169)) (node (lf 56630687899719) (lf 9372080998813587701818) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 12751847438) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 13959299132) (lf 3375405) (lf 3375405))) (node (node (lf 15637749925) (lf 1135039055815114759) (lf 15637749925) (lf 15637749925)) (node (lf 16040730767) (lf 9298276032309361573990) (lf 16040730767) (lf 16040730767)) (node (lf 7315693613) (lf 7969714098252183502870) (lf 7315693613) (lf 7315693613)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 9150368781461153497132) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 124805575901204) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974511) (lf 999900282412793878) (lf 1974511) (lf 1974511))) (node (node (lf 10403045515) (lf 1080958477495304236) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 837765193303277614) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769417) (lf 1556579) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040053) (lf 10737909792) (lf 2040053) (lf 2040053))) (node (node (lf 117657878806662) (lf 139646903238710) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911211163) (lf 1117018059967332406) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 114358605185036) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 120957419880486) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3020234789) (lf 1117010364392734806) (lf 3020234789) (lf 3020234789)) (node (lf 7047028805) (lf 1144040757645852748) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 828750296124751892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 14899789894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 1022431474957811738) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 999917874599100438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 95666571935790) (lf 11745239183) (lf 11745239183)) (node (lf 16174686353) (lf 8486466139891008454702) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 124809469689944) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 91270471270436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 14563942553) (lf 14563942553)) (node (lf 12819308721) (lf 1116994970222952506) (lf 12819308721) (lf 12819308721)) (node (lf 134705812644005) (lf 84671925010446) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260681) (lf 120958090969136) (lf 3260681) (lf 3260681))) (node (node (lf 56628540203047) (lf 1117015861950873696) (lf 56628540203047) (lf 56628540203047)) (node (lf 630859) (lf 9372026971011221946454) (lf 630859) (lf 630859)) (node (lf 909387) (lf 990893079265738772) (lf 909387) (lf 909387)) (lf 3227973))) (node (node (node (lf 335879) (lf 3375485) (lf 335879) (lf 335879)) (node (lf 61026049777679) (lf 8855401020266358947884) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184259268) (lf 1022431475628900388) (lf 134155184259268) (lf 134155184259268)) (node (lf 974947) (lf 999895884634652698) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 1135002772669693998) (lf 14026940559) (lf 14026940559)) (node (lf 3825508373) (lf 9372062977818008420398) (lf 3825508373) (lf 3825508373)) (node (lf 8389369933) (lf 9395404812) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238745) (lf 122056797028388) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120957017735308) (lf 123154228576332) (lf 120957017735308) (lf 120957017735308)) (node (lf 13624729795) (lf 8855464078357723643962) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 828740400788733966) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408159) (lf 8117504242315940200504) (lf 3408159) (lf 3408159))) (node (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 100344237589254090412032012) (lf 9298276029010826690656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859755) (lf 122060286918676) (lf 1859755) (lf 1859755)) (lf 3424599))) (node (node (node (lf 1646725) (lf 126452897726469) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 9150666019036560490540) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 15235153968) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 1044957169676255258) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 125353386082358) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 136347495530550) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401323098192) (lf 90169349013516) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1711436585662906428) (lf 855785095410679846) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 15100813465) (lf 138547391594572) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504451858438) (lf 1080981565829988428) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642341) (lf 114358739402766) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 1818684) (lf 3408175) (lf 3408175))) (node (node (lf 8560118009301034123428) (lf 1135043453861691397) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845511) (lf 9372081028500401651824) (lf 16040845511) (lf 16040845511)) (node (lf 16175177957) (lf 738672806287671318) (lf 16175177957) (lf 16175177957)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 94563100704812) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 124809065988116) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 10066821142) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 1135001673023848492) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 8486340039101441851438) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987498008) (lf 16845930564) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2023543) (lf 12751994912) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 102263641702458) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 1117019159478976566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876195) (lf 747675606019375118) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 7231952435987167510576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692565667) (lf 1135024762902249558) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1135043453861691468) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 936838887815544852) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 14899871824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 16845586458) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 14899396630) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731791) (lf 1008901983103090734) (lf 2214731791) (lf 2214731791)) (node (lf 483379) (lf 8412724199592309817390) (lf 483379) (lf 483379)) (node (lf 136904298930377) (lf 14764761180) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 96768029491236) (lf 16577781975) (lf 16577781975))) (node (node (lf 221195) (lf 1135009369000722437) (lf 221195) (lf 221195)) (node (lf 104465954111648) (lf 8412679170193105797178) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229092) (lf 8117288046444081840142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 882806686598266936) (lf 3244301) (lf 3244301))) (node (node (lf 127005338443943) (lf 1144037459110920197) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 8486529217773582450784) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 118753161871380) (lf 614443) (lf 614443)) (lf 3211591))) (node (node (node (lf 335897) (lf 3473789) (lf 335897) (lf 335897)) (node (lf 11142328842320922066958) (lf 8486511174787770613804) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48934106488855) (lf 16845668388) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 101165404979226) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 102263507337270) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950966112276) (lf 1008908577555300406) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16980386013) (lf 999881590043754508) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 122058542710820) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214813711) (lf 125351037075463) (lf 2214813711) (lf 2214813711)) (node (lf 55530505183301) (lf 9150620990736868098106) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 101164599672846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211553) (lf 118759604551736) (lf 3211553) (lf 3211553))) (node (node (lf 7046832169) (lf 1117019160485757030) (lf 7046832169) (lf 7046832169)) (node (lf 14027415751) (lf 9298194966416557129828) (lf 14027415751) (lf 14027415751)) (node (lf 9224444023323630321834) (lf 1818644) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178841))) (node (node (node (lf 1384601) (lf 94567060127788) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 9372062976718496792620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 1022425979412856888) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 90170691190816) (lf 1859763) (lf 1859763))) (node (node (lf 1243006692703223812) (lf 131948911968261) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622825) (lf 1026938369496236086) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212121) (lf 792710504258076684) (lf 123710025212121) (lf 123710025212121)) (node (lf 139105000128748) (lf 8560118003799113007142) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15100813465) (lf 139647037456460) (lf 15100813465) (lf 15100813465)) (node (lf 14430036163) (lf 1026943867054456908) (lf 14430036163) (lf 14430036163)) (node (lf 108807751456828358694338600) (lf 14899331086) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244337) (lf 14497071192) (lf 3244337) (lf 3244337))) (node (node (lf 3154468899) (lf 1144050653720461432) (lf 3154468899) (lf 3154468899)) (node (lf 1071978771065159878) (lf 1022405085738827788) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906676909) (lf 6789149499130388987926) (lf 15906676909) (lf 15906676909)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p37207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c89a8c93226e03741238325224544de89b9013064a24ba89bc325126144d64e889d3084e0212899c0e1010944c64e889d3222144be0b68348a25b322c8938c92a25702b4123512999260c04645912785a63092892c66f0cce1b7c09c86e0a2470ca451b5121897a1b8a88fc4270c9544764d289a701091cde39b80ff105a1d3a88dc38f0946154603285510fc9446639a88450f9d445e4ea89d70109445606b8084a22704e40425111856e0ad4042510f83fa0c9c186510d8c3209fa22cc30d0f52133a228c4510cd61162885c2c102823f8c26487a98f521ecc3fa51098dda1aec30d8718a1d31acc87445a38dd6168a7f4c6eb0d363fa286ad0d50e31441e42687d6a20b04e40f880e30109440e3d987a8a2030a7c13d50ff853e09fa87ec79521f720dc40a50f9870a156a87bc8650f3e1c2c32d8308a1eb402442b50f3876e43ba878c431098d43be0a084caa1db1fe427d50eb90b61fea874c10b05dd420e8579082a1cf18942ef46ff8bf21bfa872c41109f5438e1d58084a1c3154403250df83de16a23cec7f70f3943762188464a183129486050db82fa43662528512a1af182485d50d58cea0c62869c6190c95434641385c0a19f185438b50cd8c3209ea865c10b1c7d432635e87168e571cac42c50c7876e17c4839472f8e5e215c37a50c58dde084c196831ca187084c2ef50bba15e42ec84150c18872121285fc66d0d02114a85ec48d08a542ee3f587090e5e194442b86f2a173219c3f55083899613242db9082a15b1fb442c90aca16f1fec27d50b58dde3ff634d8ffc8e0b1bbc38250b38c2a1c72858c10b1c511ffe356870c8e5b1cb43ff50af90ca21a4397872b10ae1fb4856c4cb099216c432986f2a15703cc08b50a98d36114a84bc5f3212e1c22700c43b087a00ba244c10b036e3802241c4890ce6120a853c6112021429630b85dea1470efc1de802ea1431bcc84fd069213b1aa4306870aa13714742a750998a4218741c286bf0ac5425e83486f8a12b07a40f1853ea117422c2e048218fd62084263865d0b81424e39788210b8142462e082591046216c3bb508f8b82215c4338820a11b147c3368fb9204a07a429f508b9052131c3f9c72d0fe5422625c8084a10f216c3f65001a0021fb2842d06310d5420e32c8708a103148c292802ea0ff217c3e4c8370f9141f6318907b90b2216c41850799f6a20ba3bac5e920be18c43ba8867105d41de218810b08d141d61db907390d21cac3f688650e5e215c26b86f30ca6131a838c6090e1541be0c781caa0db02c4201506b8a3e17fc81c5069a09e2192833c54d20cb1de4831c84d102541861008258a0bf07ec1458258a0bb174c2e783189f7f3efc2e047d9902a20dc3ec505b8e22412412c50598b821fc441b8826a0af0b0418450558402414e16083108b47136c2d150518fd6413e4338856a09b1c44824825ca09720dc3bd50498ef620dc43650478386187c0e3504585fa01943cd8551905a1cda135c04f0aa209ac0e25043807a078c0c381a6a083013c0f28267038540fe33a86810901155e29085570bbd40f60c381a4a07707940f18242a0731bbc10685dea067013c8195037809e079c042503590aa1df2819c1c7005a0e1a818c051074a0212817cead0c5a3a8a816c3371d1940ae29086ed0d761a0a814c339067a3cb2810c04f204140960f19024a04f0ce47865025809e061c0e3502384ce407a810c1c7002e021280fc04f03ca072280ec06506e61cc43dec8530f79406e37686b52029406680b84cb06161fac32a872f10ae1bea80bc79f0f4e1cbc39688570fe6132426586530b621bea80ac62306621c62380c6eb0bfa1a6437f44df8dd6137c3498700a0270bfc1808084a0231ab4388500f875e02122d7c5af0df6215c397879f10720c242de86628b5f16bc2d986630612403641e884d0f45402e25b8512a013219c3cf500785821ab418890059fd61c2a801cff909ed400639588689f9f1bbc7e74fe58a361a442f78fe49fff147c29e470586360c7433685cb0e093f5e09e815494e729cc5f48fd717d93ff627087009ff70ea436f4fd79fae2fac7fac4e11fe93fe67da87f89fef042c0b24ff58d263fce37587009fe316cc1844fef8e1a1c3c32d85b91fc705041884fd79fae215c39788650e1a1ab458e4fe190d21cac3f684ca9faf1a3c7f18fd697bb1a3c2f983290de91e865ee872f10ae3f843d0872b10d23fb6386870f0ca216b437a4fe1861619547f04feb90d23f6642d87a097bb1e7c432830b0cb61c32539cfd917d629cc3448bdd0bfa1a147f34fe989c21c127f3c6eb0dfd29ce5f686a10e1a219439788471fb22fac53986cf05ea2c72539c8650e5e200c375848d09222eb434d843909c21c1422785e10bfa18041ae8bdd14e6146c7f2c1990a5d3f667ec8fe389b22e4a7f0c30d0b661bd27eccbed0d423f647efc8571fbb1cbc432870c9fb71bbc18c4fd98d0e3f5e37985f117253f561d585a89fa71fac3f6872f0e56215c4348fd18de616b43844fcf841a0c727e6c1410402132433083109f970edc2654fc98e1a21a439587ed076e17d47e3865d098d3f1e3088fc583f63f0e3858fc18b8221a47dfc85b10453ef634385f10de93eee160830e9f730b1c0e34fb782820c327dac86710c93ece2f98fb18d1e1bca2d1c69b0e0916862d080830b45) (ReplayFast.packedGroup 6 0x461c0e19173065e462c00a81110f261ab401e82bd03323ac48cb88c50c22464c35c91951311465e15e86ad007a18340db91930d7222e48cac10b1bed464e34685eb0d2e46346d6c51b10061e1429682dd0aca0bc437047938d1a17ac3569173007a21ec4498611036e3ac437a82bd0a36217c42e8837109a20543c9854f0a9a0ba41b685650a520b5c6d651918d1a17ac37a518f807a00ec8c3832f231623d4456887d11f617ac3468611065207ec0cc86a90c2e45fc8c6c86710ca1c428c5c06700ea005c0e1803d11b2275448b88a713ce46261948199036e3ac28b9c52122e5461e158820d0489461635a8dc8a3071acc8c0c10b109a1e4c175517f8a36200c3b7852d045645f62b282850c8d45ee7608df705ce3ac28bcc8370ee145de76d8dc505ae3d22827c4b708a120868278820a2eb08047db51738b121adc44a5171850a09628b4c1991db5459630b84230c9544c621884c8a1ef1bd482790f6907700ec00a8013028e0542397c72f0f3d209601f867913a2146c41285650b12278c41d85d70b9a1a448b291670552406c44f8a050bde0664354860d0a5a200c433879f101e45a42a681ad04f520ee412858913c6159401f867913a220ec30c9167113e0aa480d8a050332183435485ef0a361a44296880310ce1e7c40791690a9a06b413d81f90426250415f8323061120ee412858913c6159401f867913a2146c06f88d30c1e44c448886b1036e1534407881110ce216c401883b0b12278c48886b10aca00fc33c89d10a3600ec00a8017007a1a4415e852d0cc617bc217889f0562091434b8455041a1b448b7c2cb0d0545b61008308a2d70ac41255169865a24444a0880983fa0c8c82b478b85ba202441b878aa2cf00ec01e82a3041209128b2c8d3226220942c489e30c1e159401f867913a2146c34889110d6206dc2a6880f10ce200c29685ed12ed45860db8eb6a26300fc33c89d10332227c1589130a2a3153489a8308a26300f401d824aa25b174c3255123a0961e92806d00d0cc5419e30786b1036e419c12e5119839e319a6e5d15100c9372630a87189b5b00fc6d68dc90a92372a412c6971049425e433879f061141b630b84230c8932f630b8646912b184c2ae482581be209450286b50c2a1b8432383370e31209630b86450816108c4dd88250ce61a7c35b89e30c1a1c2443288670ff200fc22a8457091a134427b48258c2e191420584230dbe12a44cd848d12ee26ec3f5c3b70862134c26387eb10ce1fe427b48238c320aa432346798a3e1a542c9853c81bf037c01d803d112a448c2ed88230c86091432185890a361bb437788250bda19e4502894113c6227c1db81fd0c1a170441388370fe2108c1db89bb1953134c8774c0d8952120233cc03f0dda19e4333868d08ae115426884a9181a229c4498887076e1aa47e990f0981b00ec01e8c0c98bf20dc4044c0d98f2317c1128c0c904b25f44b2891b12ee220c354860d064e20942118956904b135484b482381be00fc44a85890aca448c37686790bb2173c37786670c96208c158845709a220944be89651236220c354860d064a425a412c03b007e209264fc4b708a9209665a8c9f079e3032411c2850a3628144a089e312ee1aa430682b1055217b41db889f11a607f42e088251046213442d88130eee31ac12d836d20d931ae306854a989f211439a8064984b1074457d11900c9037e333866f226222542cf85cf115e192c891912d01be1624293867b0cee176c31386c3196a313c0668cbd0dba0adc04284b30266309401a916119520e3415882a9035631ac80f8190a2c7201c426885ca2c3309401a80cd070e00b41a98c9f07260aa4635cc33008a322c09481c518d60b9c0e99044997b32d4333866f01be313c06686c3197a0e6409584f5083a1f3c3f1c8450fc6128a8afc1310109037e89280df0dc51d564298754a2bb130404240df826a037a8adc85b1076198a457c8952262109c3378667115e1b8c321915b20251cde39b8064a2b732f463c86790cde176c2e7804d0096013c0288c33182a31ac13e8ca9090e094c22f88baa2b31f848abc8550e9540d626b8b888e7b1cf481a829c946b0c9451a5155864a28fa8a9c065014a45468948732a29f1f8c422914d8ec205ca457c4270dba190c2cf84bd115e02128a5c4d709aa2562457c5cf0096176c027827d009a322c63c8c33182a31ac1738253115d45260998110a28f0e1c20451458982450e2158084a28321343c9513f8d2244f6426883d0cc51e1e42d8786a27721143f1474790a61d1a89bc6a90c1a44dc24351398d521834201913786da1c44842854aa26b43ec3d247d98d5e118c3ec854aa25b17642e78934a253215439e5125826e037e06f8084926b012c0288402912b448c89886770cde173c33386470c8a1b8489281f101c6225449a8085206e01442ae912913c9225644a8935807a00fc6648c5f0a52327a44ac0e30cce19bc37081f1224a19dc2e786ef010a40dc00f80510aba0ac419b912d225224d444a8199064a3b32894ccc918d615246545123a26219dc33785cf0cce44a489185930c8e191429e86e10a7e07c4071803f010a007c896c1f10562068a891d1310b9e44b489181f10b3e191a898c66f0b9e199c2ce8645075a1b7a891d12d2252448c89886ef19260adc89b5123a25a44a42ed85cf0dde)) (q (ReplayFast.packedGroup 6 0x3cc41c38027005602e408b8d550186467a8d1ce0d051e0a3412991a30c5a15bc8228f5aa3473e847b28d81208a02e41c68027070e3e62745c0791d1642ac09781170056008c1c380b923463a3472d815f1aa9468e706902f234a18b47c88d770a92094c564519b8e96072408a808501763a2c5488b1f120e242c8cd8f3d0ade15c48cfcf25233e383a8cdc1151d16242c4838b1f01760a348cd862d0ade3d6c71a919f823e41128cdc1151216241c05d8fa11eca390408f9045081e2bda745ce8b233e46ca745ce0d233e21667b282e71c811d2e0e4874b00f221648cd813702663a34707816102ba35548d18e5a90b301e48da8e0d234e2164855812f1d16045a8d3c56d0c5a2a3465a8cb304a635dc47cc0b90132026c2ef485980f217947b28e4111f2123409b8ead1bc22164546825302ba36048d18e7a90b31a1c35186cb1092216c42c82d30de923e603c88f90516094c6c091a70172288404c808f048d23e67d48e41150e469c2488161151205fc817474b839246d408a8085017646b47798f3d1e4a383c023857d0af615b408f88f916020194084873310aa1d2c07f8db0a35b46d470691ad0ada18b45468253237235da8d6c115236e2a348d68b00a36f46dc8ddc2531b0246e60698348a36f1a8c08a8687236e123426186cb108e219c4328faf20e2139c54a51b7950e39048d38fa902c212448178181151146d68ce919f022a04cc8cd862d1eb61b247cd519fa33e46c67798f2505ce383a8cfce0d0c5a3d6c1738e34a33b3c6c7b282e71c8242ac08a812f022e01e4745d1b71d59354e0e485a9233a01e46a98beb15a22c948d881b7215604bc08b8023017239667298e8302be352a6a9cd5315aa2ca45f781b71de6383678d862d1e25354e03c919f233604dc09991b5164215b47068e8b02ba058472c8d532347025c05c519fa33e2a4c590856d1e36094c8dc8b210ada2c1c8d381370691467e8cf8bb10216468c8dcc12f0691468e1a4817f026e468a8cfc0790ada467c855812f022e40bc8dbc023017246966c0815f1cf546760e485a9022a02148d891a5233a46d4590856d1e7946d68d9856d1762042c70751b39de23c8c1738e0ca3632fac5688b25235e2ed28d2c115234a2b545dc8b2917de46be0db810b1c0d469608a91a515262c84583856d1e3646b612991a72357130c8d4c1810691469e7208fa91b02117c7d783f91f3146968cf8bb102160d240c084c323472f348d0c4911c71467e2b68f1b036e2af40858e40a33b2b545dc8b2917de37f608581b71bf9466e79e8f350d923c921abc407080a0d5c1c35199870e148c1ac8682a32f1a0c07e80a0a32b175c10b82150d06464e21f8441005d463e74b8f6f09ea3dc2050c5d70baa0284840518d82b6055404880aea31718342a6517f8cd219c436f517d8096013c13e5049a092097a8b0c69522bb164c36f51518bde066411550f98d72185c290858921f1451e02884828e23183c3548710a24314942eb81a70489447e34b91208edf0acc3b750eb9ade094c7864ffb8d2a3fec29e509f8d72121433586e29f731ae434b84a90dc5391e308860d159537c601383bf228d327e21c84548dd31a5c64f46e78dce19943744da78a32361625f915c9a7f04cc09886e2926701b400f81a690e7391c6f881631a7d209634b84bb0dbd1dbe30b911e8633185c2ce84210c890b8e06f807500ce209417188230b120c643b780df00ea019c17188230b120c6480d8825007e19e443985f3126624bc4e389d503fa1a3c6d3493380ea208c2c4806706321a342f988230b12159430c901b1b0a1a3428d85f3126625240cc852d213a3ed44014da78c1a43da6c2c1fd03320afc84b917e90e70b8c411858922ce209401f86791126223c2f5868f2036229c84f86f486330aa430c8213065a09ec7dc8318907b147430786b110e51e4e449887d10f6220428e860f0d6206dc10091508e5f43ac42c42e380ce01d400b88250f261dbc17181c322e600fc33c872f107a230449789c703f645d428e81b70d62183c3d288370ef6205430b825922fa153241ec8250f261dbc171872f0be60af4347806700ea005c0e19173007e146c6c288b1118a07f418486b10f3e1e8c433884d10ae20f48c54d85904a1e4c3b782e30e5e066400b85f30d1e019c03a81c303f636148ba879f10ce185c8bf4d85833245cc01e9161126521ce0db854c8edf00ec01e916b064a0ca444042e38f261cbc2f9803f0cf200c4361868f11be23d443988ad04020afc8ba851b03321e7c43388030ede1e14296852f04560b7417181df072e0a2409290449a3f00fc827472f8f2600ec01e916b0d1e00fc33c887b1102223c8ba85eb0e5d1e4e0338075002e070c8b9803d0076461c01f86790f26361468f8329007a21ec44981b71d660b646d54d1f80ce01d400b81c31b4e019c03a80170386347c4608d95138d462e37d866309a210bc34b84569b4f21ec4498d95836e3c0a6c2c03d0076461c47a887d1a3f066401e8ee08f27019c03a801700e6070c8b9803d0076461c01f8679002a04448c787930652004c0388067017200f443d8893036e3adc16882d91b4e347c6c2833902c236523c9c03f0cf201d400b8067007a00ec8c381c322e60cbc8c587931182223c5ee86110d5a26268c688568f2700fc33c8075002e019c039803d0076) (q (ReplayFast.packedGroup 6 0x1c444368837102a219443388470d5e183c28e890311fe152c8c581b10a662c8c34386cb092a117c24887708a67172458e851d151e2c9c2e186af0c1e1c444368837102a44e4058918b036a06c42a583710ef6240c47f86c30a663c94707825b020a042410180110e4e1e7417e453391fe240c58e86af151e183c593871110da20dc40a851d0a960dbc8c581b10d8633242e485c32272209c432886710ae200c2f0824f0b821d2c03d91a901a2169457a85ff0a66136451486f90faf089c1118cf68e972404042859b162a1a342958e8b0de514f658e8b030d5e2c9408a853d0e961884593909d10d621343eb919b0aca1b9c246919f022a2c74581874b0c42466c5478b27213a21b441b877b0d86183c48188ff072215246ff8f251c1e09740f08105208937fe08a8b1d16061d2c310919b0a920e44361890311fe077c6ff807b039246bc7804dff822a2c74581874b0c42466c0ef854907220db45478b27213a21b441b877b0d8617443078901010a37fc05884010aca1b9c2758505069137fe547825f03f628a42e9890311fe37fc81d80cf1e25466e5478b27213a21b441b88150d861abc307851d120623fc2a5918b06de06c48cd8f251c1e3cec08283fd1aaa41160599044a33723fc48186c3151e2c9c28e909d10da20dc40a86af231606c4307854b06de33244808253049e42b458a859b010a02ec6ffd1ad07fa357c8d58d2e8e97173458e8b030d5e2a3c307851d120623fc08a8b230d0e1884593909d10ca21b44338837108e20543a5854b0d961b348c5812d08be12440d887719c6a1dc4707474b963a2a3c593909d10d621343eb886510ce215c59189010e9637fc0e4919b010937fe5918b1d0ad22c542b28dff0add1d2e5918b1d0aca2c0c35781ad0a921d2c129919d0d92467a2b7c1f7034244ba29ecb1d16061abc547860f0a3a2c9448188ff022a14f42b786c310262c9c84e886d106e20548c5854b03620dbc8db8f251e6631e47078c77020a411405d80c311f235528dbc11511fe240c58186c3151e2c9c28e86af213a21b441b8815231606c4307854b06de3324480824f215a2c542cd8085235213b405d84eb235b38fc8d58f62a35346a4585512f97ba28a2856d09d10da20dc413886510ce200c28e85eb0d1a14ac85085c11d170f1c57a4cc99f423d9479e91ad1c81204e58181150dda1ad438b84e719922c2c70784d51e6e204c0b081631d1a052c72d481389aa1bb435a881299931bb435a8717163a1abc547860f0a3a139c585843109aa3324129854d1022216c3f690ad098e058c1d98e071862177c0c681ca99931bb435a871709ce2c2c26a88138e320cbc5728141215a216c3ab912f02cd15be29e8b1d16061abc547860f0a3a2c944808115164615bc343807b039a33242d0851f236e3a2c2a6880f1026219c426884710d61b2c84e8491164e3bec58551b7963a14745478b03120623fc08a8f3318f2383c47c81051aaa0d5c05991b509da3bec6128b271e620fc489c51b596462c0c2618b0b09223cd2745cb23163a2c0c3578a8f0c1e147408a82531d1646cc593871110ca21b44338837108e2054365845f0a9546ce5918b030dda3bec47c84c3161612446bc4cc98d5e183c28e8cc9198e3cf472088f91b02094c78d854d0396203c0168867070e211c7cc845f0d953bee37684e70e2e0d5c33888f88a7b2c9429e85651df546c68638af4a35f3c4c70391ad819e46ae08290449df72a3c58e8d53164e3be657a90c70e211c8639080108ee3033c612453d8ee215945818b1d1202240c47f8115164615bc2b48575162a147c77d853d0d3a3be277dcb1d0ad22c5428f8efb0d9237fc78a4efb8a3e3c046ffc69d212914f628f84c30d3a13b429e90951bfe0d9c7898e07023e0e1c0678c251e1d3be684a874a9bff147c34e853d212a0d9c77d8dff070e033c0828c251df11dc63b891a78aca1b9c2468b1d0a922c0c3578a8f1aa62c9c388886b109a1f5c8cfc43108c5354e35a879f8d2e1b823b8cb1d151e06d42a481d5035a1594307851d164a2c0c480890311fe0454591856f0e9615a42b9807b03ee094c1278b150326068451483290be60a247458d5317ba047c084885f10ae019441b88670e621dc4413879f10ca214c11885c122ea4274390808b15ca2c9c008832f06960e1c7bd4e8b9a5e30c461988f89bfb467c06580cf1d45354e6af8f550e6b02e401383868adf16a46a9856f0392045404287351bfa3a2c79e4dfd97d22c8c5678dfd17653a2e08a81c90b5246c43a5cb1d0ad22c5428f8ef30a923a2c7984735822a072439a8be916462b3c8d78bb28e6b241c0ef80bb022a07243a588ff12062c745818a8f0ae6468c7038f131e02041436480651e2a1cd4261884509da1f3c20e51a3963a15cc58181df01761524129919d0d92468c8cf8129020a37d28cfc90311fe019439a88450efe467a8d1c0d31af2130c2828356a33f0a741a38bdd0652215c433879f10ca45d484e8ae5065e2c9a8cecd5f1eaa0fe47b1474b920e04540e4919b233a1d2c17a8e18a33b06dc1298bad021646e4697519b9e021b248d58f149d171a741c383530a79241e0e485a9120e2a3c8dd8f1a984b0e346124907839216a48ce474b82162ae22b7c1c90e96466c03c81191d162a4458f89071216468c79e856f0ae207247798f330a92) (ReplayFast.packedGroup 6 0xfc482f802d0ccd4326591836d0a923c0436484e7098641ba859d01f163a413478c86650a923ffc82f8f96a1572c8c5818faf1c8242ac22f8fa909ce130a855cb1d16061abc2a590fb09ce213c585909589221b2a77dcb03022a39040828fa11df6117c27684c31f51423610083109df72c2c48288ff184a188405d8efaa1171a1c80f8b1d16061abc08a8a8f0c1e1474593871110da21ac429904b21f6201c77c90730ad2152458a908b07ee0e1c1f8905f005a199c2ff85e114522bd48508fc707860f1c7c346678a3e3ffc2a0866703d6177c11981a2a1172a3c7bd8e33092a0cec6b9907582c23a82839c6af0a961b2c22f8e40a05b07cc2d44ef9951e3e0c71f8495067635fc0b08eaa86e31ad4826436f86ae2c7458186af151e183c28e890511fe240c4808ef90d6a41343108d5309ce15940f985a51616021434a843109aa02ec06a86e3091a1f641b6836f06e2100c1d990f115ea1fc43f787f30be243ec88387390a9a437410181ff036237c2429c2851e1a214c703833b02c23a0a77cca8f164e3be458e4dad816636b2200c5d1080112561428905120202c406a825b010a07ec1558a2886af241424a902d208e2c8c5818b1d151e183c28e83570bc217f430085a1162a2bd4514856903f641147d74357920a1254816904716462c0c58e83570aca15a458a86991ffe19e429f90250892417c833906f09ce1244585506f9e2a15247c950679ec61b247d3505f86a60e1a1abc905092a40b4310904716461bac5818a8f06ae139c8da8b0b0986124465d8fa90b5201ec0f491b304a63c521abcfaf06ae330c2d4807b11f1411e35a9046a09b188438b504796062c74547860f0a3a3fa42e185e10c021c5c57a8a2903f641162738b0b08620edc269908aa07b095441a502d920a125458e8a8f164e1c4443690159ff63fa27fec56916293fee58e860f0a3a17843008af5145207ec7dbc3b7106937c608281091b5b1c843944c6b8d2236b2612c04918491dc60fe877091f3012c47c48678a3e448242dc01b1be11f6628e87d890ab10a48a2477585161dd2429c6112099213628f8ffa9097147483348458dda4352421c5e520e9210628e918a907f147463548398bf645aa41bc5fb230d20b6027908c903b182c82f481b867240b2295c51b0a55152e28e854a833700dc0cd436380720d8a1b0c03906c10d9601c8364814b00cc05240a78066029a054c03301510436022810c816b010c05a41bb808e06ea0dcc047037103fe01a80fe86eb01241ba437380920dca1bbc04906ed153628e854c900b216c402473b90ce1cea407c867101d1e3e433878e8e4b20b439247b9905a1ee23b5c82d0ed51d064168740900320b440e4781905a1e023e8c82d0fa11f0641687c08f6f211440d47b3908a1eda3b4c8450ed11d36422874c8f2f1ecc3cb478d8f661e323b9c7b30ee51d6e3d9875a8fb720043ed47cb90021f2a3acc8010eb120d641b90d0903f20dc41a4807909a212a3c4c84d0f111eee42688068f631ec43dd47e98f621fa23e9c7b10fa51f163d887c48fef1fdc40f47af8fee1eba3c1c7f70f051d963fb87648e47215439147b590aa1ed2390c8530e411d9e42987668cc7210c331482b9082198a414c83f0cc51cee41c86628b8320ac2e0473990521702032c73b00c91cce39c80648e631ccc03247298e620192008c72900211c9639280108e471c8c00847ed82820c2c330830d0b7e196c2dc870910d2216c3f684ce8a5b146c296452f8a3614ba3b7c5fb0edd3a2e02691489bff1bb48c24dc98dda372244ac5211129037e37580de99931bb485946ff8dd61bfa499c6ed219d241e37690c890cb013c837426b83ca09aa413c04f208d20863758ffc902b147c84a479d809a42aa3bdc1e320791c7e37690148387013c0e141c5809e07120e3c04f038d072e02781ca870f01441c3471b8dda1c6a38cc6ed0e311c76376871c8e2f1bb438b47038dda1c7a0e4c04f0391069601e81a486431bbc19041918a4a06421adc52306b5158e2908562822701340894117809a045a08ac04d022902e602580b8815f00ec0574111809a044229fc51f0a7d150e28f85428ac314842b0455f8a42157a2aec5210ab9156e290855a834700f40d141ab807a06aa0d3c03d034d06a601e81a886d700fc1b5431b8dde0c6a18ec6ef06390c7e377831e8a83147c2a045458a3e151237ec6eb0e0519e637586fc8a9f00f4499453d8bee19e2299c5fb22cd12565928b1d151e14f42e185c90bc2125429985651aa62c8c2b48b150bfe2bd451481fb16461a1c5478b1d0c1e153c2738b0b09b20edc41086f28a9f2c8c547811506ae0ffc1c38027005a02e40e58f1923463cea299c4950ef614cc59185c90b862a3c581854f09862c2c2488fa70e963dfa299c07b0a6616a479e477b8b8e170c5478b030d6a1c5c38c874b89ce2c2c26a874b145207ec3b8832f15c91dc619387268e9713542f085ff162a2bd43468735876e1bcc82890f08e4f050480b8fb68a9f139c1ab873507fd14ce03d8906892b17842e18b1d16061abc28e8a8f12020454593871110ca219c42b84950aca14cc0d691a716461a1c2b486f3162a17fc2b78af5145202147e391a307863cca299c86d106e20543bd85e10b92170c357860f0a3a153c1b684030162097c2df907315e9125658e8a8f164e)))) (q (q (ReplayFast.packedGroup 6 0x7d42d251af811a46bc59391b5098213aa8dacb1d213a21ac40386a905e22c8c8d98b15203f46c480f51b38d1215a43664693841a0c7a260c6b9163a427417f91b1164a1a4c38084c0a35f46bc274919ca35f2c2c2748b0323361ad4310871908622c7435785af89aa0cbc572868f064a0afc2d751a784fe0a0410881c6a0cf441c3f74ffb8f061cca481c1d5189d23fe8cf84ca898312a42d286de811b3fec046811900f201fc58e88ff12063d8c2608b230b523ebc83381e10ae604dc0998eab1c7e05740b08e791afe3e0c04b80b904da093479d80cb21931ccc3c1829a89832c7404690c91ff601fc26083710dce2c9c2d29073a29242727fdd0c9011a01fc58e84e709c62c9c581860d213a21b443590fb100e469c59185a90d8246b459286eb1ff62c548398569022e331c07a80f70d361a0a8d6c4e723572c9c8d4d1b12139469e8648b1d09ce2c9c84e808d00fe130437391490b49468e716845f1efd467e82886faa25f084c7ed50c9811a2c2c864912f233a01fc58e8371164e4274434872b097a1b9c2d2870123162c92897d0c9225e46765818b23215a466e4108b24a25f432489784eaa3172bd48c3c68f208944be04686b5223d434608687550e5143265858b1d011a01fc0da8b230b52119c593909d23622c943808af5162a134c2b484e11f59411e34e8ffe836b1ae403f84b30dce06d4371408d963a023482390c921a22c9c8c381151606405471f909d086244bc22f84b71f4d461e046904721923ee48688b27163a459e84e8f9322933fec8d88b24a1a343448a490159f26405457a50c9a08e2c748b38b270c1a4274436886b21f6201c8648115160645ac8c28b251ff641ce5918b1d162a1684344856920e546168568b22a2d7204c84e516789ce411a8a4c6230d6a1c5a8a2c4b70dcd44be357886d225e21aa89cc2a7054a0212897d0fb220e20fc2318565091a1b9a864c4e3208f023458e8b0b208e44bc5918df11f264344593909d10d21cac38090c9164944be8238b0b163a0dc4593909d10d2421c7dc8b0322432bd486ac4d3076e43c2868c623120d433e269856ea1670cc4845c6230e39411e0469047211642ca864c687208a2bd2859c4c316062c2c591849109d60cc47bf50ad9df62bd2845d04721160232855c2bf0621422e80d84eaa08f2c2c58e84e9164e4274434908723622c9457a84d3076e43bc85a8ae4a08b13643ccc5f10de5042635e871e811b2a3c58e8109011a2bd43cc8f93202a37f45938711218e407e3808b24a02b2c8c5818efb1ffb2c947fdc5fd0b453e4e5918b1d162a16842b48fae9df71a1c39ac5f109ae1cd277cd0510de51e66307851d09ce2c9c388886d218e2c941db85a30bc2180441a81fb145102363cc808c9bfb18844834df196162c8c58184c309223e9a612c15f09f5214e23584c282132a3c58e8109092a2c9c388881395ea431c26fc4df16491f6626d8ff282132c743ec81088f3310b407080e3069104261b88a8f164e1c44436904b1ec61b0c3078fb9022a2c0c71f810502123be479d81dd05fa1e648ab80ff1bbd1f663ec8b251f72411c27547d99f7213ac581808d07d62a3c48289010d6a354c38c85650e96204c07181f30109199e21884d70adf0edc26344958d6a05a631084e70e2d0236046816908cf1af4274904c876b07cc2d24357855e0aac04241b181e604420b4ca8f164e023458e871110da0d5c0b4901f205a06c480a8b2483632c8c5478b270e2221ac403886d21f61a1c0d88467164e138c1da4467951e2c9c388886d2096183c77c90671e3211c42a48f9683632c9c3548a8f0c1e23fc7b28fa10a9a152c7c286cb03620cec0968ead019a13d4612416986ae2c8c5478b27163a1c44434872b10da317c0b485e11ff62c9434390a108ce17fc897446796462c742d08b150ad214ac7d083cd15e905a60b48fe9164905a61ab8b23164e2c7434383b5163a0d5c5918a8f164e1aa4388886d21f621ac40388690e5602340b48467162a12542b9857517ba15bc27190668adf1a1c47f8903091a1b3c17d84e31e763e7c067856b8e661e0c14e44958d0e183c48289011eca3e842a6854b0d963cf40ee838d035a04b41298dfd0ade3604069808488cf1aa43078569215a15341278f3c82d32c8c3438b1d0e2221bc3ac886b100e21b487d86a90c1e15942a6854b0d960db42468169076b2c2c57a85f109b242820b4c4e309063cec28b810104a605b40b4436f89061204220811086af3ee404641b58d2a1692046cb1d151e183c08a835706de2c940469047164640b40da85fd162a1a242b490aa836b0d5c1b78b25011a411c8168b23203e2c0c08a8b1d151e183c3338f1b1eca42ac0d886530d8e3bec3ec408d86ae0dbc592901f163a2c0c08a8a8f0c1e2c9c388886d10d643ec403808d164640b47fd8fe70d0a1a647fe9072811b2a3c593871110d6441c436904b050a2c0c35781150c1e147447f89030d26214c7f381b50362170c2e485e10bfa180458a8af5145207ec7e3849504b602341da80b3080644e41b685650ad61b9c6f8848d08cd0dbe1ab836f205a2c8c3438b03022a2c74547860f0a3a422c8558569162a199c2e185e10bfe28a457a81fb208a1c741978f77064e2b92333cb1d164615a458a902d203e42cc864902d16462c0c31084e71616130c2488f93070e) (ReplayFast.packedGroup 6 0x43f4174523d8a3a1ac489e523ba15e1c3291cc6a7021610c42489067a0ce435291bc217063948d60ae82eaa46715942ae523188622dda833d06708c948be160922d82820c442df90eea45716c42d982c102820c443d490eea45307f41939056a44f201c367520b82820b04905522584120a7c1235223822e1e7407a831aa44304042468486a42b197441a521385e23ee2902c2c121d147de909910909a2023490e91f7242a48145cd8bd317d62fcc56883b70d621c7c87786bd0fde2ed4883810b09224372902c14109a21dc4902871f0d7a0234737814b0f3a0d14716829f0216295a902cac1159e2abc34383b7208a414487751f9876e183c41a51f7a40a47e45b391f715a147e68fc8b3516ca2a8438f8efb0d7a2d0a8fcd1f723f14816126920523f22d9a902d221166a48145b25221849a47e68fc84e90c421c6442286750ce617741068215042e0c6c0a58143068a0d0c0f882b900fa01c4034807901c60354261802f08060d4c22a521f836e3c3290ec6b52437188438c521389a20cc4197808d24262b4490a8b66a4270cc404692130282485455785f1076e48661929018a42f1a1c82252158282080482a910b0f4e10c43f990ef076e13a45bb5213865e2cd4902921316c9481677d9204a4270cbc59a8713011a1a5c2748b432423042c35986670fde450488390dd091a1b8c178920f857a0baa906c10b21b9482e88584c90b7a20aa904c5dd048d481e08586b321b948162748b42a4070b041855201a02e0c2a8ffc133022947f62188201221547ee0f381c8a3f31994336905d0e3147de3118213108947d603e836aa3e71a748f8c39f06d547be22984510d3a0daa8f6c4a523d710e422951e9a0a2132a8f3c2151fb5479609e91e382fa05528f0c0790859477e0978110a3b30cc438151b18bfe15128c2c20d1fb545ae27c84f70d9e1b2c0b7817107360784457c8af083544863f9886f0e193ff63508687102537c65398385090d2bd6434872b0de52a3e2f5868d0de51f6610a8273842e3802046c7d91ffa023413987d90cd6199454791b116060e146f847d9951e1f64046827315ea2a3c8c28b0320571afc1c284391be312942404b27826a02122b0c6b70ac12bd604686b7151e45ac1398905120212dc6f886e2951f09cc0468717164e2bd45474b0b870a0ffa57ac697164640ac7fe4a8f961602341398717164e2a3c591902b164a2bd426984e11f552a3e046827316161c5c5938a8f16061aac890870c9313135434788128e2f1aec30d871684e709cc4c484e316063ff48d8c6850e6a2bd24c4c27313123ff634d8b2493132c2c04682730d2e2c8c4c4902b164d262634286650c3a13a458184310d4a124426a8ffd0faa21248ec474b865a44ba139c27309c62c0c3a591850fb31f6459248139fa6131c2d885b713121bca3a5c27309ce2c9c2718b030d56204c38642739616023430e8521120a24043a58b2709d60e1435f84390ab6158c0f48a8f164640ac59286eb0d0609cc24384a70e0216aa139c1e9031e070c37580f52146044404080790b5610b42fe840304e6177a815c6a123621c32547c439011a1afc1c291db09523ee4377848715ca04c40a0811101e630fa3a5d19b09d22c0c218910909aa40ac8c284e91606442435d86ed0c3a148480d8a8f0e96177c1f8855b15ea161439a868d162940ae482890103f2477c57281410ee2132451487f5041e082c8818e011fc60aec81551df8626085410b8e01205547763fd87f90e563ed47e851d9a3b21b2a8edc6b70a420e1421c8fb9095216ba8ecc4630aca0db42ad45618b0a15828e8cf5508be38622b0c55b0ac2170c30f881523a2070a8ebd0690de947560c581a2a3a71adc2c286df0dc2123417f846306da156c2b085c3104e47460c3853ea39f057423251cd8dea43d418551cb8c361aec1d183b10ab5472630d86bb0ac6156c8e3c1e90b5546be0bd8518a2d712fc2c786dea2cf057471650ad83ae432280fc111090d3ff639586f30bd61a7458a4f9383d2070a58ec8610de516be341848701ea46d2046d01f0b5e2c740468b0322ce2c8c7c990ad1ff9459e1b8916a811b407c2d7808d163a37f48e39167164d467684384c6a03f16bc58e91af203e42745938dfd2339407e80f8f92a35f2c2c2d7808d163a0dc48e38b27235e2c0a8e3c0810d7212c48e2c37b06dd46b61b087b100c919e62fe86990cf116be2d7919aa3171a2429545af8b5e46b458e45afa31616bc8ce51c191f2100a8d5c80f108d462e58e84e9235516be5858b1d23822c0c35785af164e4274434872b231516be58586b50c421c6421885ae9d433a94750845f1be9470e39587d4a38346fc046484d8b3221328dfc6b909621a5c21c882523670eac22a51a9857e1c248a4d15b10d120ae3f9882aa0e7025c05c50158d2e12ec37144df8e562122046cb1d09be02348a48f93202a37f48398b2689bf02348d98b2709be46a458e51bda36e1b7a8ddc0f3236b04c408851b3a2920dc26f8d013237213062128516811b45240468b0b09822c8c8da8b271bfa2c0c6f8849102723e9a260cb0b22922c742608b0306e22c9c8d7d09d224321a4843912089834524046837109822c9a8a4c08d05e22c748d791bb16461a8c2738b27213a21ac40391b322922c528ddd1af163a139c8b5d16b164d46e60c09012a36f)) (q (ReplayFast.packedGroup 6 0x79c18152e5818a00cc02280e90e6d18de31e86370bbd4b8e031805f00b6453e8a7849ca5c30eac29852df8bee169a203c34d06c110062008406a5bb186c38152db8e661e0c14b52d989ea3e9a96bc3610e8b1ec43a252d58b524b4e03f84c2a5a3110c34152cf81c610b2966c079098541be8378fa8a59719943398452a5931ec43a952c7826e130a962c62d1f5d41f62f2907ca5870e4462752c18b92177412152bf89861a5c35b8682a57b11142268682905343ec41445318a620daa94dc0d125354aee29c836aa57303e434152b781d203fa95ac18b034d4ace29b81a6a56311c408952af80f6109c2d252ad8dba0c0a955c74101fd4aa607580fea54f03dc08b52a5a2ae03fa3a8c7650ea14a8e2ff85df046e14fa05ac08701694a86385929f9fd60c2294ec1eb034d41f683e86f2a503428c940523b89aa48ea871c03f21c54a6e04780aea533201c36652978d4a12442315295873232ba949c6750d021212948c20104b5417e1cf905ea51f201c435528d84720692945c68d21414a263878ff909f54a1e336831ea50b04bc08a52839ed20ce47a452818c3a177a69ec1631a7949fe3c482dea4fb0af491e527b8d0e1bda93cc32f06360c7433a85d30e311d063a0874ea4e3438493852778d421c3293ac13d063d49ce43787fea4e31f94250526f8d561c32936c0f3022549ae32c85b7098d49a6437886124cf1c3c38685ad24cb1944379526382160baa930c6a11bf916be27085ae8cb71fd43f9910310de196a92fc6011fcd416e308905aa4bb187435f83850ab5496e1d885aaa4b30664348852ca4af16fc188465b8e1e1c342dc865b062149561929174a4a7184438752518d4644f2925c2011fc5491e10087f522063f8a8edc5b30df547661048246a3a708242ef519582820c3a879c19905b942c635a8bed896e1b7a5f1c61b0ac516be268808d17c62fb45b382c1028216bc5fb905d099616fc2db8fe31fd6404282ec2c123b516be5f18bed16ce050404685af20ba0cc48ec8e6b0d7a1e748588bb4a0bb2d9c0a084d115a241543d38b9b0fe643ca5f6c4dd011a2f8c2d7905d17ee1ab42688bd317da2fcc386886b10d245048438b9b076e132c8ca84c697db023482e8bf70d5a27c44f682bd0d2e2fb45cd8bb521aa10c43f787f32432441c437869120222f8430691d317d54906310871ca46b06dc8745231a146177a7efc7970cc537f67ef86f297c702345f18dfd0d5a134491d870d0282431c59a4dfd811a2f8c35685af09a213746fe923b0e1a21ac863914117323ff48cac661232a0bd47b151959f060bc419c92351d5537f604686ad1bfa1c34863896912d62fb491889889bfb02344d689af17060af43478bed174a10c490c866697db1a5c37784390d723ee425484850602044407982c9232a0c7a5f1c4d1011a37f45f18b6905820504192920097c713745f14b0b8c3a2c2a5f1cdfd17c62fd42d784d1011a2f545ce8efb176e491c7c14be389ba1a5c6fe868f011a0af45ea8b9d24822edc35984310cce1fbc8838bed227a474c28d8be2a483490492545618d2a1582915c5bb098d48362b2883ca33f06dc7024dfd8b5e023492883710e2e42cc9158dfd09a2467c21884dd2419467e5a1919f064a050480b52518b5e4176197871b0e3a19d482e51d98c464762927c5f30de548ae35886a717d1483690684d1249e1fd4881919f2456050482a920b0d0e2b3a915cb4f09222d92906c4d1241a493c32984311686467c915910310c61bca927c4d1098e13241db8141166948363f787f5220e440c906919ea49b1adc2b145af89ba16ba924c69523a549161ae83da97db2fb48fbc2bd0d1e48f28cfcb4315723f4e0a090549be317c48cf4a499fa6420a2d7d1f709d613440468a4917a62fdc35685af17e61ffc43588692282201c8438fd9245e2d9c21c8b9b076e132c263813d0ca619848628ad11f9229e4106831f0cea0bd436782eb05d2123408081b71be116be0468bf709a22e6c1db85af16ce0b0487791db8fea1fcc881886f1fc616e480845af97ee1bbc254869708721ae47dc91bf0dbe476c2b285af17d529268fb808d149249222d7d1b70a3a44dc28f847b0b5d486635687ef0fe644f443785b52021292690c91f709d61344046924d248a1ab43ff923b10d2431c09e81410e562e6459a86871f9e1bcc2f98a48a48b13445fa8687173a0edc822885d10ae450440390b9099643bc263813d16d219848629244a49b48648fb84eb011a1ae421c86971f7212a436f85652496326c64b8c990ffe476c2d790c7172611ec89b524b9f7212a44f989f5237e404c0bc8345055e038c53d8329231d48668fb84eb09a2023490c924997aa2e0c910d0c70ffd486621c808d2432491c35687ff247621ac43490c7027a05048a088070e5625a44b58b99166a1a1c7fe86f30cc217ac2f98b8d1492083418f867505920b1c85182f520d61b3c17583f72441491e5fa8b9d0d0e0edc822885d10ae450440390b921de131c5b48661065a491656982f50d4e1b341748565035a06dc5f6861d24871afc2ae5219811a1a5c25486b90dbe159490c86ad24761ffc0a0886d218e2cd487d86ef065a476c557883d172548665ce85f1076e49045b48141243149060468fb9057a1a5c35c84a90dbe159417886ef065a476c5698a73247f1ac40db883d21fb) (q (ReplayFast.packedGroup 6 0x18ca9fdc66b0ce61b8a9fcc1ed04814b362fc85a2850301f496642798502174c13c53f78c16096a9fac51d0c0e424a9f9c4e7161d4fc6438870ea7df3fdc3ad887120214436154910ca7db179498353eb8d0e4d7a9f4c201200d4f9e339866b0dbd4ade08d92b6a7cb11ec08953e38bee14fa9f0c21b03514f7e3fb857ea5734e741c340fb81f64ae29eec3d127b7021c9ed4cff817a33fa9edc0bd014d4f6611b85dea7af00e41c990e0a7ab0e8c04253d3809245323e9c7d308314f160798150a5af0f3c96b93c4a5670ebc2ff863d0b55092e1d892b2848309042e5824aa7a3012439b5315829e114295dc3ab25750dce3de8372a56704dc9c952a5a55a069c95993148943128495287e0a79f14e42d352ad82724ab29e6c1c7104e156a9e5c555038d4f261a68372a78f068c81981a6a78b03241e780a6a787022405353c18d7a13a438d53bf871a0dca9dec1f501094eee1e792eea773164c2fb8646a76f1d7c0b953b5879a0d829d9c1ef20614ec60fa8348a75f0eb428684c2a587012496153ad802a007404253ab83160b2a9d4c013003602129d3c3d3014d0d561aa836aa74b1ae435b8386a74701241a691aca74307d42d3539f96fe135c5e2539d8c3a157204ac1232551024e04980950bbd4e6e2379396800b00d40b9875f0ec2455c627800501fd4dc60f193708e6f00d439b5399806a049c1cc87369fe7136c34d8ff2a72f04cc93653958872122a9c9c03b01b202129c1c3e307de177a3dfc38b069a0dcc1b087b50f7d0fee312938287e71a1c37a427187e60fec2ef426584ca09c42ef539180fe02042aa85a8a71f14dc821538d826611bc089538b81d6456609380ff22b2127223fc47508fd44660798e8a8f83009405c40f1887212a434b845480031f04870800106e503be07780f110561332807c0e3201d3f9e01c839521c130be22f8c2e900b14b4402881098fb025c8404c37987213d461b4c17982e314c63e82d91831304605f8c1098b718043348fe698a3314488c8c5aa71304ac0918c1ea70f175c2908525207740ec0e3538581a24e0e04780b8a6fb00f401d8248a53b02240524c558a3e149494e4c1798aa306c1688c1698ab0b4c16b8c5498a3076c0ea8c50980703140668c02a66b32bc27a8cb898e74cd43184c6198c231cc0e88c6698c3077c0ea8c60996f0e8c9be4cad995a13d465b5317983e13d460e4bc98bc64c5a5e0c51f0a4a4ac25dfcbc1177e15dc5e44bc18ad215b45e04c478a52311a9c0c0cb0ad54dfe1d885a68fef1fdc399537d8a42148c2358386a6f732ec65984f518994de61d3836aa6ef0ab40fa8646a6e70e9c98dc0dd08594be67fd8294a5cf410c13d52b183da069a400c2a30c8d1f963fa91030615156698d82428aa3182423bc6a10e15015602280551a5d01662a8849c80af170c2e5827e80ab30546098049008e35cc6a584770aaa15649bc80550dbe1b8423892f880ab304c60a80471a9601246b984770ab24de407b8055256235e202ad3730a4e011c6a592e71abe304c60a80491ae611dc2ac937901ee15546c0854700b2015c364857f10021f949bb805502254dce02393731a954de60238d4b0d2e1a749b9d2e72086357c9b98d44a06717fc7ff4477808e352c0248d73182a304c9bd81c70052063c9bc84772066044a9bcc0471a9640946a2869725ce4de2958c13325614dee0238d4b204a35140238d4b03ce4de66af937385ae348a02ac05500b204bc0998d431af24dcc2515377809235cc02a805908b611c42508d7888ff10f4089447788ee11fc3415033810201fc819537583ce071a9b9c0491ae613d46bb83e51afd4dc60c381a2a52f10c494b51e7858e479a9acc5631f26156a793c54503de3ffa76bc6b526b1343e6878ed7044a3c9a9b7c0d320e54db6320863b0bbd4dae21884cea44f489c4355369865e33229b3c64d067a1b9a9b2d013010a167c37353638562191a9b0c1ed03554d76355843126b937c633384d71be14d7e8eb8708a6bb1354409464fa222193632785c30c994d6e82884cca6b30cbc38c53578d4a135424893558de6137c3655353857a1acc39d5351870a49749a3848b0ac63a2c0f4802903854d3e0988114a69b203c42b534b90be207c317534980f204429a3c3850d7e12029a2c6ab0e114536627914ca68717fc123534188161594317533f8aee1b2a99ec2d10a594cee43588070d954c36986852ca673031c14a80a522521df299bc6cd266b201c41944af895e145a999c615120d4cc6947870aa65f139c38b532d8a560f543e5880aa65707bc0d55329857a1cea993c3ab06d54c963f988610df14c8e0a0810b1bd14c8632a86510ca61a148a0910705d61194178848d0dc54c7e30485e7082218ba98ec1fd06114c6e1428630a633061c0e153178c121a842bb93010e1509ce34092f104e60c7a984d30910d94c5629c8454a5334a6443553138aee14b4988d30d0d994c3e21c84c2a61b2014424530b8c12210c3845309903e18c285dc13d21754c1e34783250de94c1683c8708a60715247d65301a0f218ba97fca7317914bf621680d708114bee36b86d10d054be609886db0daa4bde08980f781ee03d434152f58052477a979c5a5249a16aa978c2c7042a0c7a977c38b069a03fc9648360a5db15240dd52eb833e4ba62ff853e8007000c05352e78262) (ReplayFast.packedGroup 6 0x215c89e90b92455476e7ec872b23b60c2289ad055226a20f2a94c619104609e40f491a6aa4f0ca49af55178bee545a57ac60915e95496812827aa0cb419412f552383d20722a90c1b70a9940362df85bb201a3f8aa5ac2c1028252d2a8fd131200340049a252a18c124d12869c2a921a51f463088201254110663e88418aa3b17e437e4c6f851631baa8dc141249652d43d194b9099d54664348fd9289946a615f8141296a133c2db85bb2351545e2c18646aa2b0ca4533551385620d12a88c5ff20851c963928762aa1f174c123550d8bee3ffaa85c5fb048d54262b49258a137183484d5049a0921c2aa1fc325287d541e2f18834aa0b17cca28550382aa056c0488146aa03079415c5477841251daa7fcf711ef21b247a454fd81ae41caa7dc6bd0d0553e60fe9472a9ef0e1435f94f58c3a4d62a79c38526b153c63068fc08e0719d438154ef90c21e62848c51d0c1e06dc84854ed8b06497232dc1410cb61322a75c6110e1553a67da8550a9cf3a9471c815d1ce5539630485e526bd50fea1f9174a8d31864a3454e3874a120a861c6ed0c46430aa70c5830c91537e1c19358a6530ccc89751d38d4e4ca22adc61b0ab5316e3008c5b23a553762058400a9b700fc01e8544a9b3159492e54d78f920f52a6ad29b02a1494628e9250a9a70a14123478d8f1a218aa68c40b0a21498e3599262a99f0e04a66c6b70ab50976023804304b9532e33686750dc9532602780510ac5527e303949ea98f0edc1ec54c5836e20722a6c6070ada1a8c2a654c38ada1a8c3664a9f9532497454f54b78a3a52da8b7c02b005a45ba9fad3f5105d53062df830ca97f18941ff4d099a120f3468354bd810201fc2d554bb83ce09e2a5cc5bb227952de357913c98e7178c2bb8c7328c148ce825881f04b218c40d692328abb186c35d855ca96b1fbc3fa913d220616f418854b38bfe52c60cf824288b3050422c54af8156055a38dc4e70e3552b601e803b048152ae0d6855ca9530f1431954a78bce178c5c754a58056051aa51c0fb028d3d5e7ab83cf1a15510e35f88949c3b036c0574d619c3a05846b04e179d22510c70b54a1836e46aaa4fc56d0c6152762bb8beea9371e4417554998a3a1ac40db849aa627178c98954978c1618c2a4ac58529271adc2ae4c6f8bd2182c0fd8c6f10691f4e3e98064a92315940c9853ea7bf0e6c9ef438380a20e0c017480f901e20ba8e0c5d30bae17748e0548fa07e3a2c24551ab8d46181c2b6854d23561b327eac8150a7e3f542a24f278a8a3c9c0d1548da68a10c48ce8868a917424c41754898562521e2fd864aa90b080416081b729070ba412c904b0f2952062b28630a8ff357c9a78d2ea8fb026418f547b82be358aa3cc2c1028210c48069202a8ef186415185fb0c8e090c2b2819328eb17ac346852ca3d30edc26b91e9151d51ce37a90f520ad51c62fd946f841a090aa36c57725334a642a853098c12178c2a88577261143f60db90fd28d715a441e509790ae16e484b5469841217ec2ef546782821c3c38685b90b6e196422c54658dea41a43ff546397ba41a492954618d2215dca2548ff876e135c47f5337a66e18c2a2fc57728b920162f18567100a513aa2ed44b251e1542a2dc32903f60a2c5ee9459a2a2515e3b98862a28710a48a154558bca1a3c35085510aee21b4435886918be201c395852d0d9a0b4437a54538d6206dc87e944ea8a34c1c87a9254a89f159c41e544d857e4c76191931ca8970bd435386cca54b07d4952400582460012077c43701dd4afe29092bea503148494051378a3a44da04fc5d9013d2bd62f28af4a3af17948eb51f3887247ca250c12709414e8e1c593a28003012400053878b8a4e1a951c51f254546660289198a00b1ab480253eb8d424faa972c11d25c94b561d892d4836b02040da48678b8a219a3bac60b0ee9511630d9444a893182480847b3873a1eca899c04d22654fe60f893f8a6ef17ec9bb5447824603fa203c38f080d4bb60ea92eca79f07bc9e7542983de50a2298c3af0a6150261d794088a770e9c29d53af826e4eba956c1f525594f2e0f493ca816b02f405a528d83d64a32420c6a9108120fe354883e87f703441fd531983c64c6202ac04300a94b7635d92dc81bf171c06f477b807a1dea802d00520ad511635d93589f8314747e0909c813f03ec04f8146a88705846ae4af595ea40428ebd1d72021510615191d8a87f440c43186f6a87b1ad44994845865e2112a1dd0010e1150e62d685b32541444e0f89112a86f187c2af543586d6009c057543383d6068a24fc1f30b55126e8ad879105d1018624d8061093d50c634e8542a79f0eac9e7542f808a04846274363830a066a054c6950a7d016e031805b01521d141b1542d8b921012a15c625080550a629c81a6a84f03ac09380fea84b04b462754238bf619223d9c12d0d92128a003c0390f66313c0038360a8430354839541f8ba61774204541d8c864b3aa0dc389085947268e485a0a833170c2e98242a82f04dc07090e2a82b1d34954541381ba02ba807c1f3201d504604f809d0bbd503e1ef85dea7c71a749f1540d81c607cc32182b8a817038421654098c8640b229dc53b06d547ce965845308a247cc24354078be20edc26b83d4a26704bc89954058d7a3722a01c14502864202a00c26527ff035447c53fda0f6))))) (q (q (q (ReplayFast.packedGroup 6 0x138c24055d78f020a52947c6a10aa24a3c99f55d5a4ba2b8aae9d0690e1d57461978dc8ab9f0a3c20a8632ab9b182438755cb83f6572614593f6ab8f1c7c56755c583fa0c9ca39553d8d5a54f2ae1c3311b914d4630e93508c7f18fc2ef55c188461932adfd0fb0a954d362f2854d269a1bcaadec0d3017150eea1d9130ab771a8494c55b98ada159c5f255b3896e56ae34b86e2909b1a5442654b1856249a62c9864c909b185435a884ca473104480152118c420ffa882c20b29612d8e1ff8b6187460e1a599c2b12a152b8e5998ae316c620845b04ef9a19207740ef86cc96c32d8486395b296bf17c426986590ca23be48674b4d89a62d0686392690e1a1fcc32c90ce95c748445af8b332b56119c5a68b4124722b8a426c5f70b264ee48b0884d0c8a441437055af8e5e13ea908c697166620845b08ae32b5e1ad490855b7a822528aadac741256d2c76857908324761c3c3f986510b5a2c72ad9c7ff15c556c604b8146ab5756c45b195ab16821aacad9870cab57138cad555b390422d848638b32ab63139cad553bd875e4ef2ad7c467168156ae26e95aaab5b35fc0b08e3eab5720845b08fab09ae2ccaad4c4f706da5372ad3c4b70a31457634e86b909524572ad2c4d5151d568e1d392fcab4310e42548484ab3f4a3c9a2559d822a044435c80f6ab370b24190519d876e4672accd0d5086220aaacbc85d0de954d67d98329033254d442e50e78426439aa77c7f329dd458ea3a9163151d56561ca8399280d564e3c18294aa1303a439b53e98bde5422815c4e32055426e2fb93e898b71aa484d46eb8dd6316aa53c5e5294d49662f79258a1631a5c858559183164ac2ac7c29f0691559e14f9566ab1b0edc26983d88f1717bc92c81990f15562e2709584ab13048c39b552b858254ac8b6558786920ac48c655858c021bf22adc6bb0ab5560e09e8150a45317cc914537785624ddaac0c323150155fe0858e2caafb06340e5557b87024d62abcc615291143c684390f0aaeb0b040ae83108bfb17f4a6d5573973615dc5c7555b8b061502aacc19f2581555e3fd84f6a9c3181c3175065836e4194a35516d858245b2999c4e52665529635f9556a897458c379531d86a60daa3f0cfd9210e1f82819c69d206520ee3a692b6900317ec30c880086c30d843ff45bd8c2e100a1b0c2c1263a0d8441d88210b7a21a47ec90872aea29324bcc4110bce18ca3d8c6090c5d1c8e2f38a4c898b089c99c43618d160d843ff8869210e3f64917436186c2134441d85bd10420b0426987ff10d621a44038fd9098a492c55944c592f617fc34e94db0d4e082414f8247048602ac0cf82f51c0255621b0c8210b7a20ec35382c109a61ffc5c7897912ea21b443588690a361c8c62f88071fb244f45cd84c5086a10dc15885fb062207e42d98207040a090c00881930f62512c1b0852ea7d3184ca705257804e5292922c0a3248948c630b9230a35304f40ac508989aa37f23b6c5f109b237f2391c55110d6201c5e484ef267d16f60a087230aa221a47ec908705820c442df908905821c8c2a888691fb20c4410285bd27d21a9c4359141100e44f421882f52896530c17582e90d9e15f42bd8121037612743f4876ca113194c26749ef8d3a115c2298369211127ae2298457096a0daa391c72310770c94aad47e1a4ae133a391c8210d4e0b0441d89eb13de1ffc43588692282201c8438fd917360edc0a08fe3099e081c1028653086e10d421887230fc20bd4a2582eb0d9e0e74081849c9077208435382c1107655cc15885fb2af22b143ff820910d6090c3c49141100e064c17a868b28960b8417586cf073a03a48ac8431235155ce410883b058255cc532557982824fa241dc707060a55e4154883aaaf355e40be88210e0e0c143ff88691fb255ec19a9512aaf70b049258a18aaf30b04ab9557782fa13740aa4ca9876e32a298ec8691fb24c72abac4d3245d55ce0fe8fe3220621c43ff55718d120b0417a8199289a0c8ca9a87a2aadf1a2ca25556d83fa17a441a533f8d124cfaaa0c3a908ad4366a8b9024907705f421184dd1076146425a95410272185c1a291650c9a0cd42e485cb03ea45f40429503016e00a4a1593cb04f915e626e90d886c315e41b0556b87c609f2ab4c69b0dfd559e1048242aacb124427b5467873a313a3f6c7ed220621c4a335563a20621c43d387f308621c24ab0c5b7099d557e30c827caabb177413e555b8d4e1a1ca9e5347894a4d1aaacd0bd0d9d555e1c2848aaaab17e4411553d858250e437a953d2a7d554e104827caaa30fd42ef554f8b921744323554d80f601e4181554b82fa0d12aa4c2330476177aaa3c34920820d0aaa1c2b12a855516309855eaa8717ec8b248298a3a20a441e554186920d0c1548334a7d318449f454d18d9618bc24694d0a68708349a1520f85ea483aa9fd43926bd54f642b85b92012415aa9dc56d036e1dd2184c201061108b60fd828b045952ae35f94aaa9e71afca79553981ea045a87ac5fb0c8d0c2687a8308a4530c9c91490f5a1ea1beaa8bc6132a2d475e30491d6aa6f186c35d94aaaa6b1e2416e55338706158a87fc62321fd54c62f286f2a0b314743079058aa5f01e415c552d86fe0d6a93fd27f10b9537e35f94deaa3354642a8500583fa40129bbc1ed28324ddaa95c1b70f464504174522b90ba) (ReplayFast.packedGroup 6 0x2534218887315c61874a6484030d6e172449e85a31ffa2512439c6af003a006c025804d09ce051c4a688730c1a1c24a1d886b220e473a5fac6170b920f843224bf387460eb41ff4be98662139c8454bd78b1253325d9c03d27652e660f381c289170134028848a96cb19d4a474b23a92a17fc2c2931901512c362338b4284cb099447c43b98772133a567c3e7281d29de02893d494c707749c0470590422fcc3828a7714c61a3c56784d5161a0c945b2820d065e0c7409e8e4f09961fcc4308fc0961b2b3c26a8b0d16ca0834197831d027a393c5eb84ca961b1a3c56784d5057e050480b91950b6623fc5cc470597e62b3c26a8329161a1c143478acf09aa3ecc5f4885c8e0b2b3c26a8fb310ae402485c8329161a2c8c7e68b65065e1c12591d00921724f041978fcd16c91c165d98431099204f459192230e092fa6ae386bd0d762c8c5d98be9057a10c4a5b4a6397ea298c8638b98a03b13543b84b0d97ea298c8348b0c9fdb530480c4acf959e2c8a7e9c3250fd92b3e56786ad0e1a21a47f68fd317e53fb67f9834a9fa71cac3478fc197862e62727c3b717312b3e1a58bf51c9e2d940a08b230582139c233932f21662ecc5f48acf086206dc3f087912409393e5fa834b1b570cbc6cac4e724811606307858097b318340fe85f51f812f5e8288b0c97a307c415c4bcb8be6549a5e1c4d70f312c3658686f8970b02e483992368e0b2ecc0858de502822d947e785af14ee386c382832917e52d469428346961b17c45cc4a638ffe2c8a188c4312ac61f8418888690b721c22420d09d210a21024dbc3a1070d1bae2f995c4869726dc5eb869b0dd62f641a58b510dfe2e145e883b70c12562c2708a630cf207f45e18ba710da512458646eb970a0edc23386ea974f146ca8346eb974e10c437587f3069657845a84ac38a3617ac8479190936f1bac3f9834b16a205045c289b5876e135c26543dd84020c321ebc3dd0b620f5a4d9c5210a3e169a4d8c5f109ae531a438c8710be22e12438c34b16a20c945ec834b16a226c42dc8b0d20ae440c43188711fd926c65ec89b110ae3ed4a9f49b186964c1c5a8482da1ee20b432a929e905b1c2c32890f68dd720845eb86eb17a221841a593ed16a1202e2f286f48dd721841a58b510dd62f0c3808bd7057e0c94347880b0b6657b437d480b8f4e0d2c8ca8b50861f195418746eb905a0aa430c880b0dd617242ee90d3104626cc5eb89b114c6497c121938f2ad526ce416880b136651dc53149b390c20d2c5a88327112a2e12375c82d10c2202c1a58b51170a1bac53189b117ae0c9c44a49b1aaaa159492c48958bda1a3426b86fa8dd720b430c880b0dd651dc5eb482d95860d2c5a88b0d0f4e3f4a2c0d16d036e448c12c4351841244021a5c9b713660d2c5318dab218a4bc45618b0d06a22f6419790b517ae20b4af583291b290d466d590c515862c342c08bcb036e147435686110696298c0fd89b513620af444a86852a7e21b4435904b21f6450489e825f04b220f462d82ef05d243a41a880b3050e0e4408f901c912b36ac58682bd218a2b0c2c08bcb036e4bc40e586ad0c220d2c53181fb20924504177953f10da412c12f881d02c62f4444a8e4ea09336ac8628ac30c2221aca9f48958dfe0ca45eb47f783ea0c0a2c0cdab218a2b0c308953f10da317c435834b14c622545e1851b161a1ab415e869124b244f42b28581273a1afc2188ba68b0322545e186910696298c2f78dab218a2b0c308953f10da317c0cc852f24b20e5c58682bd10d6450482585470d5a4bc44da89b1035a070c824881d05de0ba40e680b30b02047c3fb48959b56431456186112a7e21b4a798895050a545a44ac5f70b06412c8bc834b14c636ac8628ac303f609640d688950cca1bfc29f8bd7032617cc194822aa9e736ac58682bd218a2b0c308953f10d64504436881f2096149c2a386ad0696298c0fd92f1136a26c45e885e90516207412d81af01661874a798ba702160bac179863327be18c2af5d2f106360c7433686750592172c2e982171e4e4d641a9802ea09336ac58686ad218a2b0c308834b14c607ec0d69048aac30b1c10a8320aa7f40445864ecd9c3e05846b14e819aae05847084d959796072c6ca4dab8696298c4108bd70be604f4194868f11fe2e12422c36708ad20b65e191e70696298c0d4832903323b32409cfb5217210c4ab093448e4b1aac409434b8696562c5eb449b8c2a21121a5cb0d06962f64356870d218e2e121a5cb0d057a1a3ca9f8bc30bfe08344db89b3136a26c419791851f9e479c33a82c9028a37240178bd1069657ac5e5882d0a3a1ac43039101158606dc78195ef029a052c1238cfb1d0236ac14280c505a6048ca41849b02e6080c0ff84370e4957be78495ed89ae2e12880c623220157ae19791e70bfe08343779280aa7f2c34a9f8bd90d5a2e14386958b218e2f5aa9fcb85041a0cbc85a831d17ae04f48f4503d84ae40f2a6cc091005d50e689084caa51717ac9454775835a53643ba5097a87254fc84b86f4abd30cbc9e055e79abe38640b08e92abcb05048ca8661099151d662f9474abc710c4af0c141099d577e26787f50eb605aa84ac6a5212951062fd9440a6c7062410c44df8bf64d8a1f9c4df07e520fe1b68569107d57767cf850d1d55576e592836116cd570615495c0abb3)) (q (ReplayFast.packedGroup 6 0x417c23d8c2b25ca4c5a032c0a118122ff44dc8c05193a50ec94a86e519461dac64e943b1956033428f852306d602049c4931700ca4b9461487c50e6e30ac61b800d24da116c9df4c098ed63274644943b137232ac06680a1252a147c2919389262e0dac1cf86e51852053461b49b9993a50ec3b5816d26f6322464e943b252a0694604851f0a460dac03780a10ed600fc26e84e12702001460d8c1113720c944944c118dca4aba604cc9d28761dac06680cb1822300c6369385053e4a6a600c76102e61daa5fec03500662ff2372d37518c906968f88c9c81433274a1d92950ed6147c2918ca7034a02843728cb9195e302499a80cd18420dac01a839f194a012402c8731185e455ca60809518751b9664e81a501421dac653943b252a147c29186e5190632046008c1909ea033401a836b073e31fc02480590e62117c8ab8c27012a530461a46e5991232740d280a10ce219a4372876b194e50ec94a84dd18a631646558c1f180a03340a6873701d630e262cc6c9069613d498b82d31919314e64e851f0a4619a4644836b073e50ec33886e50ed601246518ca109ea3162614c0eb0e6d06962eb851f0b8a148429281cd185207840ed81d518a6318c81d81a4985307342908525190a074c0e38c66814302843b580c5193a50ec94a8c29000a3082614cc9d287630a4050876b018a00cc653929523e24f4c63f4c29814219c433486e5191230a462c8c1e985302843b586710cd21b946538c9d191250ec94a91f11852316636484dd069530a66148ca281431dac6538c9d28764a542908cad266a4c5c0508c8303c230a4651905f08f64b946154c2983c21dac06280330a3e149402492c30e621cfc8ab944705ae002462c93e1014902863b58c9d28764cd498b8cad018a00cc6539295007e13d464081e1014232ec65080490e62455c2e685d5256e30a40268c7d080532ee3b58c9d0a42417c23d92e5185102863b58c9d287632b406280a3186e32ec65083f9014132ee07593d0996707d48714c658092011c6324ca7825604a46414c11819a3042617ccb9185e3292644c67d0cd2114a3b5d563189a32743b58c77889246523b5cc9d2a0e56046098cc302fa0fe43b5814b029e329c6598cbb198e302c61e8c2300920324075939903c2077c644833d18ed1dae2e285cd0c8a45fc65d8cb3198e3304277876aab0350ec64e556b83a2089c1299338aac7327428f852326f2327405885cd0baa100c8f8c51f0a4647c2aabc12f0361542608d9508aa7f17342ea8402aa67147c2909532a84b0e3ca1255338c860ed2a83c51f0a464c9aa79c3270df5465633e851f0a4619a48ca836aa46f331c91b8cb2814350ec01f85cd0baa19f433f852100a2417c050840508f603f2295c68d0bd614aaa6ec12f24d9530602680f3298153662ea85cd080953360a08b38a98f293426a8a428ed71dac1a54bbf875a130a3b5c51f0a422efa0dcc11f05ce06e417e876b0f3526de2908523136d5306292852300765362a4ac089018e0292996c5ed26594bb61369072801f4bb42a4800f06e906e60e982e70371303e05f80cb181d523e2b485670e0951de025804f050541ee318907b101545b6338851f0a4219a48b686e0a403050426a9200a2ab4554ac08b6ea8970cd41a0543d8d62183ca425295a52a0e741cd8caaa52b4a5465c543b8a3e148c9bc4c6998d2331a9bac5210a4a4dd2634cc690a92329aa16c91913d206dc46d4c4b998e32742948c5c988f311c62553818bae19fc9c049358b9a175449a540f89ba1462a01c773046145561949154a7ab40d45ed4c418a66229a5ffcbff188a089462043f387e61b320e2c1e903894ece1c68736a71f190c1a45381a8060c7a623cc4718814bce3579598a06b135481a4bb383de2ecc1d892f28a57512c29552af8256453294fcc5d18ee089460552398822299a91bc62d18ed46960f581a4a32b0ea4229516d8dc60ec41da4c7d81e631f2891c3b10b49445628f8521255d440616982d71da943de15e82e8a11f172c2e98646a10b0eb488a4c5ba13a421462d508b9d4e3e8c27a8f9c9c9f170ca16493da15e4272496c4f309e23e6a3f5c4a90dbd167e2188ffc88c316742cf808480cf1184496806700a2012c0268401081656b4aee446189da019c230894d0fd613b40348051009601bc845446180ce12347278927123e01440268e3f1f2e118486784d321721fe449e508b885a1002727c91f09a6247c033804d091a24f43fd87f9210e3ed4867909d085e5294571493d80a2012ca6e84f68fd701ac037943d09861af421c848a8b4713547e6955680cf12342d1892d0fd6251426a891f16be019c3108e4f1299019e24685a3125a1fac4a2891f09aa0144027801d0036019c00f804b218e3f343fd84f7081610442018939127a215c85c8667124e13a42369533129a412684e8ae2927b135490b8a8f127a24c42c98bf49f9b421c39590cf0ca62f0a727c6050c2e1c2491c89388fd755a449c85a3125a12347278927123e10443f54e4faad224e43808931091a13a44a6928f095224f2439c61b0d7653222d1c8730a0a140c00e801b028e12dc7278ae3009601b4037893d0b46185c49c85a90ada3f068d28eac8b47014402585a29c9f0144025861d0b47100c2e4891f0b46135c4a248738a0a13fc28180510096123427184e7124e) (q (ReplayFast.packedGroup 6 0x50c465089770aca16a44b486870c1220fc268859f2056254241fc6a1007e1144615848d12a2567c3654321843e0c3c3508321091a20fc4238857267e25a429992cd11062f744bb483f9fba0c3a190c689007e114426884db12ee167c2f586f312a2217c21c90fb08aa40ac271866512ca20fc240421f8642255c656821f11ce32144bb84d50bd60af417a86892a6a1bcc441885d0a66201ca30896897b30bd415e82dc93430114868488b807600fc68e8f8d079e3e823f6c19922c514b62688450864301cc03b821f195a0c843f684c3091a17b4344830f0d42149c03a89a10d96213c4238c5f1f6a14b45ec89a924ba16ac299819911152f6684e830e934315942b4925d13511fb6344830f007e114426887ed0f32167c42b89811f6a10e422a8665134242744d449a180e6005465747ed861e00fc22884d1076e1a844dd869b08aa10bc89084c686430c8419687ec86430c843f6cc27061e087c6568cb10fda0edc35085270e1a21b44348c5f210e43544d092590aca15a465d830f24ba248c1b088ec93431c1c03a80770b5624dc4c68bd913410c86187821f195a32c43f68321190a27b2190ccc104261fb4269830f076e087c65686890d42149c039803f00ee21ac4348807210e433c265842f027a0c843368455091a130c36585650ad2497465d4cc1984e1fb4187821f195a1a24350852700e600fc03b909d197644bc336868108aa1234261925d0aca1b2c4278c5f24b132ee03a80770b4e55544f14c27861e087c6568cb10fda309c2998c85113d309e6138896996317b43048577082232269808550984f309c4f647ed861e087c65686890d42149c383807500ee1cd4863930b23d2427409e87ed196214cc2d58c88996332b4187887d06c2431444047ed843e0c3c8f4813d218e431465883270fd932c618787ff11bd32b610f830f069625bc64289f909b22a3c42b8fb50ffe2422653c65920e1087e656830f00e200ec01e803f00ee329c1a589cd12de1a742a28ca10bc217fc382842d043e2262653c30f007a00fc65389a50bfa1a742a28ca1137631042ff89ad0d0e134465d888a994f0c3c6568071007a00fc03b8ca70bfa1a742a28ca1188217842ff842d09a232c44bb888312d21a1c65dd24f29d2215a658c03b007a00fc65d8cc113da087e30484111a2e3b8c7c38cb10c5e0f2410f948a99831a8401f8687242e217442b880721721b2c2468455085e433a65dc89f112e485c3048cb988224d2a657c385203d32b62b2803f007a50c44d289cd194f257465389d1190b1a6c6424ca7a42e215c7da830f0ffe23d2651c56d138d32264c689a1a4ba4bfa1f9c68705b20b5c1f9430f861e26844be4c4180e600fc03b8ca293430c3c4d089ff191217f403a8077188216ac4f98ca713fe01cc01e8075122e0c0c17a8ec9195736e416c8f4699130c3c62089f3134227fc5028687194e2f0c42e88071911329e0398071007a00fc03a80770aca15dca18911699130c3c4d089ff2ade245a620c30f19121a6c5028c4109ae25f2644c30f191225f2651c451261e115a644c30f1946281496689a1190b01cc01f8077191210e46424c89807e3222651c4d718830c3c4d089ff194227543448c41122e0af417a9534994300f401f869d0bee151264ec51b227d268661b830f007e03c44d0801500e6044c27590cb122d32561138eba91ff01cc01f80770cca23fa646c533139532262708456990b130c270845098fb1594a184c598bca1be247fc6730d7a130c22a430f861e31f438f430f80760054009803f09ba0c3c0a88147066644bc336868108aa01cc03b901b11fd24ae20885a291ff0424261430f89c213440a58c35218a0c3c4a0889f12ee05040fe83b709961fd488183231f762442187c4d109ba138480d8c3502964314187868711fe24ac445922911e123fe26884e1203630d40a590c5061e3164430872d10ae402485c816d09f2124447f85bf245e0c9c43e48ff8212248a2dfd0ef0b7e5792187c93b13f222644b7814103fa17cc1939017061e23fa62cc68718b1320e0b18df2990300f46cb8e7d05b23a3a63fc68108ad31f601f8c778cca19cc22b4c718d021152636ce451a7a37b23f2c1410fca1322633c1691255319699087ee98c71a548d84c59a42e493c4414c57925e17f44a04c5391ea17f44884c518d0e4d5a61dc91105ea27e261cc17d02b530de26e8d1e986b0a7ca564c2f89ba30ae01f84a508a11a662f290a08bfb1a642fe4c27841218049be4c21809e012c2ee85d10505307e06a9500983b0e7c98e4c1b84a60a52604c62d07364322603c2d71b8520a63588828980b15dc30485eb0d4241c443693eb2b76317c99e4c0380ca0d7433e866908ad2fee60280c5017e2fec60183ed180d30160668c090a4a301428f928d18ae323416c8c1c983301941ae867d0cd21152604c0bf1812304a608c6ad05820c42604c08f07da301405d8c08981f0ebca994c09817209b464a4c058196303c0668c6d07da31c2600ccc318624e6c61e4065993a31dc03247418e824f0a5fec0a1256d26e61c690e08f8b0e4487041a584da02e2050d157276d019664e950700ca02845e081a48ed7035497641a5a6ea3142032c9b9034a328c032876b193a50ec65580cd19724e2460f803525863002032c9b9193a50ec94a876b0a4232b46048c0500ca) (ReplayFast.packedGroup 6 0x32744b7480d901a13441e388378d1e54c21e5c8370796217c8c343cb80e201dc1e583c70c4e10b441b8411110600fc7c3803d1dc6182443885e5103e18bc2b28529286215444e64883906e0f1c30488712542087c01f80f11172429c47648718822179410f803d007e21b4434881f0e5618bc3198cad0aca0a14a1894ad11820a2c447483787960f1c3048707007e20dc43880f1184e260241bc3cb043e22f440684d1078e1a8434395311962215a406c3cb078e189c039807100ea01dc41b842d1106310434e85ab11162314406834a918b13642088f9c910720dc01f8451091a0f2c1e380f1218e4a844958980906f0f2c01f8957106e03c44a8883f8d1e4d7241bc3cb078e31044b786850d3a30144ae480d8aee44721e5c03f09ba114424683cb1a3e0f1c304803d12de1a1c41f928f0aca50c44ae43cb87961dca3ddc4d118711dce3478bc2879730dc1e5869d09ba0f1c3048c27007e1144615848d13264a3c4c243cb986e215c7da83c70c12365c613855113250f1e441868f043e23243088837078e26b482288571f6a0f2c9a2898c8797087c464803f01e2327438243c791060f1c617898c878f087c44188c90c22309c41b4231865217c428d819904623f941e38fb310be45e44b28834878f0f1c1e994030b8108c619485f1100620343dd90930ee6217411883cb1f65220e650868f110620dc10f803f12d221ec460832917ba217c62f92590aca37c445c80f124ba23349f488c492d3220c347883712d22b0c434872b17852b0e853887c92d300fc4b48bdd10ae3ed4a7586a10d562734078898492d30ca40fd8611106e4644561885f18be25a41e48fe492d3464442f9179106e07ec2f88199046125961e482309237087c01f86a10d56233407888b8910700ec01e8838906f25944b48883194225742f5821f116a00ec01e9451106e246a5ebc61317ad32ee106937c905b0c9c41649658be6087c47386ad12ca2324308868f2a4d259603a821f002e070c01e803f197645cc29e88b512ba46244b24cbb843e00f401f868f12de2f7415e82f50652217442b8789100e3ed416e956f214e06642b29431118132c67da94ea993b1a84a754c8d8bee00f401f955a98c7087c00b898d29ee276a4e3c03f0a7a45cc4e34c35857a32724d2d07120d254c2478cd9b1ba613d46eb4887913e17f444748278c1218c2187c03d007e318a148c32d0689087e10f803f11e203c441382910bfa26144ae830f134a136e26d8d1e861f0edc2fe821f061e134ca4686090c1a272c65d89c6904f087c01f80f1061e23d462988ed0a7a239c6588900852301cc00a803f043e03c4089869711e20c3c0388019007a01d403b882713362744a18853d0a8a15942c289ed0b86172c2f085ff20420e1c304889f05222504196827b050a18c44178fb526890a463049449200a21b440f82910c61209e10f869711e232344138c35061e182410f8697007e03c401e85450bfe221c6138882904f087c01e803f104e14f42a285ff112d3236646872b17b90a4601d803d007e0a441498223044e33c466c8cd119e632be1c58c87808a54224d4c3290d1e475a478cc87135223c25f6c6b70b121b7a4d4c21f061e00fc0788d1f0dd2134426d8673151e266c4bb83b7291a182430689ed13c616245f648f1990e087c187803f01e21a5c4d488ed11e232bc2288457091a10bc683890119824a82683c30f11da1aac10f86191a0e2f5c47d909d198333044344d0791da0db423187d51983239c84390ce995f26a42688a8f09c224424d4c03f043e03c41878cc1130232bc2688a8f1376255c1db948d0c1218344d68cbb135132be6608caf191b21a46464cafa10e00fc10f869708ae10bc01d8957076e32ba660c21f191a21a4ad28ff5007e087c078899b210e43544bb4cbb8b125552656c68d2089321e64388571f6a32363ff830e990f087c01f80f110ae3ed485c830f11da4a8448088e7268a183447d86b70b122fb486a88f097db1a5c5f64893912e45cc4494827991a223a190c03b007a00fc7618d07044a3c7a10fc30f195a32ec10f88271b85087e10f84dd043e30ac1904827990e19b43a5453384fe209c13c4321990e1a141878cad06422f0c42f8c5f09ae167c34e8533043e26146dc9258990f32b43458cbb198232b410f8d97133610c41878d3d0d4201cc03a891118760c0cab782bd1092321c8ad4dc392820d844884cc19a7a087c6568321061e1a1c350803f178621744038cc10d9534f610f8d97064232b401e803f0aca50c469e8db98aca0c3c26b859f130a15dcae0898c9a7b00fc01e85652862087c65d8cad2b8234f26cbc03f0872129422a4d3d93a215dc4f64533861e32b465d8d3d0a66227c154821f19420c8403a807709ae167c21188870c9a40ac2d34d3d99760c8410f830f007a00fc03a80771a7a50c434e85450b5217fc44b889f0c12309c81588869a7b365c69e8c35986a223a6cbcc35112d34f610f803f061e32b49478cc1891a13742284cbb9fe6087a656c21f09ba0c8410f830f1856264c65689cd0bfa32844fc8705196318246134cad843e30ac4c98321061e00ec01f8cad13f21a6c96684570e0a10bc30483b7268a21a48438cafa352133a656c321043e30ac4c98c858d1a1cd2613c3b709ae5232190c96f043e0c3c01e803f00ea01dc190895d0bfa)))) (q (q (ReplayFast.packedGroup 6 0xd3c38982310bca1a3c10f80710026180437a885f103e0c3c20580b908010d3e310834f09ce1c721a7c34f0d6a23fa187c21f0c6618d4305830f11990d3e3108013043e01c405c871b278208c4347803100e600f401f80770f26130c1a7898d132622e4476860b18e614b483e8c7d13090d3e0398077098600540898075043e005c0e1868f08620d3c018957f12010d3e296801900ee17941a7885f10ae207c85c84c7076616dc83e86330aca102c95c84028a5b00fc296434f807e14b4a9842318c422084118834f18761e4e35a8718869f208410f88d3065e244461d8941057a1ad41008467133610c47f186b302160b8ea8d93210f4508c6410803113da20840398015046213a44cd811305c655fc48842e390420054009832f122225040a393228463208410f88d30c16188438e832f12222504118871713c508c63589484832b17aca2840318062208417185c3007600f441c82cf032a08c4502889f1dae0c8c4a04231859e0c9419488811dae229a0cac821007e14f401d803d1072087c00b8075038645cc0ca8911115a21f447a88e711f607ec3078230832b0af403a821f002e070c8b9882105c6170c01f853d007600f441c8627059e0654453887b1126223c76b81b70f263ac42948f04832b01d410f80170386208417185c3007e14f4167807300e200ec01e8077032a445c4e388c11dae06dc4978cf91d6208942a24195807a45a2018c03b007a20e4410821f00e6005400b8075006222644fc832903860c0c4848ca1139a0664088917a806300ec01e88391042087c0398015002e01d4345819503860c0c650834f11fe57440188111125e250444088df065206648bd434f80ea01cc0ca830300760054009817d068605441978146832b00ec01e8839059e229c41082cf140a0ca410f88d900e601c400b803d00ea01dc0e1891706060bd47608ef5033206dc88b8c8d13cd00c610f8017007600f441c8dc900e600540888075038620840188911115a541443e40318026087c03880b910420bd43538031113e21ec1928e811dea355c640825306763c72018c2bf007600c401e803f064651348bd8d051e7e36cc63d8ef51aae38443d18195044a44f4023808701d23c741a7872106761d24a238e8e8c0322d44384581885a10122a2c2010b010c3e1878ca289b71a4487943c7843e08040fe887a86432034655430f8aee15a44ed42cf861e562c1878321059e3fd444c42cf859e136c2a2830f078e066446245fd9d7e2594681454580e2136c10f8075057214be01e8ebf1b620b6479543c780e2087c03a82b90bfa00f44e5888f05163afc4ae8f2a86430c3c2fe84db059e087c0398071007600f403a86c30a5e0c0c1e382b90642272c447828b05ea3c7475c822919f90c8626d86890642517c03a80730d860c0c01d803d112e066417a8ec1044e33b2190c07109b6087c03a82b9059e429c435880700e61b0c18186a12612225c17a8320878f14bc1b0830f078e1804a56937d050a08342a2930918ad14be187852f0fa2180465d47d18fa20c3c03a84db00ee17f436185ab0d420b3c30883c7043e01c415c88871236314a4aec03b04520b64669491b807a1a242f185771d7a4cdc1688f28910f136c48047d189b6240414294ad059e0a2c43e452f80ea136c03b830f0bfa1b0c2d586a1059e0f1c01e85450a5e0a1414594ad110e220434485770fa24a6416882d31b451516350830f09b60b3c49b87d10646562c44b452f861e562c1e3852f2612221a297c3c72612546462b430f9236151426d821f00e200f403a830f05723afa187c3c7061e27e448d84db13da0b3c308803d007e25742a889d110da17fc40f85410aca18c42f38976861f151401e830f12de3692187c3c700e2136c10f807512d20ae418789d10d2227b42f1891b0a8a0b3c308803b007a2444853886d18be207c297863319de0f3c4bb496f92d2151401e82d310e20cdc77049699236151401e8ebe92370f1c26d89ed12360b3a2a2c3c709b627b4167854512370a144ab4545878e136c4f685451236227c18789d10bc600fc4b4882f104e14a46e682d91ed525a616783c71f6a429c488491b8a8a0f1c26d89ed059e184410f8071007600fc03a821b03f617a40cc82b913a23cbc6818c750d2a246c418897707923efa2a2c3c7007627e42a28d03295a227c4b2c2291e5515161e384db13da151498489d08a8b01c426d821f00ea0ae41e389ed007a00fc2ff85450a821a142b2945d1221257634583c728be24424abc28b12a352b444f492b8d3a246e01e803f29b6150c2f09480918b231401e8eda918b00ec01e87d6916b00f4445c2d105a63692438c03d1d960b646dd44dbaad20f1c16784db10e205f44dd925310d2421c4bb888389a6433c32c8fc890e30b3c1e386110076056c0a884d1027a1c3c434908709960edc4bb47d1857e1f42190c689007a0c8475c85290d99136e1e39569007600f441c889e859f087c16788c9078e55a446942cf843e0f1c46985fd11820b3c0cc8882859f246c1e3821f11a600f44388da5043e22d42fe88c10d22146c01f82d3059e4c4c46680f109b622e4acc88bc90e3087c1e3887111a5220eac5887a90e3087c01d803d007e33bc76788b507a6138476a480d85a2301a1e5c56520f90f1e1e3821f007e0f2c40688571f6a22d4950895101e2) (q (ReplayFast.packedGroup 6 0x4a024d6c0132325266e00991389327004c8dc48678026219a4c6c01323192616009919686af004c1ab49818026369a4bec0131b0925de009912490ab004c42a496f802644424b4c013214525960098e0092bb004c8404957802640da4a8c013206100be009802e810b004c04249498c22547a4a0cd11044a3b6a460d56f1182211a49dc6ed29f524de009867b05920b1c1069230925f07248fd81e90dcd24ae28d8691057a456a491d5d31015246e30790649133012444c49178182306a00ac2bf0029244602494248373074c0dc43118d560c42484c68116c92406347953491a7176c469407389a601ca47fc6ef21cd23ee2f994f291eb1a1c9a648b98d1222e2476c38b2791069606a81a484d309a460f48e780fa44521dcc435077110fe21f952c86a30cc41a848ad866222b246fc2b128e1236635591ce91a7172c8e048cd8d165172464c6b121f9231e35f93508f171a443c548c58d1e50fa460c68b23a522f6344931291731a84a36409f8baa027a45ac3af283922c601c93a2915b082487f4899819a26e244bc72b1fb20afc7f893068c0b012c02884010c0a13aa421c61d29911c4684e87ff11f91816388860500960144440889710861fcc437909d0ffe494c44c86250c3a231a44cc89911f9229e71d8d7b02c23a9a421c6050096014444088a72106132c1db8842914f012c026889f9c76058c6bd489789a61354421c6fd12f51c46302804b00a2256442189af0c2e100c44c89ab112e22fc388951d218e26f244bc5dd055245f2421c04b00a2220430488970c4a22644d586a90e12210c37e89bc91331afca6448978026007400d801f117e225c4d5861d29bd225e2f38609076e1474388886d108620d44de81fb2b0a2232449c439095208c2302c97f1126185c4fa85e7138a104430e89e90c4a236c302804b00a2013c26983b71e223e3c6ba854904aa4fd43174893938a012c0288881080201ac026806d08060ecc4bf84eb09a61bf4504888f1406485c42b90b90996246418182f51ab6058c70a488f80a2013435c84a9110f10e424348818b861724201487d81d2046c977487b83a23fec60d48718d72121a406c12b02521b3a3f5c0f3269241ca3e8c3fd2aa11eee23791fe8f2704c4088811508fa03da38dc3fd27fd150611394948a5f004c809452d80264ef2245c5e30bca2c621b2c34d07160d921e3c34d27690f1601980bd0e510f0606280cd1a2d0d3e21c86b918190c2603e807b0b510b7600986730dbe4fec0fa8b26859f004c0bf911084631a5c229421f8d4a124499f4077900e450435382f52ade0ba42b2953680eb1ae434b87ea80e7104486a90b90ff25592038c5e903f60a2c115403f857a0bd426d403d802619d4340848b2a5a00ba01dc21304f500c60098085222607cc37040198bee164c0544017802601348af40158d1e0c941844013806220841678013140a27cc00a894927da0b3c009803113e6087c46c8017114e0a2c00a89490402208450283250c16217c8bc881f22a224ac4ea4017802e0a14a564017859e087c00988d9002a25241008821140a0c9401889f30bca182c039807100ea01dc00b89c112fa00ec42f80190bfe445c1db8ba680330b3c4108a050bca0c9400b89c1003200ee41082cf140a1a3c01d87bb0df50066167897d043e2364100885f103e20841678a050bca087c46c860b00e601c401d803d007e01d403b86330c6215942a09117174e0f141e08d14802f20841678a050bca087c46c860b00324c1a00ac2cf0062004c4f98821140a1794347821f11b2182c00b8015138225f4822841127f9006642f881f0c6610444be4017859e087c46c8285051652b44534015859e00c400989f3043e2364305807300e201d403b8c3713fe14bc15c820d26fa245c2ff8c73222d004e410821f0026005446988cd0d1e208410f88d30c4214b43c94015802608c400c828510420a2c4a885e5002a188438d8792802b1794310801528a224ea00aced7295a2262009c2310032004c1428821043e1f42009c3c700320a1410f8073002a004c19794ad278221ec08988b906522f7442e87890d161b0c10f8073007601d418188ad057a0bd408582dd044a336a009c2310026087c03880b9078e0064142828b065e52b4361821f00e6005c03a81c3060621f417a834e878f08c400c82851042087c1e387d192ae234a1e3c2310bca1a2c00c8285043e1f4440688b1064a51cca5683c6901b1794142803b007a0a2ca28824111011f4610f88ad28a2237a38ec5e528a108c601882310e0a20844f6821f1192006403980710026005c03a80b90386240418182bd05ea1a9c1a7832f126e0c9492a952b0f464604631434f9ab2094c77b42318c421e4c0188495135a20844f6832f1202180449b40198062087c118834f003223241978901126e0af4192854513b61aec0b4920113590066118868f069e006429685e50e37514435a868f065e119c63388df12460af435984d5086248ac379452d892a087c45e832f08ce22b445888b90d661354187c4312415006611885e5069e087c00c830f0a5a05a419788bd115a22c4300c2bd064a4802296c5e50d1e5144305821f002e01d419781c311be0bd435394a1266e2b8c2b2855c861f087c4669451065e24ea00cc03d007e199403b803100ea1aec2d4854300e60c0c00c86bd070e) (ReplayFast.packedGroup 6 0x3fcc52e4a37946e284c538882114de2d04522464f986e16b225fc68f064a54f20c0c141163905fe0c0817f14a6118425f850d0c9d294e0c0817f1376118421493668ea310ac214852f0dce190c1a3419b830a073c0cd8751256d28de2698a449427294c35e8a370e3e284a529ca5314d629a42738a5c94d3289451b8a13203629b424892070faa421c86a8a44946f289461c8a69036e119c5298431185e28dc61dc2c1240a05046294c2f985e289261cd109065e28dc61c836d144a0b041008fe30f46441c2338a530d6641da61cca25146e0b04100861b0d76158c0d68c391fc529ae5128a6b06e229b2535c71714d229ac9b48c3b146d29ae8598a130e2e29a4535856d2a4243ec427956e920f13944834c538fc21e42620c1dd22991be627d872f0df130ee8598a13144a06dc160924b18731e8c8a0920508ce294a617ca5302160cbc9118e2c88bb1a94831880724a2152c22e86ca938748e452749bf92fe27d420889c491b30bd435386ce8c6b179c20886349087070c0f381e90dc120561db84d309951dce40a81c28e8b12dc26e817d0e4b108c28c46f781024782264ce35079e3382161c8810c950016161800511b21c9421784d109922bec59d82c10d1e0c9491586f689930b0c61784078d1e1cd2161c72509c2236461784dd17b62e8c86a800516de1fd4881843909a20b0a16dc5e708225382161cb2b085e13ac953920b0282042c90182db1b1900166178725087213742708005165613ac95390ca830717c499290d4800b30bc39284390ce61a0426e8005009a013c48c84eb0e96042c7028843285900160028c2f11b21c942218447087210bc26e84d109d64a9c139813d029a060c2648afb0fde1fd408591070eb638dc66f8e2f08d205ac203874527b5060e86a87f310c21dca002cc2f11b21c94221844708721a0421784dd09c22f6c4e189bf138a2e2458883b709d64a9c139874b0cce042c09e814b029a051456387ef1b1a38dcaef8df319be38bc4b29141220e04ac1ca8087016600140c1846902e606bc1a6875d05de0b0c3904c2f8e4a138421c842f09ba2df45d58bbd0d1e433c3f9886117852366392843909ba138446c8b7d17562d7c5de48d98d661c942708b2b0ca21c9426e88d90e6a2e2246cc72511b10a8605b82a12aa523663598b5f15f51c9646c8725087210bc4c486ad0d562d7c576472591b210e421784dd09a230bc3478724985f2dc42f883b70d1e1bcc42b90b9098d2c96a6489de91b3138421c842f11b2111c5928b9f16f61aac617853d24de2e3c434892b15f130be21784e1087219ac339844311b22c942688b7b0d562e7c5cd860920e2547c436886921f61b7c57c813d16f61aac6178ab3218a5332617c565107a2e542c2892b171d2c9627084dd0cd610bc21c88d9164a30ba61bc7f3219d30be268834b17522e1c35583b7185e1fbc3f9910710de523484e8609179a118c5e94c2b8b06543260fc5fb2a260ac432381750a5a0d0246cc4e109ba307c21784391856134493b886b10d221bc88390870e5a30bc24884f911b244c2617c56f170d30ae5bd8ba9164b433c3f98b24983f13442178ffc983755042294c0d895212941a54c098bce207ca548834980f0c7c978867f0592274244bc325112d301628f86950d052e9e2d6870d0e1e1fcc93540a98bfe02a25b2c1df18112c9e4e394ba8dfb1ab435c84a91f7210e403a82f10aca0bac080913684ff084c196827e8b5b21bc386886f2b9a1bf42d686ad01191bf6437886109aa499a2d6cb650b5a1bf44378b2696cb2d945d385ad0dfa2c94437909d15962b8c1098619065a0aa413d93b920862f7c46f8a7503323b742698b94964f1c343ff86ab164d2e9e43787a71fdd2d9643792528b5b1bf443792770b5a49cc59445ad90de49dc43084d50b591bf62fc86fd164b13844379277164a134443085ad8e1a1c3c3ff86510b5a1bcc5944b2589a221bcae6886116ca49cc5d3870d0e1e19442d686f3164e2c925d3c86f24dd118e35b8bd70b120db436f848d08c52d9643787ff10de1c3c268886f10c216b45b292650e192d96437909d16412c9e87c8b0695870edc5e184d726b5024e04980ae94ef0ebc2164a058516525a4ffc32f1bfd27e60bc817508c127ce2c98644845b17a411643d7806600e41eb43db8be20f6a4f7c697096e27b635a86e293cf10ac8d749e1859225a24ecd55d2855264e197834292c70af491f44c18d2a12b435c86df0dc616642cd830112c60144260895092c71ae4256836e8983264c26048918a5e3ee2257c2f10dcd0b3e2fb84e3084641b48b28595059e12bc4b743db806600e41db84d707b521de36e834887af10441eb47c78f8e20844f04019856200642c981a10c9a21544e683010dcd1f1e01980390f8e258c2f889e68f8f1f1c19488908f8f258c2f8803313da00e41db83db0f8e42e44f789d910ee24de1928ae290ef17ec43b803900ca24dc349813d099527be4f78962845b00cc01b822c93df1794019803909ae0edc1ed87c910be1dca4f6c4d712c5279e26b83b70df241fc1ed401380264212230c01308c1278e0098a76909b004c426464f8026193a4edc0132b0d275600989ee93a3004c918438380260e0a4e6c0132285272e0099132938f004c88949c18026403a4ddc01326c91f6600987d884e7004c13949b98026))) (q (ReplayFast.packedGroup 6 0x3f2472d42cb810a4eb42d2801f0596301283bc591010940be8178e8c9b6b40ec14084c313c60ea463f8fdb0e96234a5f9c6210dda311c47c80b90b92009c5f98b611b69060e26a8182a0d30244057495d8cfe19f44ae4557846a08f42ab4ff18c422fcc7f8506582720c0a81dc08325a540de82f8c76a06307cc3a34db58c4236d2810ccb72a7d3f5601281a69e8308d411e85de9e5317142eb82469e4717249044f1f8b86543a422c96510893af696e86232a4906260c481a88aa7178c344930d267d063e7ea8553031e1a0a422c69d108a00ba6fcd3ad1e3d368e34e92e895fb25a4201472395fa37e2190c7231db224dc19080cf1b4537e657c841127e52bf66fc8afd28a22b6a57ec41106963bec57e4df9950a1044544423f847e4f62222c445046e0daa6d1cebd1e520b4479143218642368c6438df8926f2f7c2b689369db30d2c2088b9f064a2cda391cf2b0c5a1c8a768ca7d064a28ea762c323064a29d26dec02f12ca0d6a6dad2fd2421367e6cf8db51b7a0b5c7684d9f9b6a0b4c1688d9e8e470c8476c40a18bca17a43914095814202525efd5b9293a2f7a614c123185136d67628db505b23d0266ac3b121bd00e601a803900663352731c15d1cc516ae1d885ab239201fc4294ff1870e4842001c3d3000539de07d95b099a300d401b803319a138f673b815d1c79311e20083a31fe12ffe6238bff1425407e34e851f02b64b4434e851f02a2404e07d83c490a70e8c429500f8272130c804c0830605150e9c28c6c800f036c67e8025015650cc5388cd3000e150a67ece1d1b7246c263fc66d18fd086667e82189ffb10f4a814ffba58210124aec0fd12b908de291916e833b08fc11b819d12d2177a692c0451a493fc6310840508020ef41c34fef819a0e6c8a64e03808a380a005c0ad0109001e0f98eb08007001c001800a9fd7010c7f5400b8072313c39f83d3274e002c8d64feb810e00cc62780b50e7e0a2c05240038e7e000a63ed411005d0f1663e8146816b02d41e24e038092011c7014d25808e010c6924df785a60b5c6fb4fe587f23cc2704ce091ca93f866aa8e5b02c6383a704c1631c113f26746815d1c1d3eee6b78e9f02c238b27c7c0c9017a35da7a3c02519fb00a40a34c6d98da33f273fcf2b1e4a0b4c6d84ca19b3a39fc16c8e968e8f012c65040b58e8e02d279fc3f10ab53c7e9d4814687233c7c7d083911f213c7e1cd838d1f313c469d480ae801f0e440074f059c96350c0b18df49aa305846a84eff9aee058471a4ef7809603440424e379c6e367277ad07f280d3bc6359947882f705dc0bd80849ddb0ec42614ee389e63cca76ec5e50d0e41ea76acd551d1a05847074ecf96021c2267ccdbb1c32343467c8d5e9d93047c6c74ec39d7221cca254ebb9c32397c0b18d5e9d0339c47408ea29d730d2409b8dcc9bdf048c6f74eb18b5221cc0424e8f8c06024a1cfc051073e0212740c15d1c6939f68dd8150821b03a40864e7b8722321a1acc35908ad392631083390e3136366c68d229c8b39040b08d8099f3021c67c4d7d9afa058471e4d8d82c236326f7c127023637ba6c5c11d0256362a6e7c39d0722373a71bcd8f02c2348a717c3ad08591f1602487c49c23035c42a4e0181821cda6f9c277263137b60bc842d10aa0eb422a4de588f6045a6ebc08919f111c61d184711ba704cc2614dcd82f202126e1c393069a4b5a6dcc2391c3936ce6d98db903be074477f4db99b663bb40ea8f229b67074c0f081dd1de1369e78081d11e49365e0c390409b0b4b241b24d7588ea4a9a280c5010ded3506332867308a907960f281c29a7b12449034d338592242268fc6bf090d34567f084769a1f0bd4683c1b71489278617b82eb02421b3a47fc32d0e9623fc8f389e088b30edc22c4cfd9bca39140b08d3298db31b40af815d1a51320e67e8c8302ba34b267ece491906350267cd5b50149250609287368bfb17f43ebc7d7128133d66918d9302c6363a42ac3a708591d46359843109ae482a1a3c751085210ac42a852f056a0d1a608c1411821143e289850f19e704d4070852c99e30824677c51f0bfe177a416c1fd105933b621c84a708a9004e025801299c70e9c9674cdf8cda1a042274cdb8b9e17642014767804602e2007c7670f7a003a135c18704d60eac29c877b06aa552266cc08d05ea1c12641c15f1905334e03f952e998300a4011821898fb009463e4a37a33228dc1c34cbba7f61152580c6ad0d521aac5804cb189ea39c263dc2bf18f532ae7318e65079e338a2a2c28b0a89328e27a8dd4994303540424c9da43a13aa64ace931ebe13d47ad4c8d8a724caa640c35d264e01948b74c7d80460b2a260c4e3098131ee15e8ade98eb3facae64c7386da1582633c04f03d20212414c2bd105129ae535909e98c706ac99582ff0dcd315e80195cc8317062c0d44c5383fa414a61cc6b9070a0dec8de4c37884a107c0424a6b8d72120c53586df070a46da617cd0f185e088c1148d00985f325467a4b41a5b23e7a58ec6b32b3114a61148529142529c603e8083057129be35c95a094db396c738862d1cf529ae35c94e30dbd29a62088b6894bb172c2e1947694a74dc40d582a504f5291635682e8895f15942574a37805600b41654a25857a2b6a13ac27507c6177a509ca3714de29145098a71218e1ffc5124a37946e) (q (ReplayFast.packedGroup 6 0x328436b4cef8aae311c650d0b3270930064f581ed1b452ffe66a85a1089646c2140c28101ba14521dfc0072166027c38b83be97e7001c38b809f21660efc5f986270aae056a5f9c0070e2e027c85983bf209a19c43138b6309ba14525b1c28117e50efe31093af188e034c05c8027077e2d8a4f1cd7d1d5109d613a88f8932738f475448e7875a424a391cf650b5718b47ad4557875a1424849444393c63c3a1e2ce891aa2382a165c123025236ea07ccc831cf1027e003837080633b3474b4007806203e4003809f09ce40ec9c280d120d20524832958e813f001c07c814d1806189c003803105960ec407c80910dda0f1470e902d046a127c884861b0d7633bc34e809f19fa0c5495e43c58062001c16583b1214203e40488443015e01ec1e2444380620b2c1d890a1000e03e431380ad0122110c25c93b11d61110e60186ed214616ac96a869d0bfe1aec07d910510890b2e00380f9029a0b2a1e2d06506910b2e27380f9000e00c4140814920d2189c84f939b0dda0b2c79f855b0aba155c36b42cb8c4e00c484f83c50e2a1bb400380f90122428c14090690e26110c4738149104240ec9cd832f1e8e229c83281a719421c8c76282cb079a4442473c3a9183a0d54201444398061a7407d8390878b03e4003939b02923eea1c8cda3033e2112190ce451d5903e6273882100620a041e28627213e001c37688e70e260cc4839902101f20c84221844b0d050c860ad88e70e2a00c481d83c50c4e427c003939b026e428419d8eed10a60e248e583a906620ce468e936f039236cc20188811e46411c0d58f8f06420e42473c0312076239c832834291cf00c400390a102960ea488943c5878a00c481d9065000e00c4313909f132604dc0a5832f1b6900c627380308daf40bc7228ed50c5a3b121e2c4ff0a0a056a018c62700620eb498d83c488b302fc0628cce878b189c00386b500621a5c22c83ad24361c5419783c5203650347fa86ed01f21b5c60180fb2b6e051c473860293c70b9c71948e780361b742cd8eb890cf2b1426b8aaa8daf110c97d88e714ed11661e28697000e00c41f686b5027a1bb431386e11fea0bfc90e871506720cdc197815b203e112430181ab2b6e2ffc609816118010f1601883ad000e189c1e292cf0dba1a5c35a86ed06821c5419782411e5207bc07d95b7028e17fc7ea43c58d2e1ad400386ed0dc20bfc90d8339066e0cbc433824101f64eac34184431ff90ed61008458859735c40b08e308063001c1da84bd0292278c36b86dd07621ad43768627078a0534197834901b607cc0188ffd10e60b2a1e2c1490dba0d0a07cc0f907890ed690e832f1b9a1c544f186b5000e1bb431384bd0dae1b741d88e7702b6110c1a483b522da404c95f4e778dae147c2c280fb2b6239da6e6c4bd13c60ec476188730b223732761d01b0d6a278c36b80070dda48740a58c030e2a4dbc76b8e77a4ae56dc5b0888093c71ad434b86e113c6001c04886ed243a0cbc19b92372945278e34b8ec30d6a1b8417f80070dda486c310832f066e278c91b8e7701c9278e370809f0272278c201876b2b6248dc07d4ec59dfe3a8a761d21d1c931ad434b8ded86721b826ebce931bea0b9c7414d658c5a3e1a67cc18d0385049608d81251c31257608e81291c3124de7208e0f0c5a38d242cc62d1f0918ae1738f4c80cf39946b281631c45001e37686271042019c27f844b089233e484f82812076428c93c862123fe18ac0a8906506920d0c8798331046a02ac11e9385000e25742ef85ab07e23cfc42c87228c57019c67c84ff207647fc93c8627213e11244108137029e42847768303239618ac19d87231ed23df476c856d126e2b8c8198ec490b3220482390e31fc243f2391cf791bc20b4c7b2462b868239fc68e8331018e07246eb8e0d0c5a18ac42c872299f333e40a8901b270a47fc69b4cf9897a12ec35a80670886112c27f88210dda189c0a78ded24f2406c0bc8c9d1c924a1438a833b0dc23b0c2cd81ef0482180c0f78e7f19f2305c47c4cf9a1c643f40678cf919e93b0e76182ca99f307bc2fe82d319f1375e7b78e351a2e39c46ea82271bad019e03381549fc324dc76c406780ce42841d48fe10676444e63b921aa223444426a8b9f0ada2e52888c34b0ada2e027f0c0670a0a04dc7768627213e49e485083a92076214c410928506060d0419891111102411ca5390e31fc243f4391862d1db20bd47b2406780ce406c3dd9111113d019e0aa862720361eec0bc8067222212dc71790e2a1ff43fc269897a80cf406c0339111a70a0562033c6ed097612dc35a921b0e2a12f419d92790d2e3924370901b02f2019c2c88a3703de166c3138e2f104240840ac8e8f2582100a033c821010a019c87f841112f61c7445b50ff92b2135c4de50fd9ac6387c0b18e60a1e70cc415c50e78e2a177a871cd771ce2058c71a50df8862546a44fc89f1ce900c606d8030a1a340bc536815d1d0230143168e40a19f432474f4d1d9a0634743168d16a193459c73750a380de01ac2615085a10a36c2132c3f504c9428628292c6a13f0eb428190938dee130a842cde10c5a3752840c15f1add41fe12981b8a0f705048e64f059f3a3cdc3168fac9bd3057c6bb4d379e0a41ec69b81611bd141ee0af815d1a5d3f2606a8030872338d46ea8391190d1f9621887e4980b) (ReplayFast.packedGroup 6 0x42561d0940a98a30b0417445b1a12a314442485b121e146c610695131f9e0524599454596d629f43828ad5165215145f751af886248aa8d6c56d05b5236634588d8a3531a8434389a4915f0e3445749f38bee27ca800c4312001466628e91f8a32f2ee417a8b06870f00b41c351898d5646228cac6b31869464e2fb864aa3131ab48c451918d0e1a3c5fc422f8bd20a2c0fd822e942b07f41008a148aa715dc2a94eb18a3a3ac20dec6b70b2206f49ce41bf837e1644a49518d8d0e1b2a8c4c6a11609461e549836115a9460634a86dea2ff2de41b08aeca2fb187c0e08562901f203ca4f517b858248fa8b7c69d2a1901de15e807685cb530c172845ca2d3203c31751678f4a186c6d0515f8c3a524a8a8c6750dc545261b38454a2870afc18844af895e5262899c61905524ee2311c623007544760d68350a22b030c3e9505f842a0b1c0c840b5808602d24dbc5cd136e1022734c6750dc1399e4b48dbc97eb2fd42de45d98bb23cb21accb6120be0d62725d01518ce1e7a5cccb992a8d389e043956a9b33166c6f78d989c4b074c0ee8ef29c47116405e8d429283077406089409ad30e949c88c66843307b40d1409d813a08626b3ce231d3532c66b48e2702c639a25a0ce671c4a058c6b347839962392a3a1ccf104124b9a2cbcb411d550a660638541044e1d0c3c182988b2b165c2ca80849b9739e47bb8d1b1e76377c7cb8faf0a8200cc063812700920e3c0ef8dcaa223377c7bb910d85a63d8a735c2270e7a15026b5cd6b1cd6058c71450a988a20e9c8f748399e3e4ee441c4ccd818e03046664d898242049c6c44fc984da0cd27b9c2a928413d3e36c86d30d053a762e585d30c9136e66dc8239004a50ca711ce6502ba388a21dc63b2239044e08995850cf210ec8544113822605523d0c20d16650a461548290877f35ac71481611d390d561aa8f4e86171bbc196829f0e960cfc1208f231e3e33c4ac8411386160efc0ad84eb217e1d2c9c2814320d201e40898dc0877f056c18580ad217e1d2c839879d09d63702185c155222a0c2c2758a351ee64f541df82bf1ee60efc09e87a122650c2e09e84eb222a44348888f731f924f5418583bea22304f47d593d5077e0afc1929132a21b3d1c92b82b1222219ac34e910d2832069c04191ee800300043b1513f875e4c6a89cc68728c944ce1888ba8946b44cc1948a34a26729941918b529d6f07440eb8eb6a24b08e442d4e138252047470951219f4638ec22f8f94a23b19041589020a137307484d905ea22f134ca63444f8ce6113a88ac4eb203d20e615885fb1072091c9fc820b034d444e1588348a2233ff42294f4f983a3d3a886c5fb24ae422c2285105aa9a263287ec0dd20d143ce98d815aa1af2df40858afaa1a329c496750a584260cb488650a3874e0e841ad50a1884e1084297938f0dcd427e59c8b9f06c22be2849c68724c109f62e5827c8d131a24366508ba64e4de432450018c1240042675079983a568a21dc43b08a247d44c6430b857e0c2a496c92d2115407e80f8faaa06f118436f492d925a3a942778ea2a0430374049501f9d5613c47d35013a1aa1fcc2d64ed99db22d4a7f0c5fb21493f565e38b4b06c22c2276cced917b53ad60ef81d703a23ad267dccfb19993f265e984d717050efe1df8b2e9f1f1854a434e419c6639042a48e069c873e5c7d785491e3131f67a3925701e631f26f1c4d309aa2aca698cde31a6205847214f8d87620eb43244f879a5e094c7034f4f8c2e1022680c0cb018a340279fc3b1075a1932652c065072e0e2c6524eff8d421a2c3ff82f5244d3b661b08b0e9d9b440c9f84ec38096014420042b39f2a4c0c78b42ad855a0acc0424eb18d52452484e4ea9a18e427274ac4f90e5a16b2634cc69139139de0258fc89c8b0dfc017426f84de099c2b14e3d8bca435a704cd6f1c5a058c7374d4f9c12353a1c1c3832729382e4b494be9a57057c0ae8d2a9b9b30fc0ae8c329b8356b47554db58d0e41f2491c609124535866b08e94990704f4641418189aa0602502c5e91409245e0e889169b174084a6c410d823604322cdc1231b150d8e0e783628153166c054443f877a10fa6d0c60b246521ee023887a96cb033c5b24c759af63a9c0af8e7490b33a0c70381611a95176642c8f7c861731d418545cf8b9e17642044d7d8d2a166c3704d659f1a35947974cfb84a633ea3a0c0c90e8135467cf92c51e753426533828b158d31de9d2835318ed33be1cd857e99ab0144017896506a6115a650d07120f2209a600cd0907a20f4c7a74bff8b86172c13d4bf38342368a5b1c32906462ce2473c3150669216e0f581aa8aaf37046db82d11b4102a60d080a8877f135c5a94281a60a18ca06dceab013f39e40ae8e3e800f47fc04f8bf3000e1c5c313837119dd027e003904d0ce619c43328621013e2fcc14080db077e1c5c37686270aae1454a04885b012241a46dc823d046a4ba42ef83bd13d5216e1df81548aaf4134338871711ce42cc5b14281877e2fcc313809f0502155c00387170c4e1b5c0a6929b21a211245ff46d7829a34da140c00717e63284313809f0dae239c003904d0ce619943109241075a2fcc1df82810e2e216c0578d5119aa0d24197813924ae30046fc4cd599aa4b0481b84089aa3001c1df80f88daf001c5f9809f077e1c5c313851525aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca45968a41065e46c20cacaa916f6255442689ff16e606545964e4589aa42ba711caed22fe3fd425f8b7a9c271ae434b84390d051f6e3f9872d0fb644c427c815d21b9382e32e8fb69bc70cf47dd4d9b8d1e2f74194927e80170ab42fd820d28e2091c0f7800a9b1b17cc37a4d8b8d0e4d526acc15f1afd311e1a1876b0691026e62380b9004e026c7f84c9d993a036a393c2010e4d19162fb85950c89145e21185169a8f04f4a1c4d3b83f632920e0c44103821b92585c38516160dbc20085c900f223e2414c32d218a1d2c8f38143028a391469944af857a12bc4144d318aca49745cb4d298d4e483a5fac6b317e9343e2b2856d2ba9331e54394f71519330e3f786b5264132ee305865e8a2f139c28b4cb7857a4862652c51d0c1e1ce232fc2012496197c7db4c9da0e6370264cc0f3036246d40da4c91a9fa370201dc625007531f60a0901880cb01948f84c6980ca439a31bc0650c6d18e6032863898c301946984c5d80ca3d3a21dc065087531560328f40989b01948104c4b80ca3f82622c06518f930f603292f684eb019413a426580ca09920c7c065031d08fe032823e833b01940ce4c3180ca3a3a47fc06511fd09ae032826a81270194049479380ca1e4a38dc0650e351f4603287d098470194aa4493b80ca24ea567c065159d307e032959c98330194adb49d180ca274260bc0652821304e03290c2981f0194a3440fb80ca03ea138c06504e1302e0329382980f01949b640f780ca03da47cc06511f1300e03290388bbf01942ef468380ca1a0a5fdc0650dde1a5c7dc8a6f026256725fac51d1fbe48d24b1c2f512c52f060db885886eb0d341ba4b61a4561bea593c6512a6129ae6ac8d4705ce34a2529d47510d927860e881d71d65271e2fd820d0b9926de1db85e52a622b0c90a885e85cb1a1ca98885d100e181c2b682e511e926ce30495d318b126165b58bb9165247f456a4935825604846fa49179b1a366a43ec6a10d9921de336915090cf2fd4200482da23e392a374c4ed222d1b967618e0a8cff0af4687434782fe0d1a2e2c0830b8919f61d689168cef0bc476446718146388a30fc12b1c2506fe30f81be8cd7135c86390710ca20edc32c94ef098d11161d484448cd31a9c4f04485890a29aa2ebcc1f291106260c48a528b9b1bbc60345c580da2c9a16ec66b05b914966f188668a4717cc416450b8d2e32ea1e6c0c71cd501960328c02848b0f3443e4065848a149460c850b0a4601bc4d98051009e17342e285d72816191c62a80648a4b149412245d7926a0912292c04d0096313461881611825091666182450dd2091419b8c988a43038c1d689c68a3f04e400942459832137429186710b9a19f433f86770b8a19a4372814b029e091469d898507da192a122c5d70b8a053c12385230a3e14842d082450a3e14940d446e5869221dc2e285cd0c8e306465b8ca509ba1b944db8c451e5202b40a68e2f270e2fec6308c3c90ef3064291851f0a420ec49d083488bab452c87f4523980630642ea85230dd3315460b45d58baa053c37485250bae1714123851f0352305a374c5d70b8a091c36e8c451781175643b86710cd217543708c0f126a306425e88770ce219a42ea86e118320ec44b7916c80cb01941ae851f0a42312c63445d590ee148e60c813900ca0d7433885cd0baa19f429085230cd21ba407884bb16c239dc204833719392f06032851f1922331c605852918b926de6488c2305b2317243bc5c5183217345e083ad10ee191c6c590f31b163064338866910ee1b8409c85c5178217542eb84ad0a0605540ad90fd048626dc0f680129b1721dc60c86710cd21b845e083ad0b8a173432385d70a124c6c6c54bc190ee19c433486e10b8a175c5e08d8b848e31141224bc1983221dc33886690dc22f042e285d704864a6c6c5487790ee3062900d1ff1b8109162eb85c5048a01941ae851f240130f66268c23185230f2624c47b02293116292821897f72fec62480cf1889448e0f7912293b318944ec520980de01a421652058696269c2b489aaa403312c94f8a129a7717342e28d3a936701bc03689b280af015ca9451f99a263b841128f2ca3eb3ed43ff51f187ea185c1f694010c9547be1db94388c7f3df427a8f7e8c7318e431f51e19d020e64a7351d3823e04a46fa51938c2a464a8d2c5f72349473e2fb92e126f2193269dc46f1a7538964b284529b4f38946d350e78dde0c5c87341a79e3e0904791906b034d37ae5488a8709222a226e9c5f71e4d34ee7c68dd29a63185c2ef83e10c95349e6988d271a76058c6f54d2782be057469347838f0639ca315cf0d0c5638b28e4cf751ee213bc7b750098102402267cc1e919f1470632692df0c95427e84f8ba2a37b12ac09d51b983ba075c76051b7870a347a8c3c6a126621b3a896c1d50f893b260928ec8a1d711647118cea922f10e41d083a70902199467647698d3a11520ddc1d104a6245c0dd87690efd096e308825a9d5f43ac7964def8b9644b20e2c5550389366656c91871549360e35086ad1b0535a60eb81dd03a23aba2cdc59b1ad11216332866b0909360e3548b1e9ad337bc6cc81211b050c266b4855506113feea0c8ffa87071afc1c150779e86524a259c4b3096202127a1c58f20ed36fe6df8f42a1e307bc0d14ed38732016243dc0c110f536fe6df82d71da5) (ReplayFast.packedGroup 6 0x41f431884d11066144c4038aec85cb0a14172846707822a840db8f188783179430380070b2e407c20584d10c6620c4395883685cb2d3c1a58a9b0bca17e20f9c467065e0df419d8331066e063c811844314e2139c8168cd3022a130c6eb861f03e61dac9c283ed07f21d1c74094e723c20f0470181cd09ea24a48a641f395c607cc172444389ce0cec1978331066e0df40c790230e26110c1578ae30dda119c223876b01721c6c1fc80230bfe045c2d08dd71c82042c0ae8a99036e394a223cae305ca1eec08a879d022e0204015902d2572111c83742e590b2375c76281b715462a6c5508a9909e60b92223ce591f8215240db8f550d922a8a221d40907da07cc22184670dee0452221c4e511c507ce57183e52bce216419085490885063e19d832f06620cdc38b861b0d7621fc0c7855b0aba551c0148de503e5063e19d832f06620cdc1be86bb0c361c5c43f818f19a6503422386bb0c361c5c37885631892139c42980312bce21646eb8ec5146a0b9c27a8e38888f551c014811103e73d1c69b418f83e60cc435d861b0e2e21fc157818f0bfe4acca5e89511101063e19d8331066e1aec30d871710fe1bb40c78309088e11ac1f88c5488d71c5c23593c51bc911ae01895e710b20b9c1688dfa888f1bb41f88c22849311ac003418f86760cc435d861b0e2e21fc19794450ac600a410593190492063c04081110dae540a0c7c3312632082c12486ed004a0cbc19d849f0eee14d40c784471ff91dde34e8cfc8bf3203ca90437d865e0df435d8ae30d7a1a7c332833706620cec2fc82b10dfe28f45b58aa5168e07ec0db860f02162aa43bc9141241d17e6197837d0d762b8c8118713066e0cc419d877710961c042d08993291e17e45ab49939326311c4f1484b850a2dac5528b67178215b4058884a8eef0df435e866506620cbc19d81010f3a0454669925f0eed0df6410837c8bf315b42b38b5886fb0df419d832f06620bbc2fc81010eee23de233879c8eef2a945b3860b16d61a9c142815509ba2d4c59c8979241e1e3c41745f985620adc82685f90eed238e26e879d02a91dde1588a3d167217d455281fb050a0edc8488ae30eee054470e802500463794a2247778f3a3d1c23d94448bf3185437685f9012631140a8437d86620cbc19d877715c60df45b595690e2e186c43f8705265e0d2c59b84111d8a4b3c1d783a10ab50df619d832f06620cdc3bb8ae311c623dc38b861b10fe2dec1be8b7726b12dee380849f0aba551c5bbcf4705ea349a47bcb6708ce001c5a3810b23424cbc5a948e386760cbc198877715c61c5c30d887f116734dc15887170dda3d1c04e9445173215741f8863890ff035405c83f9004a4d623bbc331065e0cec2a38777154a2a8c3808a9d0ad255a455085a106421dac23381691532001c54d849129cd1dde0db854720460cec1428bc101621dac425904d0aca0fe47418e4102ba394a177c331065e0cec026804b009e21cc1778ae311662f0447142ef866e0cc419d8b7705de1ddc7fa832512291dde43982ef11fa012c026806d00de24343bb89150e02169c47b856906411dde48688fd00960134037832710fe444c482902d0ada0c82177c873064a01a40368b7b05de1ddc46b4b7b80d201b44f287778d361bfc92f82b885df080416086b1036e183c55487790eee45047ec82ef211a013c025957502c634e25bbc04d0676012c0184b75a23e40544b74b7393f237b25b8cd3f18792cb6350906d0846159428c8aed891a4632115c5f31b1a515c1154aa9a2e20d22520c04d228d25560be834a92a703dc08b494f8c423b5a3d0c467000d188e06782fb1da516fe15d86830dde31ea0c4c18910422dea0c4c5bf16ee17942ac8b2d03122df403b945117d22aa22dfc559165a0c9434785bf148217cc0fe947315d916fe0c48b7d00ee108cabc455983122df46d58076897f06b4142862287231a1c35094e483132bb40c484bf165906261c88b7715da1ab42ac8189050a0aa415b8aa90e1a01dc1c88b7715da29040fd86110be621b48258259035a06dc5ba917316f2424c268817d131906260c48aa90c220e445bb85bf0bee2dcc3468559148217cc57686ad2a4d06261c88b770b7e17dc2e1855914820cb48528189253647e22dfc077072245945bb455980ee0e44aa18b7687232bb4356807712a625544a785e5289221b44358869103e1cac25f883717ba2cb42688a4107222dcca2a8c3516f210bc288c4b704610e46106817d0c1213b42ff88ff0a2216fc0aa80ab0bfe08340a188450722067c2b285588b7f18243568157048e09243ce8285066e508498c8ca10c66579c6eb81e105e63fba288cfcf23ce050c0a2884486a313742884077904201da0cac4d50b7d01de576819516f61e845be901b16f21a9c17a82bd0d1e01dc5968325112e1e4417481ad06a229042f994f880ef2dec5b8901b16f20bd43478213093613545bb883710ba201c03b94c316e91e865768b711c461ab45968e4b218906565768b7b16e22aa40ca8b7d1c461ffc3569463165a21a4520872b09d6135491d8fab106e04f45bb86930f4254e49c2814f1905392e09e923a832b2aa45bd819516ee1794a288b2d065e479c5548aed22122dd40e5921e832b2dec7258aed15522dc40ca8b7905ea3da47a49283065e403c74b8b2d1ee213c44624e4b864a)) (q (ReplayFast.packedGroup 6 0x178c02286c71e7a0fd4ac446c79b6239fc0b685f31daa383c79d83ed1e66178c2b180e9256e455c3af817309da13d479a81390dba214c2248f3127763cba1fac1db03aa3afc6f98ef2847f17cc79d816d1daa3cb46028c7901a20fec9c283f504ee3bcc36381cf1d7e08fc83446c78be6383c0b68ed51b6203a479d83ed1e6618042f180452b11187e1698f2a8c030e347f245f39e7617cc0b685f9a36a0d222f9c5f31e6a008c07380f31cb6057c6aa8f2d0bc60fb41fc8f331e6213d402485f9269e04546d88f3500f202e413b8da7273117e679a83991b62039c22d91588be71eec79d45e3819a0fb47994563824636c22aec0930bee50d22a9c1f512a110d66518dd8877713d47ae43578592050c349430f83f60a2c6d042ef8c1615b48b4952085c71ab484441b3835a06dc84c8bee831f146c3468ef082cb352c1738d2e8137026c04e82ef066e0cc419d81650d6a3fd44f78fb90d2e447c80a8b7513da39dc1ab8007142a063c0d98a5714c210c426a910a83670c9c187418f858229e45da8ad110121acc085843105c5059623381b31042063c04e809b05820cc419783bb02ca2af42ae8ba882cb050416086b3021610c43f087570f221f540b282eb240e10d41a584f1130910d621886c70922546c56243bb81360cc419d84e703e6111c997844315a22ed45f5902323fe042c8cf41b389ba1344410818f013a026c1608331065e0eec0d9898487772b145d48141248e44c20d9c4d11042063c04e809b05820cc414285530922126424b8abd133a2664100924b22161e943d38435086e412c3f990ef0b6e0eec8309291035e06cc6d645539042063c04e809b05820cc42a98abd0abb492c3d387f3195201da2a9c09b0d4e0274160810b0282437421885358fc21f52232c2eb0d8e119228bc10b1a5111ae09e8d36861f3a5ca3d851684931acc187418f831e02740a086f101360b041778337065e0cec37682490c2a14d41a586870aa63984623846a8aa70ac451a453586760b9228bce610f3a00c2235d1cd1cc200c42f08c448493063c04e814101360b0419b83310676092428b870515821a1c1928c8f1cc23bc46238ab909ca11aa28bc1410bca111c1a58687064a4732124c09d0282026c160833b050a080484687a50f46440c825881f2282201c43182490bca182c9fb825d20c218c431980b3035a06bc0db8565073615743e38517088e0d2a28bc6870cd22f0c3e94249813a026c1608141211a440c43187050d4e1a1c5e1824908ce437c5d2446b888615e4900424981364cbc27390231e3206dc5c9418f813a180404dc09d0662026c0c7824908d60ac426a8771118a282a235c08d02821c7426a8a910d0e54c442b8467217244c45434249831e026c04e833b04920ac4172834b14460504343910f2206218c47d84d715dd092604d809d066202342f2824928a22a22124c08d0676111a07bc0f71d15063e1778337031e0f04046409b84920adc198833b08d613b499992cd27e6108c28b932f013511ae124956908d5127e21882bf0d16546a235c09d06622a4c58782bf24961e9c3f98ca915f1092619b808d04920f0635a83c08493023419d8249088f119c2738446849309241e5c821161d0926046833b06620cdc04e82490bc60f2c046833b06620cdc04e82490bce2be2124c08d0492119c00383cb16522c1c2488ea5028239cc623879d1af205848d043cb88ce1c0458b837d95fe01cc5784249811a0df4548860b050a09244bc8af684930924548437d811a0df42338a871bd6001c3528f711ebe0b442a9437d8aee0a143058631049320c410fcfd904020504855409d85de0cdc198832f06760a1404e8a8306fa2b7c1248ae91fea1c045738ae12ad22b9430585e30aee18c44198807043e119c56e424986fa2b7c4708a8311ba0a141248627056228740fd85f3079613442358ae70d0e1bcc42e8861100e1cb42338add0d4a124477d916a88d728744268ae11f660ca4a2c43cb86fa2b7c26a8155188e23dc453424995be2a0c1428ae50c160f2c573846b09aa36d47b085650ada1b245718fa30e2e09242ad446b8d0e1794541860b050a1344379885f103e25e456d43cb95ca2a0c30582850d6a11ac26887a10dc61b9c34283ca88d72b7c26a8155188e229c7dc879c86fb0b941be849515cd0df65728ff315d22a0c27688e111ba0a1426e837d0d0e182c83e8ea71ec205542be857b0252453462380b31af5111e003844286fb135c56d42e589ba07ce21184e70a29027619b832f013a07cc1728447092a119c1be8a39169e2d0c15e83290be61acc347843109aa2d821bec6b506f9111e0f9809d1fea1ad419b832f16ce0f06233837c85cb027417783370d6a0b921bec0072b550b963cf95ab0762447c1ab41f385de027419b818f8d6a2dd204ec33706620cbc19d86ed031e185415881f315c61c5c35d887f05ca15742b1837d07e218e404e8d371982045a1bec6bb0c2a158c38b887f08f622ca172d54708ce00a438b86bb0c2a21fc08b88b283e7063c158833706620cbc19d846703e6119c2a3902306fa0cdc198832f05ca06dc17a8f0085cb2a6477d8a9683e72a8c51d8b45036e183c0fd8aa90ef2450415e9234831f0df4198832f06760a140c7902315c607cc1e082e48887137428943c18d623c640db8aa315421a1c2b685e50c0e) (q (ReplayFast.packedGroup 6 0xe6c335804b00b6030c0278041009a21d447587d312ba375a1e8c4e3133e400412ac3b712f508e60108051009610041e88255047201ac034804f00960134036806f09d237e470490e301360cc411f841d08220624475841b116d1076027804b009a260c47988bf0837042c7c343d1847201ac034804d00da01bc49c8ec309d2263c6fc932312090e1e4f281b71229095e028804f009a3e64837845f1c8108e612a832f04ae0f441c383d1065e08e443989ab1d861884274871913161ad44b3807313bd08e61978239009e487a1e8c32f04ae08e4439804f13ba487c4654239865e2414439806d00de188438c86b50b5221cc486823911f90e1e761862109d2139c38c88bb117e1ad445b8073119d095e6108a5d182509562738ec2847315b47c240218042095411c82571b9219cc33a86ed0c4e01ac028804f0082012c026805b1c5a3df47868f7b01860e3420d8dc70f9e00d408d8387189e3e140e985cf1e99095e6ff8873009e0f4446e82570d0e277c467921f12190f46028804b0bba16f212bd40510e623740278f0d0e6a23bc45d81b7131508e612a802100a2013c02582390b7a25fc1d98c210be2236c12b8a030d0e2f0c02d8c971e1a40f442f4257809601442de8c2111b625fc2f885dd0766185c5eb89f3115a23ec4eb860f0d1a223c4d186af0862199c3f887ef106a44f410082bb1fb6253211cc0211efa01447bd838d0096016c061804f1e1a013471682550c4e010400f806d1b8e00d408d8257083622bc3e681d1039e44a411f8ee127b6068c11c8d1284af01447bd838d0096016c061862704ae1f3c5a6841c84af013441d8e2c84ab0084ab4804b00a216f461088d7076625ec30b805b00d601a4027804d00da01bc7168f7d192e3c3412b82552912228c78885f51a261ce41e887f302c6132a199c8c3066624c2481c4d718f923ee28d851d1391231626e95a6860f07ec8cc42c38136192a010c02100a2012c30b85bd05860ecc18388c50136012c0268a0312fe1a1c26b833b1786215c85c846b099523160108307009601444338593118a25fc4eb888f0d1a1cd44d148c58096014430b809b05850c1e02580510c2e0b0cab4809b141100860258051009a008476186170b7a0b0c1d99569060e27f493b86a110d2421c46284e3133e4dac09e817d1a6d2316025804d0baa0cec2359438860f012c02895690c2e0b0c18392770d0e21a439590c7118a175492782b1110923160258051110249dc435880709ba05f4596430792e6431c84e870d0d3e2c92010c05117ae0084025806f10ce16f42c983b30bba0dac7fa888f060e23ec43490871206431c462490389ba413a47dd09d0e1a1aac4c5430792f6259c4b081890d52183484e868d0bd610c4434935f1d6253c484382bb060e4dac93a891e91ef0d2c77d895891c725ac77d898e91c3007400d814691bb013c02586190505231e1db8d14918b25ec447899f21aa26f2459c4e3134522b6028804f13d21874926487f80a201344f489a30872347a431d09909d5212e2528a408fef1854439804b00da0aa419891a68b9f31743fb4405865a0cec9b78f1f1e461012240c1d1052904ce96591eb0902114205bc6a126761542009d25d076242640f486bf0c3a532421c94a5026602140098401016e231a009c439294a04cc92e84a90d7e1874a6483b1213207a404284270026496c2e7869d01ed20c686a83b703f6416240dc2f51e39203e24890d509a61fbc85c91070ff256a494b47e38fb621823e3c86327d91ed635982a389aa46ba0c3c5fb0546554c0c382428f4b1fc44368ca7098d1de63768331115a082414f87d11d7a090a3bbc129019631023b8c14119521ea4629427f8c4a09fa3abce2b02c635b231fc63f1d3d1d0e74f90811cdd1cce3d48ca88e3702643e844739dfe1c1207bc0f708e647fa380c4a9000d1b5e2b291368a9f16ec9b545098d3a00bc1b38dd288b31a5c25d8c1b08a24f9c65993fa889f1994227405b9ac6016c6a18459029219c46af804d0672382222ccccf00b6350c3388d5f1a460b646a284590a9e1c04063902888b30b646a2854f1ae20134697811b01d201446b983658a4e0d366c280fe80b701446b9804f1a96007c036816d0dae35140d1854f0436149c38d8ccf08b2348c0ad87011ae20d3439981d503a2016c6c0823f079e35dc1b288b50a1235e2399c0511ae635c41c5804d25ca34ba380c04f1a9614e46c081d50e011c6e36b8d450a9e01b400f81a3009e352c11c823f03a2032c691804d1a5e01446b98701195e35c2380c0511ae6013469785391cf6360236bc2d91a4519c669182d31ac50d960e6836503a2357c11f83af01c6005c19b8fba86cb0e3c0e980550ce2350c09180330e621ed489482d70e6e351400481ef014a086c64681ab1ae2149c1b246c783a60b9c4d0461f873204b439945558c2e4dca1c3c047120508fe11f861f1d1907161d281c50aaa0e1a250c12b28cd0dd6250856906e91206240869d1839187e7968db102da206c30f8f248c0307b49588695060517ce1208f1f1e461d0a2f1c4392151158e3b082f90fc510660f087c487eb4aac9ee423f82da17cc76a8f3b07da3ccc30085e30ac60fd479b8ee3047e05cc681876307a210621fac16d0be630141fa814d1a050fd62f98e0f02da3b5479d8db101d23cb41f68f330c02) (ReplayFast.packedGroup 6 0xace24880410d56008420582b309ee3f743fc42b3804213442ea951d2411007e447841b07b6095c4de8051009a0d7c241848d00820084205804f003a006c00f804b272a0e0c33a82b30e96235c1c383d11c0a05846a4441b809a0d7c025817d1b810f6e1af884b07b6010420d87ff11e5106e1ed90c712b10f6e3788051009a0d7c241848d0042102c02790990baa13dc7fc80410042102c84e85a312cd0d7e02780410e0e0d7c0be886307b6095c0b680210816175420d84fb0ff23ed4388441b92b23aa44d543db86be05f412b89bd02da008420583db10de1cb42ea84fa87b701043ff891487a313f47fc925286bf138c199813d00820084027801d0036012c904909904ae051c2ea90a5111e0d7c4fe897b1c8e231a1afc35f127a277a1afc6a10d0e2922199c04b009a34da159c915128a0d844fe425780421a6c37f92088473012c02680f8824b400c38440ef8c3a0144027924c808303bc092804083073c1c1738f48824b05f400e801b009601342738d95065e051c07c411f8862265a020c04101de0084025804d00b6047c09285031c72058475241258082047c025804d1b81047e07780210a0e14347d3404181de008421180ef09ba1234026817d023e24d4020411f8a26012c02d8051009a02fc75088b2808303bc276817d023e280c092848d10f201ac0288041009a01b40c18ea1229a0be418191d0830727d407784ed02fa047c5018125091a21e4020806d00de21fc02c85470ada4b8c2d48eac824b012c02d8051009a0e3c83a8e32823f0494347888f1346246415e811e824b2084504411f886225fc33387ef296e22b2077c0ef030621cc092802108ce047c268840b00d601b403795690472130c2d383d1056626ac9028256856701bc439806d0b4e0f44025805b00a2013c02682b306be390420e849112e60ccc4e743d190e6012c02d8051009e01344cf898b130e0624720833382c647a211cc04b08ce1344376805b08161ad434b83711bfe0f841af848d0dbe15943218637047e07e411c899f1306261c0c48fcd23d21fec61242398096016c060846706be21cc1e88493066627944e9897b0bda43541db87f3194a08e2199c87307b627244b090d5076e17c439a87f50fe6329432a91031fc60cca1edc051009601343468a8f22c614ac39a885710c2075c85c872d116244c469584fa86bf0d7c1e884f70ff6421c39590d512f62a3c4b043d1937a256464289a686bf267c4c185a30311060e010812508ce047c0358183177e112429e4183824a047c02580210bee55a4439846709a21bb402d840b08360d7ca048565047e138463082b303f2060c4cf89830312265c2d185f11f9a2d7c3438497242e1264424885f0d9a1f248cc81dd016a26c20c1c18311ee26f20c1c04b00b601340c1897309220f4471c41838096016c027804d21aa1fc485c87c90ff213ec27b816d02561074247818313620f6c42c822710f51386010811f024a014402585f72ad20d7c439841b281208fc34e84670c421bb4499941f0ce613841218c4d0fae22144468889101e226a270d3cf08a90d7e20d846706bd106e35a916086bf1344439804b00b6102c028804f009a0acc720906f083a0d7c20d441d937a267c24889fc8837062408588ea86bf0d7c4c181611f9a42da1afc10b1df62432159c96713ca262c77d89de823f0084034806f085a119c08f802108165474025805b009a25ec4de899f0baa435471d90b902c243b211cc7f711ad047e23382390042452c028804b0c42260c43989ab00d6013c00e801b009a047c1598bbf000e1b447d589af0e320f8431e889f18d2051a11cc46706be062426c85f104710d7e010914b009a38ec0288f950816117c27b87fb210e012c1af805a87a313dc3fd908706bf058c898411f80a2013489040ef804201a4037842d07a2282434780ef138a047c010840b22de25fc1ae8ef52089047e1e88a090d1e03bc4e285650b26280c4bf904510ba201cab7891881df0f44010897f1412271426a89d7151e215c85c885d100e217c3e4851b10f2012c02d840b00a2013c026806d00de0edca0389b121aa0d7c05e89a3111e426450189e90b4e1a8c2b486cd1c8203bc78d811f0d8d0f464e283d109c2007c03695850cf222ac0d189d703323b9a1e8c4d312fd08e6025805b0042102c027804d1e2e38ec7c088a7113e058419d81490df208fc7138d18824b4824010c021024a08e40be882113e23b0c27188c511c61c1211cc021047204942d78604824b08e40108051009e012c02683d10c0a134420d841d024a370442c8d37027a218c4408fe91c7a0e1e1c388d6824b08e41e886050096016c027804d0296053c70490e306720cec0618da719ea08fc09285bd081e105c4ac45bd8096016c0268feb19c2058c672441d8c0a012c028804f009a10740a58e090676276220ec04b009a3eec69b832d11c1106e025804d083626fc762441b80961814026814b137e438a1e8c23900d601a4027804b009a01b4037817d1b823eec42c8d3710420f4450484e31bf2268c19688db123206dc456897f1df6280a1e8c04b009a05f469b8fbb003a006c1e8832d028d0f46026804b02fa3704271804f10b2208469b813d07a2182402d841b04a622ec61388b68837012c026817d1f761794ae6886d103e3b14027885909da08fc413833703aa)))) (q (q (ReplayFast.packedGroup 6 0x3a5c11f8087014600cc0ee80cb036237947b689110aba1cfc276918f014a086c2fe86f721b21dea12bcf491a2200cc11f80c703ba10648708f7907160e3c7b58f7104ae07bc8bb423da536324c11ac235047a302a455c3ed1eed09ae7a48c9303a607740f08f071e5609ac7bc48a38092015444fc3f91ed9226e06480bd111d224606680bf111f3dbc446c3ed1ac522267ba888582963982440c38f072a3db41a98f6a8e831d049544819a252206243fc6bd21811dde31386f68abb01241c7877680d707ac03543df874e03742aa855d26e504ce21c8132831b0d4c1f38531279606341ef85de90f7023c0d24879a85200b495d4875983e44da439c85f10da2c9c83848598c0e4cda426cce1199e0584675484b89ba01ba422c7ed14cd133607680eb099920be27193469053254c8ff92ca902710f416486828fef104400e47d9851632823e7c217028a0c723e6c4d300411ce6766944c892b12545a98b67058a2d6c5748467168e2ce421890d5232a1fba38cd50301f60552209d01b10421c645b5840708251c6638c8efb08270424209871f90422d1a209c739082604245a244138d0e0cc4084871f21662cf434f84d9242e217442b8861100e42e4396841309b21f340104413924a248412684f909f6126424b841108263be45a182a9047d1f3609e816d02be43246b791ff07da18fa39cc4d709ba0cc47c0471997d22dac5a98109168e124486a87ef220e481c574409d89ce490404e9164868f1c6454c8347152e208477d8aa48e331c644108aa48c37186c37686bf09d20e14009836f0dee2c2a38cc7390e322a843358a968e331c6454d84e30e322a6c0be85788e331c6439cc467154d1c663e68a9d0e721c623e6c34708b6569442e8857100e3ed484e8a9f0aca55bc5414719a9da4122388c4dd20150d1e55187191fea2a943888aa7096e2a0c19a83471542512439cd0c7152d0d1e0bf8347281d1c665518ff5154a1c445538a9b0e322a84ae688690e561a3c8228a968e332a8c388833515462a6c7fa8aa50e222a9c7c18a830ffe21a43958719153a32b454b4719a2ba13aa388c467152e1c44550849515362a642f384d321aa1fcc4308ff51f622a92388ca99152e0b1454e8ff5190a2a92150c62505411bfe30e957a8df3076c61446f181f60542368c1f5002d012e0258e908d8f137c1d7948884eb035c13a465b8cb61984916469b9bde1654847467989c6004a322c68b0d422f2a009c3850025190e6808e89018e33a2302c2b7061d16c61b3802e88b3135434385b08037006c22c45ed80362dca284c01b0a11175e00d86448017006c00545d5803620a22e6c01b112116f600d89c68a43006c2904595803633ca2acc01b15f914be00d8e248a5b006c83b450f80363d0a259c01b0965143600d8e6689fb006c2ca44f5803640da270c01b2141118600d8c44855b006c156441d803636f220dc01b1089067600d819c87b7006c47f417b803605ea1e8c01b1d710eee00d850e870f006c61b434780360d1a0bfc01b02fd0e0e00d89f886bf006c2e6401980360062167c01b059d0cce00d85d685bb006c16e4311803614b2187c01b08c10b1600d884c8567006c4ea428180362742139c01b1399095e00d941684ab006c9c9424b8036092a11cc01b1381055e00d89ba828f006c3ec411f803609ca077c01b1371021600d89ac80ef006c4cd406f80362602036c01b12f901ae00d897680d3006c4b7405b803625a2028c01b12c900be00d802e809f006c042404d803614ba025c3bb1eb1010671c8df509ea38d2010c4ed2262132c1db8076803f17a4187401d8c120a0200dc01f0082006c036801d12723044482401d80a201a40be804b009a0cb403783be8037006c00e801f0082047c800401d80d6095200dc0410c12014400f86ab00d205f4010840b009e007400d804b009a1794838886d103e18cc1428279065a03ba028c041003e0084205805b023e051c30485e50cd6204c45b882f00a218ca0a3c11f00b601a40108423003e0104465896b09ae252208fc13d00d205f419940ef828e34da02dc06b0082235c308801f0d561c24434805b128a3f6443680690042108c4f8897b0bce197a02dd08700d20084035897b0082007c355817d0036012c02683b708624dac26e813d1906055c1f583e1122a504c835892b13a50146025805b003e01a40108051009e01347c382531e323c3c281845f1e29007e00f806b133e01a4020802108460624335898e80df0084027804b065a084c1f5828280db0084211806880d73fcc034c04b009a007c020870709d603bc036830500d601bc0348df91ad603e419c833b0472047c7fa86c3009e06040a0899f1a6a0c447288de71cae3974162907e81df03bc12b80410472047c7fa883f1229095e00f88ee81df007c0208239023e3fd4077899f124e2d342ac40ef80821ab400f870709d608e408f8ff5004203bc205804b009a042c696825713ca16b491d84d50e5a309212bc041213a21a4843804d003e1c1c275810b009e38140db8e290472435445b832d123d08e600f89830082047c07789ab1fea26f484e8869210e199c4ac411f8082007c08f89970d42095c4cf868713061c1c010840b09aa477452484fb027a05b42758238823f095c020811f137a0d2c2ea859e823f0acc12b89fd00821aac00f811f1311) (q (ReplayFast.packedGroup 6 0x2f40b1823d1a210176018805d0292344406488ab1edd0176018805d01763dc46e28e611eee018c0a783ed23924e2a031c0311a22032407340318176018c01891c9231e034c6b1800d1c3e058c442403181a6003405d8f711c3e04bc7b6845f1b8a04d401880e101d2046c0228737021a03647b5413581763dc41c78f6d025f0f947bb40d381a63dda086c3a70269034e05d8f7106ca018c05d83f91eda0fb47b7918f2392052c06980bb1ee2003470f845f1b8a046c01a80451cc2053c688810d031a020c1d581831ef202e401281bf0e521ef40e1812f06ed06fe0ec826a831b04346e2800d1c3e321c09ac1cd04d604d40274183849a003470f8dc5023600d402283ab1ef22d94795826d1ed104360068e1f1b8a046c7b583cf0e81018e03180bb1ee2003470f8dc501d2046c649915901fe0e641ca839d071e22043a48f6f1ed63de47b685310eaa0f9c086818d1e0e0b9c7b48f4904ea1654018406381763dc40068e1f1b8a03a40228f7708be3db403193990831018e0068e1f1b8a03a408d80ff0ea61fa405d8f7108be3db47bb845b1926018c25186c303063a5c0df8f4929fe07740e98f2b1e0e0fc40e2830904c218e20dfc1cd037e3de40ecc1df0ac506fe09a800d1c3e3714074811b0b2a0e947b783f904aa358c688816307ea22220c1c16d01763dc40068e1f08be3db40f08f76817701a40358e97025a13b40068e1f1b8a046c01a8045006205747308f690ed608fc05d914d00d600340df8f6f1eee00c41c6889e817707440eb8f071be63b6a035c17d00d33ddc0348f6f001a387c6e280e9023601ac0c181d926de05246b18d1107ea02ea0ecc18300d601a47b7800d1c3e3714074811b006a3a5c0189421047e0fe407f8f6d0e9e22640e881d71e0e4c6476d4183801a387c730818302ba3a5a0ded38502a1060e730806b00d23dbc0068e1f1b8a03a408d804502c6358c7b4938506760ce468883f9047e3d240648f6d03ba4eca035c0691ede003470f8dc501d2046c0228183037a39840b18d631ed20cec19c8277047e369c067873701fe0e24035874e837b060c0a48d1102963dd40068e1f1b8a03a408d80ff0e9e1ee40348f6f019204dc02283f51ac6034c1fc8f6d071a0f1c39b8f6b039a0ea4027418380d23dbc0068031001a387c6e28e97019a0934074811b008a03fc3a791570f021d7c7b4817304da09dc11f8f0703a2562420b829a80d7003470f8dc5023600d40228f4922ee01ac11f80cf03ba43849eb839b1ed621e47bc406980d20dcc7304069837e05240de8d11075a038409b804f039a116c0068e1f1b8a03a408d940b0c4e03fc3a4874f0eaa1e040868069047e031c14e87d703da078c0c141bf801a22ac01841bd875a003470f8dc501d2046c01a80451eee076409b92c701c205240a5804f1a2206f402681cd01fe226c7b6874f0f8a1dec12b41bd875a04dc96380e1009e1a5c63b835907ce06f429681bf10850dce0068e1f02c622347bb43658732039a11ec1491cc107861fc803083b30fb4018800d801a3dda096c0cd025a3dba097c5491e0d04b606580c5017e3cac688823d1ac5036607f87490f7a23b205dc14b1ee900363dd80d9001a226c688400d81b202ec0068f6c81770fe46b1805381861062006c00d1ed61be47a4838b01b239846e280eb1ee2014c795812d069a149c89282d71db5003600686f91e920e2c06c814f1cc237140758f7100a63caca1387530fd202ec0978c9303b23dbc8e480c30f66358c7bc83ab20610766283843b10a9014e6e2805300ba2504067888e81cf0fb47b740d99ee2039c688838b1cc2371407586f91e9204b406c8f6d00920e3c39b81dd03b209ac7958edb1ed60d9489240d987163984075800d01b21be47a4812d025e0fe42ae80550e6e07340f089511ef1039e37c8f491ee204b41c58e61001a04bc1b98f6d0aba4f940738dc507ca3dbc3a083cf1ed6228c135873686e71be47a48f71025a0e3c019804906e643843a7838b1cc24aa46e243738716398404486f91e92003409781dd03c209ac7958f7906e608e47b746f9801a0ce47b4447f8f2619b4332847f03ce46d462485cf00524f322b1c33d1e550e2eaab800c86e7370c7b5400d801a1e7474b83730f76463c730815f11190dce006934f07163db41fc838b1eda158c7b8855d1d2e224402a83728ac70e2c7b6939b1cc23a5c0af846f87f2358a1c5c7bb1ee20e3c74b8049001a22449a783739b8a0dcc7b8426b9e92076413543739d2e00d4095914d1e923a5c095856302e5003674b889108b611bc23d8f711eda04ac024838f1b8a00d400683731a220e2c971805884d709ac76d438b9ee20e3c0248e97025613b48c786f9231e0fb41c546f99e92371401a8f71116a3de4a7f81e124e10dce2378f7108f63db474b889106e6463c27883ed1eea358c0a6815f1cc10dce7b8838f1d2e04ac22d914e801b37142378f7108f63db41c78e970256116c37c849d22b21f7c00683728df339f40988dc508de3dc423d8f6d071e012474b8891231e13c406e8f75062205347bc8e6101d61be411f81df2b111be609880dd06223de46e28db90df23b6a3bdc2391ef115761cc841987ca3dba1c5cd631d2e3d2411f815f00623ddc730838b1e0e094c079938d1ee2358c0ee8e97025237947b6838f01690e2e079938d1ee2) (ReplayFast.packedGroup 6 0x2b841be8ff508990df620c8b1b08762c2458b846706f9113658c848b28a1110621d8b0908322c6c31391091626110458b85a10ada3ea4248844588ce2bfa220c419243a2c6a21dc419163610ae0be8446883310ec57084192b16284ca8c842a887742d420cc419163110ae7fa8b16885310a43a28b1688534b3458c868715e21cd48638aff213a40ac58944198cd62bc220bcb4d15e1102627183850cf253dc24192f506a110162fa8fc687fb108c27543fb9e72075477743f58d7a57421f3cdc705b23b821eec30f0c990f1e098847e87774c448c543b5a16227bc27283ba87570edc269841129ae1e921cfc85d10d63f421c5c17f0dcd09f666b82d719ed09ee2e1827c834f479c0d3427984f20fec13d424b8412091c2e385f28463440476382d91e89061e0c38013041a05240a790bf063d061e0098187041a0d5c0be81490156053c978831f0d0219b460d8cd512124b1a0c3c013041a061c0a4831e830f004c0c3833902923f3a0c3c17d0cda004c33a820d0292431418e93850bda1b84125913f03de3fea009c20d04824d0c78f950b07160e7c0099043030e08c409b83c7029605e418f852d0cea448c3cf4231a686090411883ab076a564419f831502a10ed637780050d050eae36d8348830f061c0ad42318daa0d220c3c20d04824d0c1e38013026e410ca858f1f030e05e45d9418784ca004c1cf823102f20834a858e2f030e101418f4231802612dc1cf4013841a4d0c12082312b220ed41069343048208c4ac8831f00260e7c1c5950b1e3e46ecac8904306a21bbc34b8a6f0226001422a8c5d183a524c6a88e4325fd08c61a4839f041a21dc18f93fb029608c2009c39f00261b9c1209343041a0eac1e3d591076b0ce47ed43ab873e004c373839f07160834a859343048256441d5820d063e46ec221848502250eae106934300260e7ca858f231e3e137483c8d410d2e1b7a009d343048207bc1d7820d2a1616941c58f230dde4ad47ed801302f6502a009c4430dee004c2e78348802700140098112874b44346ef439fa2220834a858f231e3e4d0c12093f92b223f6c18f83390e964194221954d201241cc2c0438b9e3e0cbc381918486ef4f5481a84d3174505fe0bf8377281d0dce0bf8373096e134428c8377885610a4026412b8256446a1b9c4b709a24b2cad9436f9d32398c71042ad855a43d21b5c0cf018e345a1b2c6a509221f6a1acc14124f6065680b8857217206521a0cba710d23f642d687f30cb50cf62188c3a84e71ad48c04255abc61fc43fa91030cbd09261d3844e83b30c9400641c58c2e23e2060c1c5018233fa0e2cd4d018e332a0c7ce4315c503ee07d838301f639246ff40fb82760d240c789ff1fea189c07d8495058a0bc417f830103b207142058273049228945188b31165e1354480424989ae095444a824910ae198485c856e84ab0b1419e868f1be22cfa124c4d70d1a22546f8885f0f92501c1ae890101e228ca0e2c2f113fe406c07d8347027619342b2858915c60714512923f15b507160c7813b0c9a1b748c789ff1fea189c07d8495067a503c59e868f1be1063e4ff901b01f60d1c09d8ff504920d2417881d90306063c32685650b122b8c41e923f102219848ce8a24831f04ec0c7834881f704ec1a480fb031f109c0e240fb831e3fd44ff813b069207640a083010d6a037c32686dd0db20c3c07d940f146903ee4968783029a03ecad880e4849313444ff86b501be1a5c38c41d98602185409d81d8831f0d0412484d1058a3fd426a84d7067a09540c4939f031e2bba1a0c24909a23fd4162901b067a095429291750f461e9c3f983410312134c5d44341abc610c41db8b8f232a2be2124c341049205041ac91750f4e1fcc265833d076e06221acd01b1fea0cf455e4341a03605041a0901707ba480c54243418be20edc48142499fea406c16282490fca19841608341076a2a4a1a0c7e50caa3fd480d82c51be209261248af923fa2aca124c2490e4e2a12124c727155a1a34124433d8d6a13a44994255896e1c920eccf8f21ea095406e8310837f050489a413b856e0ad40ec813b0c0a078c37341878cda39a209dc081037e03a415b82b503b2078c28586e70276164c1b5802b022d01f630c8186803701f400d433b824e1272184c3371bc508f61fe823c825b1a7409640d98106036214ec68b17b100b601686fe853701ec2e242758c2a137a135c6ef1025004e92e909903d20e14009861d081209dc0e186bf06de01e43e04265868203a41a14261889a111212bc0c11fd509561588838847b0354132403d80b600f20b2c1651abd078e25d84bd009d07860a2802e83b30adc026859d09764f9c34b81d906020ad422a839f056203a44338f7329a9076615b81c5884201320dfc2b71f7201342ce80748307060c1948325143906361948a22830728b41918ae8826b15b426a907c825b0da427e950c8177555c05d40e981d204b4097c2d3001904b619e833b1e99043656c8329143503d61b48cec81d30cec6e340e7a6320a7c9b840d98d3a0da49e3943081a719b463840bb86360b248ef40638222045422080f512750176272887e80a70fbc13a40318762319a006c031001a04b474b400d81763dc40068e1f00ba3ddc22f8f6d08de02ec7b8800d1c3e017422f8f6d1eee014c018405d8062003470f805d1ac6))) (q (ReplayFast.packedGroup 6 0x17ec7278ae3068e2cc451880b103f6246a2fccb3509d210ac59744e98e4a0d3c59b8467031213a42fc8b3489d30d3c59b846703121c9422c856509aa1a1c13a8adb146234f48e1924e876b4b1c0748f3e869f0d3c07d8b34869f0d3c597872509aa1a3c41b846703122b6c51287b4869f1c9402e84310312242438082730e020d3c59784dd07690d3e484858515c6159432c834f10be135441b434f8c0e43ec2a5836d09d20d3a484c7010d2e1ad4376842f00c6158603a8c8108a9018e218818880bb1a5c56d85611676406c85889ef068e159451282f1060248fc0318ae300ba16140c48b310d661aae085892b2935158625b86970c4e15840c484391f721ae42608c392bb1158635592a110d62b6c25b84dd02fa1464221868f186a49f41f28b310ac22b8a482cd0f29a1076e5b68b6903b62baa481c4dd02a5202e0be84dd0a32144c4f383fd1206276a3c6c16f24e117b62f687de8ed339e471f81631afd18165c184d50e7516968078264899b298426a865a87e705f4a0741db8f8a1794313868f03b6134400284dd2a622cec5aa885f10ba16941db87c9100e0f5446c946106ba12343b48b5c83b71f1434781db1676133442e83f2899b0bd415e86050f8a1a3c3c4880705c255bca3081930aca368c5ae43f397861f120edc7c50d1e076c24688d910921cac5e18b3a83b72cec3e2868f07e6202c3c681da87e71a9c17a87c50d1e0b6445e8b5d0d3a114c8f5842f169201cc56191e516a9076e228835d0f8a1794353868f1296202c14e885f10ba215c1f981db0f92201c85c88d9076e135ca0384cd082a4e62481c43902aa4b2c22885e306a646ec24342c38c2a0b0a021c04322290ec61d88139009d20863a282c123351d5e2098b34882f353c033862d0eae105a086c8210219060e4108182836720840d948ff9042576a47ec821232123ee410909e91f320846cc45459042151247bc821232d23ce4108ed88dd3208437448ef904228d2475c82116c5238e41094c68a4b2084292437790420dda470c82117bd028641080a091bb208476848db904230c246bc82122a92356410957291a320849cf48cf9042391a465c82113ed231e41089fa918b20845e248c39042281a45fc82111a122ee4108be69173208446a48b79042244a45ac821121d22ce4108b209163208457448af90422c1a456c821159522ae4108abc914720845f248a1904229f244fc821173d22764108bb8913720845b5489990422f4a44ac82112852246410893e911f20845e6488d90422f6a444c821152522164108b2a910320845a9487f90422ea243cc82117dd219e4108b2890b3208456a483f90422fe241cc821170d20be4108ac49027208456c47e390422ec23efc82117791f164108b6e8f8320845f847b990422ed23d9c82117c11e864108ad08f0720845d1477b90422fda3bac82115011d5641088a08ea7208444e474590422d9a39ec82117d51cee4108b9a8e532084559472790422be2392c82116711c664108b948e0720844ba46ff9042293237cc82114311bde4108a5a8db7208453246d9904228f232fc82114e9196e4108a788c072084301465590422e3a31cc0c722a5188e164802e8c0b20845b78d9b147d155e0f39064817b021c05e873d014908c611885568b9b4624838459fa37e1732172c82105ca28b426b8a1e85cb208450f859f14520b94517866b145907064179099070a138c0e0459f8b3e0b140be8a228b3f20841628a2308460b945178a2d09ba14542718a210b3e231451542e5858a288c0be860505ca28a2302c2c50856288a162c60508ce0b12302c821145a1354517862310ae2a3c50986051442287c33590c714524274a768a268c4720845168181143a135485c8fb52106494c09e90c5141518164108a2f107e28b2162c821145a28841628a290bf228ac26a86210c0a208441b8a2c8c0b208451684d510ae42e489881411dae28722fcc4d50d0e1a9424887e32a610b165108a1f104228b477d873514561a341628a128be7051434945ed9042042c59545c58262307a2ddd0d50fe20c1e2fa8ae3060e11ba2d2ca691675164e024804508d116063ba90988adf07ec8bc8c09045d158e28e92f28abb12a48f543ab8bce0eaa285c6a30a15153e3048c888a6330047ab8f508a1715b442c4507900e1e24ab7949105390e2e45c930917924a3c17c862282ef12dc211838b13ce23140bb830e89cb057c72b44bd86520032251c1412285127e15e868b0d4e042c2188d290f22421c2a7915a892b1a9421894b92bc5122e352849e890b05f422142b380a20aca23fc077284111be209834688bf42e421895e30b761cea227c2c108624034af184312969113630595ce84ab0edc12a42359aba057c748408f811e08d470e444580da144a220c11101e6055221dc00f0e5110a68ef85f888332e9c1a544179cda39943168e5487eb3b2c77286c91dd50df61be844116310df61be8b1b083211121bec3f515c20df458a842903022c221fac37d162a0fd458d8429082d0fd620c8aff06fa0fd458a4417882e2c2220cc441163210ec20c8417163510661be8b1501f62c5c220841916310c9e193800c88830df4ab48b1488772c241be8b1508764b3458c443b86fa2c542148b1b083203ec58b44198d0e1cd4578437d88322c6c3d0841916361104198832f1516) (q (ReplayFast.packedGroup 6 0x5ac12982ec824301c43ce810b21d2094c69640b3803e285c45080b31476048453f866b149504864508dab065e048417240b38e3a228200fc01f01660a2c56b8a9113522162064c337047d02ce10d823f01d2032405993850ed60542059c6270436007c11f80c9001a0cd40748cd3016634dc978811520823964194886703662162059c6270436007c059823f001a03a4669814d036221346e0822109ba13ac194886710b220fc0d986ad20b502ce10d80b3047e032613286272a9a2f42059c369003e003410d85e90c4e08fc669833708820ca443388cb118e216441f81fb0d5a429c650886d20b600740ea904b035a06dcae48dd710f202c4ad6895d1fde13b443140a786520c8c44d408b83f6182c14585e917ba1a3ca2d885f26be08ac8bc904b103e195c3548197045e096c50286330ade4f6c40c8cee803f0a4400f80a701661c7404540b38646007a053c01f06461aec00f83050522086c2f4862728a21512045c01f060a0a440fd828b0bd2086c31388670a8a459c82b401f8166007c9e0808a803f0a44573837310be188482594c515c61aec00f408b81660a440fd860b051636541a585e908122f74347832928b6217c430822b191e45e4825881f006e065c2b78835045e2814319808b0192029c1cd873f0f6e33bc03886af298a242c62784d509261f6a204c07110ce488cabf437397ba226a148c0b3152221646ca812186964f0403884d50d661a3ca9882bd054502ce04d832f047e0a2c42c8327068d01c60388b4503b22272038c291113a1a3c1b98bbb065e01c452c8fcf031204f482290510f9901c6148889d06e62eec09a95d117ba215c85c8b050e0a001c19789951322488c0388abb218a04f444e84d5004101c65ee885f103e412c8bc83290bca07ec305828b103a516c0388a052b9253147b38e1b0c66073c059812127bd0dce148889d0d1e46243b6818885230dcc1a58dab1776255420482910e09102644e866b16f10dce55d834b1b562eec308889d06e629640c485f109ae19ac38290bb0b790dce1a58dab1776518c44e436981d208fa177d1bb2b3646d20d3d3f9034d0b8e3338c650e6904d61978134858b324406d41359b2a04d20fcc743250a382209ac6b503f20d2c1718687026a1aec35e8675065e1d2c7ed92232afa0b1439a8aab09122e02171c1f9026a1aec35e8675065e0f2c447874b1fb6488c177882e858b1cd457741f986d207e41628373026a1aec35a86bd0cea10242488b1f0e9637ac1718af688130cbc7bf41f98cea07e21b9c6bd0d6a0cbc2d243698d761ad435e8675065e1d2c8f3831b2446072c315900f2596052c1a2942106110bbeabe848885c717d441841358d7a19d409a83691b5629440fcc32f230904d617186bb0d6a1af434f8675065e46141b9813505ca296452a8a5703f24ca450741f98ada1794a9082ef036e43ec47a884f09de463209ac6b5065e1aec35e8675026a2c145d7874b1fb62aecabe921e826b0b8c1b9832f0d761af433a8687026a2eb43a58fdb06362adc0fc813d0c16111209ac2e30d0e0dcc35e840909062a1c581860b051604d2241c2e306e6102419786bb0d7a19d47ed831b03f255f409e8483157206dc26a849b8b5e3c22241c6870d7a181c222c4d5136e0622204c67526510dce33a93290cea0cbc8c286bb0d7a0da41728a55141e06dc24d957d1e190da625e82e38d761ad435e869f0cea227445787e3065e461437b868b11ee0af417187b90e96126c8f38265115607e4abe82190c1e06dc7598f030446520a171c6bb0d7a1f8c45786b5113a1a7c2b686070bd252848d59337097e22aa0e0c17502f204b427e8bf3009d04ce0568b3280bb2b6c392809d16761ab402e8b310d1a0b8c1b4809d16761c94171860900ba2cc435681c115c6159c1b9845b09c6129420484d102651026547852b10be1efcadf41c185c6189c02e837309c60e1492e8679213207041d7848303d2471c26e8425139611121b9c189013a2cec171805d16621ab421892a1186a21aa0e0c1c108110b8e04e8b3b0e4a03b459b8b350c2e0174598837305520b8c59784232912193411f8a310aca17ac89c87ff0446294a171c09d16761c9402e8b310bd61a341714373813a2cec39280ed166e0174598868d0d5a0d1c19a90a710da21ac87d880728d62b8c13282f10d9a159492e8189269e55fa076cb35013a2cec3ff805d16621c94434872b151e0dccad28b2e80bb03b459b805d166a185c260c13b27710176392868f01da2cdc04e8b3b0d5a01741b4cb2f00c713544d2405d8e4a1304031805c81db027459d87250d0e1ab417a80ed166a182438595bb10d6343c8a082b18a2e0622076c2b1146203b4aa18b2e85631c945ee88eb10ba1e24403829d2ade064c2b282b127c62cd2158c09d16761c9434391d681db1c940768a3117ba23ac42e8789100e0a74ab788d90326159424893e30312343c59a40ed81da2cd4274886b100e55bc46c8d0f09220622076c2f50d3a185c2ff8a25013a2cec3928687123a0ac4274886b0f124504403956f11b21594248839d093214fc7ff8bf3284606240c98369084e53b4170804f15c640940ba923d0cfe15d407683470e6e554c1f681711d5513a604e87ff16750d3e34b84b702fa1b7c9a0940e813b17e456d84e9165e0d3c59b809d09ce4cbc5f484230bee) (ReplayFast.packedGroup 6 0x375a114c08711160032073c09b0669021e19b80871a1a03a474980e71ec621ec6af815f1cbe4e6c19b8f5f01d23a4c1658f6301ce021c686876b1abe053405f8f6109e205cc3b0913b01e61e746f2845b1b763d541c7833a810f0cdc64580e91d26021c0738f630f7632547af84f11ec20fb46af815f1cbe0f84114831703620b9e6038500845303a419b8c951ec63a4c7af84f11ec2322c1f68d5f02be397c1f580e708c2190428081b0810f0cdc074808701cf386474995e702ba1dac72f4087866e00340748e93018a0b2c0b9875f2252021c1148ecb03d6086c3b180330356039ca1991d51e0200a47b181171916379423a847d1eaa1a0c89685371ec9021e94e80a51cbe021c3b58d5e8537049c07f87490f7a0d341ca8374852b548c8fd879e84c3468c7bd4245a69e2d420f3d47d017107263f581bc8333011c0248ae318b6252a0c8c00d1ea63d9468685291d9505ae45d81990ee9049635286b315ed046e2528cde820b573493b870481c30d2c034c4d509a6227a001c003006300ec1324003806212ec09281050e2a00c407d8007011a4a1435a83310dda05e400180e102fa03a401d8137009e1a5c6a9882d039a35f40b58a3703de098471788d30236053c12086030fa208fc03481650bfa02f4191411b82b2115c63f88db015610f40c8850c820b00c41b8812480d708fc6c99085079a335a018c03101d205f409b8bbf1dda01ac1da8cd8806305f481d92c7007600c408284eb1ec5041619891cb039100c60be81371dda2efc074803100d7001c1594031806203a401d817d026e3bb46d980031ec2053c034823f1a1a0f3472f403182fa4b1c1d183a9026e2efc01d92851c323d6c7a98f55048a36ea001c17902fa03a401d81370292052ca6e803102364b1c5df8eed076a0e241d48db300d60a54298818903ce3864085808d020a000a0f3c1e71c290a56169908519b1000e68e8d65047e0dac00141e79dfa36dc6858f211c4e031c1138d5b20e609340e8829510761dfa08dc6c3006253740be8137029205e4074803b047e01a417d8323044e0a6c78f852d03ce3c7c791823f00d20c8c0198da7008a0b9c6458dbb1e02046c7138d5f20e60934a208cf1224638bc7b28b651eb50b9e11380c70cee0b4c6d78e2705ce348c17e90730f360934aeb432399ae0b4c686429b82fa01a4070803b29ba0a6a17dc17d00d203a401d94dd0292038412085fd0537070c0c1810b03cf363c1698e1883871bdc1928a3283771c7c19186f6806300c4198812582fa13ac01d9110806305e409b803102fa038401d8f470386072c81d86b70f3d03860be803b01c204920c6c18d079504961d2806881c30cbc0be84ea807705f401d80e1075a01349638467026e00ec29080e1075a255c19c8595009e0a6c246804d258e01a40dd83e91d5e102c92e8351024a04dc01d852101c20eb44ab8339009e0a6c246804d00d206ec1f48eaf08e207b40f393f90bfa043477f8a1685370bec14d41bb837608fa092ca95151222246c1860d09aa04921a8ca8d15923bfc56641bb83da16547c28f7b204e3b842a48223030a06ec6b782fb87da3e0a159c4eb1aa100ee01d900f05fe05e40f141e782924e14704403b80760acc0748339091a05e417682ff00d2079c233864d0bb21c140468eff15a5079e0f381ed0c9a05b47579385170a4f049fc85fd11de235c2ec84cd1d2900ee0bc8109056603a43268339091a0bb40f681e705fe2ffc01d800d2ace060c46b85d908e50bb62599064859b1f044428813287a1f12117c6e9045e1b6a159c1f502f20ec2123c29f041217fcab38247033e0684148c4dd015a02ac159417f896e05fa147c3e70019034e34b80d30d0509ce37383490b22163c12dc17502f2013a129c58504e508be26b88e282f717fc1ab84dd208e2fcc06c836702f600bc0a294ae84430e1c35c84ad09c60d448e2817a840720347f741ff91ae0d840c141b38c3a2c8a0d3c4d1022505ae35b850f0dc1059e65c9044816f1794351856d0c0e1a2c2a888410d3232842a795bb016e21ac0e884ef019e0bec166845d1da504ae32e86591f8504863d387590fe61e8c8839207226213c47fb40b38e663f8a010c02109a202cc44f84d5069605f40ad80b315ee2ac401084d1113e13541a58dab174205f415e938515ee5124435910722820d2c147828d0c1625c44b68155027a04840d986ad02164fbc9038431025611a2090d0db024102ce01084d3004213441a58dab02fa179c26b88cb118e2164433883f0c160a3ca2486ad10da21ac434886f2282421c3ac8fd7076e133c1dc865d086e3edc128820303fe059c390875d02d500860598285003e008442c8867113e182c146828f034e0d2c6d59577107e04f435691ee834f227c20885e7060a08841978fcf027a3f2c3f890b90f921fe4ac684fb014605b40d3833e84431044463883f001a4a2462b83ab065605bc7f387ac804302cc347883710ae42e41108af715ea2e846d5832f06963f3c09e93c100410886059883710ae42e4110832f1f9e04f47e542218d1e08845488af515ad08860598285106e217c42b8fb510c21cb485c881f0f92182c146828f04420d5cabb817d085213741a488a72a9a41ca110c5e5069610641eb8411140218bc27d84f70cce0e743c641d5a686410a0d9c4e300e105ae0b981030252))))) (q (q (q (ReplayFast.packedGroup 6 0x207c1ec931f12f2031c0ef8397111218243ff86ad251250e462b886b02de05748a08d2924e107fe4098ad7158e2b3455a85e50d0e181c2b6816683d70b1c3114117822a045c03c876683c30ce400186e283a70c140ff41b589aa0d620b9c5e70fed02062f3844c80fb084403e401b8102006a096c0810259059600b919282c3137498d412983ea0ec2076d017061a16cc7f6409d876e18443878869210e131c32e8659080902660948a62811b32643ce400f801a02641928099001e023426b8b9d011a027404c84d71b56181204ec099011a135c04e408d82ca05cc3ab816502e606d404681610c362d0a046c1b50d76023404c80ed0e0a3bec04e40ed82160b8c07641b5811a0d1c3768ae3036e2c3422d810b036a1c1435a869716e20a5470341b581323bec02e41738132253c38286872bd205cc862813d07b6178437981a590ae42e402a4173865e57a491191e7129e1c140d292dd288a16bc1fc838102e632c20d2c0990d0e479c0d287350369069655c81a5175906d65578b93034b02342a381b70396126a0b2c00f16d205945ea81a50132003c0da832914f608340468b9d057a2f0c7e68b5f10ae1e4440890b91f9604f4862831f25e22b4ca7b8a73036e20f4174856505e2336425494ca834b026400781a4836b1a3c04c41a5976e1a3c39a8b9c82cb0264007817d09ba1a3c5ce83b71786215c85c8fd7099505866d58b0c801f05940b0817d094a003a0b9c14303c1059604680990ffe431c5c185af011a02643ff90c710d21cacad286ad247604f45c6869d09aa21bc396816102aa05b427c848d23d5058604686ad01321ffc43590c72282441c0c4843102c2145c8fb870524922e4a0b0c08d0ffe21ac04c90c7031210c48ca8b8c827712dc09ac17d07e6109420f804d01c504be25284dd23d502fe35c869504ca1b8c6be8001017d038e1a4800104c9031617895aa8133038c3a280c511321cec6548099018a22643f985ad0ef61fd488180e30e8a05048cd833120aa1e8204cc099025e4f043bd412f81c604bc47f8704825f48743bd80e30e8a031444c809901e70d04073c4d11125038e04c95e9018a22643bd85ad0fe6466c07180e72189038e3bd80c5113216b43f980e301cf04f440a873a81c7031444c82bd0f421844808886b228221b487d85ad0fe6026497880e329ee1cf40db883d0cfe29142b2870505e212a4a65869281c7031444c865b11061cea062c09909c612142528098817f12c41e840b5857e1a2c24a40998132466a053c2790495026605a877b0132026e09a832f2435026604d88990e8a02640538704816b02d43dc87050a2e45044358104816b1ee421880bf016a1e8205fc2bd02161acc386886b2282441c8ca923508d21ecc639873c816b1ee460887450e0e042c19690c523ce488c09e8145093e014471487050b5e144427540a7811a0b043dc84311a7a050429a409b811a1ee46ca8dab265e1d1439e833d036e0cc43d040998f7248743a2808d104222640a08121066242343d04087829a114203bc43120cd01be18081f1000203a4153912f00ee01bc036866d0cea0ebc36f40178002099400b813b2011005e15a82b70002021c00b8264810f021c00082a901d2150c0a8408781d2000415b82b51ee6021c1848342810f021c04081b0810f005c1a140559f9644c40c44047814e2372019cd611c2e0b4c48b4025895a003e2718442800300cc114809b00021dac0d28025004602647e481170dde0c7ca19823b0e3609c46994001845200cc043800d0136003c8938001066a015407b911904664a1a000c2fd001a021c169804700023762023c0870452365c0e98dae8003011c0af80bf010e04a40068033224e003c6c98ddf01e6039c0d8879d1bca116c6e8838f016a00040b940b5862e13c421a8ddb07c20b9a007c22900660a7c007805580aa3a2a007c22903d60cdc14f80330356149c154824d008e365c04380e9016a36746d78dd902be074c6c98ddf03621e7423d847d0102116c6e8826f071e06d42d48de10a921b2400788170afd02d6097808680ab00a4a1940478ce2021a019c04705fa05840198c150ed63732019c0e900660abc14f8c9d045208ec043800d047a0cea023c087001a0b4c6c74033845207ac02a80b51866098c04380b502ca381c0e9804701d237d41a68ce1018a00cc619805523a608a46978dc11a6e038c398914d225213b49ed82671bea3b1402084c909e638c42248e3a84cf4344320863b07c2305c603831726c5038e02a809b066a03a469b80b500aa08a418b80e306a23b12071c0e31b8230cc0f582b906a238d41f08c0684c7035415c80b9038a00948d241658452015498c40b58452216c02a80e9010e08a40f5800d016a334c5388747067502d62fb82fd00aa03a4043800d05a638dc15b876b02ba30fc0e24055869a03a40438229001a0cdc12682a705520cb4131826704da0bec02a81650596060a02ad0eb00aa474c6fa8d2f19c230cc703803303a6370405a941b09da140c0b98e390ec21d8c4888fe71c6638c456783530a750bee074834d04da099c126808723a608a417d8d2f19c2381c71a81d3016a0d461cd83930642323471842fb81d209b4133832d010e003419b82fb02cb05840b28182869b21ec043800d01d20cee1698e3685fb021c00680e905f70b4c6ce42cb9b2e) (ReplayFast.packedGroup 6 0x8b438c424baade1c9a0f6c17b0d4218240f6870b10d6201c125956f0795092e1ab820d0dde15942bb856d118a223c116c5ff0d3a14b20f6c4d30c1205ec350870b10da1f242f384110a9e00341eb86090d421c2c43591410afa15ec182821b06561eac944817118ae1284a178d29116d05ee04d883f113e0d2c30483b709a6179c208948d0f4a01c43e4881f2b1a4c7c4bc80a30aca0a1401093431e3e09ec12588e104ee490a08dc2ef061102de34e92eb02f5018e34580b702360bd439381ed28aa018c1be40b7823656ec2bb85650c12134405b83a906fa51248c3886b03da12348a0866d23d60ac205bc3570d3a018c81992eb0be616c2031c5ff02360d5c10686ef058e018c39382f52b7615b4077871880c7046c26885e5058e1a84304822d05ea239447480632b9a2bbca72886d02f602dc40f856515e618c42c3828505224d0a116c6810d3a182485e91868237134404d820d06ee1e0c47e85e515f61a9c17a811b1722091c2ff81d3156a0b1c30594a102f62e5c2b28587266e0a44a69411b81361e0c57d82f50d4e179447e837709a2146c2bb88c1077610c41ae81ed023606220f6c09b0d1e179426891850d2604f40f683770002074c57d8b910d4e0bd424f8577117a06241dd8193094a0d74043824083db1a3c268927710d645041c894550d42074c4af895b06fa02dc031851717162dfc815818883a7461400085f306ae17fca37819f0835063e5aa8b110dd6299a07fc00905e20ce406d818f09ba107c2128513009a4ab4832855703da370416283e9065a50dc92b800d0a261234223898d2ace17fc2bc8ffd13d61a1407f832511c23eba07fc05d03b618248c380fe831f002419c818f1b82035c80482a8831f0c0417f8dc107d20fbc1f180d70a3e12c41b583111a82209207fc071080e226a004c2a7052a013419c80090cde03fc116800d05ce12b41f482c5065a0cc413b9437008e074c0c740ff86723702004c3391b82413414a82a7009a09c41f493950672403c08980db20e6053419683e704ee3d1c10c80090a5608b2004c339000241cc1268cd10c8630bc68d80091d6a0fea004c59b1c0608fc96d82970efe1df43a69129014a002407f8dcf1bb909ee8ec82412a2209ea17ed08501950bde065847121f908b617e8052832b23cc1a540c5818a498a061c19518b1007e40f86330736412c12e917903f608b440e95cb003e06bc061820318863a1441a82f707861f4a29dc01f114114de684823e8a6b40141e545318eea0a2c409452da5d603ba200c17d00490de6006823f04461c5c8b185650ab60f9406540b9805e0de420086e5017114ae2758cc4814f0824053400faabe003a11ec23d001d00ee01d800e8423189c10841058c4e0412294c80b001d1486a02800e802f005c00741db8c4e076a0e0c1c1001d04ce099800e85870b0c0074511997a003a0bbc177001d05fe0bf800e87bb0f7400743fd87fa003a156c2ad001d143eaa1800e838b071400740fb81f6003a096c12d001d1436363800e84eb09d400745098c4e186a03ec07d001d1406899800e89fb142400741f383e6003a27bd0cd001d13d62eb800e8017002c007408d8c4e0232279c5bd001d13c68e7800e80cb019400744ef8c6e003a0b2c165001d13a68e0800e89c3189c89f44df98c2003a266c6272129132ea85800e89932fb400744c19992003a25fc4c1001d12ce27e800e8963189c70844ad89be003a24dce9d001d125684d800e86ab0d540074493a14a003a244d38f001d1216599800e8907312c007447da116003a23ac4f5001d11ce270800e88e343d400744639f1a003a02bc057001d118679f800e88bb521c00744578c4e502a226c6271c5d111631388548887189c67144418c4e334a21ec62714e10e0e1c1800e86bf0d7c007442da4d2003a00cc019001d0b3e167800e884f189c53b43338666003a211d4b1001d1086231800e883330ac007440991be003a134c62704d11016847800e861f0c3c00743eb9002003a1f3d441001d0ed6ae1800e8763457400743ada9da003a1d4c62711a90e96aa2800e85030a0400743a3a886003a1ced377001d0e5e869800e8727544c0074389aa2e003a1c0cc0f001d0dd6a44800e86e7372400743718c4e4dca0b0c62702c1055e0ab800e86d7189c97e4369a1f2003a1acc76f001d0d4629e800e86330c64007434da2e6003a06fc0df001d0d26411800e8677160c00743378b1a003a197c58b001d0c362c4800e85fb18f400742fb8c32003a173c617001d0b8e30a800e8597184c00742b98bf6003a15bc5f7001d0ad62ce800e8553189c21642a7884e003a14ac421001d09e631385a084e3108c007426f8c4e180a136c64b001d099e324800e8247191c00740cb8c9a003a04ac4dd09da146481784b9094a08fc0659085024602540918266812b24dc936809514d9099e0658bfc84c71a5c8f5423d802e552a11dc6970296224c001852e846712a4114c37f090d00ee3e78017068a09940bc8175070600ec34d815707ba553c9f38fdb214607aa108c00f042220bcae688690e56149441b4211842208cc00785e508b61bbc26a91a910e6207c41380211c260b1c34782288467084400785650a4a46a43358075156108a626a806315ea1aa46634211917e22e4007860908b61ca429285e7076e10441d587a50f92)) (q (ReplayFast.packedGroup 6 0xce40a581791f72006c34b800305ba114a016c067008a00b43e791e70475019e1a2803923ce01b400b8045005a026c3e78143005e019c27580850d7201bc047823280df011404d8039005a019c27586b90f9e479c042806d03ca218c0a1802f002e0aac1578265011a0bb4114406780da019c00b802d077e446404780b7230901b6033803923ce01143a582a50d020b243e781eb0426189402d8283038e4f2c137835a80cf479c00b802d01de09a406a942128660f6c2e4802d012e1d2c0f582c90d0209348f380450d86019c2ea879d1c523c2c76f8185037202e47a54067805a00e404d84eb01220512022c02d0066019c00b80e923ce099474f91bb061207c47c18e2d04d20fb4022811d1e1a0fe47be8f7b28664194066838d1dc23dfc31f8261006e073c02c4067807200b401983450292344c11f800d044e052c1178f808073552c0be803900660aac157806d0472212a01cc02d0072508411e817d011e3eea01cc06f2a9500b601684dd23c600b6ab08fcf01361bbc86287cf06360c740f582c90ba6024cade80bb1ad600b4275843f06fe15641ef8158805b3f3c04980e9029e0c6c18e85cb2ac219b43e781eb014e0d4c793818b23f20b9401c90c52b7a02ec6a78ccd1ad605d40bc8675005a10fc1f288650006019c0838d2513c22d041cc85531b124be42b58a6b04ae33ea053c31d0bba43143e780932b7a02ec6b5831b0d0207ac1ad86750136112424384ea81270c742e985cb06360b248628fcf0dde05449c28c6d022201e4049408fa37606c4220833e80df03a4071808f09ba01ba047c0e901c60a9410986ef20ca137428c80a7011e056a05cc04d214602e2048c091042602bc70e929b00f6479c299426f8c4a124c13f84430805051618591e7218a050c0a2802f087e0dfc1ed874b0cea084c377829502b611241378887002e13dc1e38342852b0d9c21f41c7805e533c0e342918c5a08fa13ec27d1a190a1678280ca847300048c280e30cda19d418082390dbd0a0634786f4849f306469b422d828210c435282c1089e042c3f087910faa1192112c467021210ac1a584d500e2179404d868f1f621cd442b90b92262050402e4121828204848294109913e089443c810910cd089644f809b113618840ff834b120e111c2738071250a432c43341ff8c0e14740a085e7076e104440a87f10f92207c7db956d2b1a25e43178201040e15c499c41098d76026c44d82c103fe21640b48109069601c43b8833d223a22820ffc201016605a41a541f395ae51445b641e782fa079a0f6c337065e013a0f3c4dd03e507566ab8f1d1a0a3b048dc81d483bb05d425941d5844a02f20e8c0fb2a9a038a0ced03b0b4d061e19681e682f70cb40104117865a045a093c1270e81014e37680530585046e9658451110e0d4c8f94107882e126a077c29f284102de3ce91e7207e1f3c164837f005d029eaa5811b04c901a664e8dc101a2004a019c09b0065018e393867f0e3100ce1068063090a005c15c83570dde00cc173848309e60a041de80872ab211f2019c063006605f40718529073a4192019c3571d161bbc106806302660ae403481c5090a102400b82e709e60674231814920ca013c8de84eb006501a615c83da80c703bc09e80a70d1e026c03480b702f6018c41b885d10ae201c85c9131020d05ee5e184d702f5041e57d818905ea55bca618d3081df029c3478069016e041c5e184d701de05ee42b90b91f95041e034809b014e1a4c86282bb25e21a3c05b8ab500c62bec41b95770d4e0bd45c494a105462e5ca7b818881df3f3c00090c50d264bc42f2809b06ae2f0c26b83b710be215c43090b90e5a55dc11f842901de131c32e810729ee13aa083c09b21f621940ff860b1f6e093c2a68e07179e057487240ef830e036a05bc09b17422f0c42b90b9016e04f47e790c501dd02de4da8ba080d3029c34780b7020e46147e7866d057604f471e8069069604bc03885cd231221ac21894b92001041e19680ef8002008411f40b7816e03bc2a84103857a19a428b805911b103be86380a6816f029c347855110d21cac0319530814f029c0bd80ef10ce040c2b286ad0c121c2443580b71146238461a8431205601c2081c0ef10ce0af405386ad113e179c46588c70c12086c3848ca110da21ac010881f228209343d8840f082a040c0ee82f325f1040e3568a4505d6074408192f881df029c34580ef2b7603bc053817b0af615dc2b286a10d1613b410d855110d61e248a088070d9e075415e9263148a19a4694849d020e1f9c8ac876506c60b82077c0a70d1605ec182821b05f20bd439380ef0aca15dc0eac0b706f903be2a8886b100e21b440f86a10bce22dc45a87b10d96105430f87af06560032053c09b107e1e0c34585e701de1f0444282f52942142c8d58813050a06b419680a681df026c41f817b01361e0c2f3868b06ae083437788850d4e0bd40ea956f1092211c30e902b0fbe10c49a9892b0b6a22ec99b85ff20d60a14aac80ee83ab026c2b28577016e22ea0bdc09b02f607b41bb8783111a0edc03985e708221f7c11682910f822214ab7884f0f92207c1ec863501460a1412081d521310a4604d82db1066201c125d56f110908b604d8783111a01cc3ef85650ada49743e041ed82f60d5c10686ef0c1207b423b886b100e092c2b2856d0752) (q (ReplayFast.packedGroup 6 0x25b4247809881270d2c1168aee80d30624034809320361c745554093844a1a3c35282bf27da117c42b40698282135419280c28097011403480430136006c0168b8900961374071817f2a9a00cc4c6408584e2032a025c09b00862e240008afb00960214527828b02762e8406483291035021609d803280d3012c25e80430136293c347803309aa01a4a98808c80d3026c0218afb005a0af434780330dde1ed442f818921f601a44738e1280d300cc35c809b00862bec34992f10cda53dc2548b97241a1b7a025c04301362ad2021c04b010a010c031c08d0065010e02580850036024c02184dd01c605fc8824043810a006c02180e305e21c1c016804500d2239c3778aab15de0af4853886b1c2645040314043810a011402180931556290c1a580a78c221912049c069027a010c722809280d3021400d806902a1024e042804524a61ffc5424069801a01a4021804b010a1c1c26e84d125e2005c02286ef01262834172868f00561ab46fe839f09d60b9c2f0906329ee3134133920d148d024e1948042811f0b9c25f4069810a006c0aa404b80d2021402195cd10d6201c025868f124604ec019832914960b94a308a1280d3010c34780852b9a21a4395953109a2248c0168001003601143778707011e1a5c194822f112613ac414806880971a7402180850dde1c1c02595cd10da21a440f872b012613ac04786b90952384c13582c7008a00b410880010dbe159450280a1045e20da050c05b0bfe300ca37934307ee14e4055841c8127010c02595cd10d21cac435914110da207c2f28609010a024c5ee82e50276292c28b84e30311024e26e803303a619d41a7404b8086179404295cd10d21cac0258093006600ac140409382fa1c42025c04b00865734434872b011e20dc02180850e0e13445ee822f003600b4089820d0bfe02a4000912b03c5023e02185e50c12024c042404b80865734434872b0d3a17943048085025e023c025809380663ec40708645045d012e3778e1314de12a41648c1f23be04c4131877709a2012c47882d31365023e0218085106e2f742688a43112600ca046c01705ce11741ac850d095a01341c18488810b01747e9804280c7498c0c440438e4e021441c817d0086023430482bd202221ac8a080e305e20bfc180926304420622021c0850e4e1c0c383889f11f600cc02286ff0e521844031855101420a2c041886d10d6412c40f9141100e572c319857d0af60af434586690085018e38388fb008a1ca43088085107200cc37f889f02fa1c9c356801701c60bc4853886b2282145c03190f703120e240d686550746159404740858e4e1c1c042889f11f600cc37f80450e521844853886d10d6412c87d881f0f1245044038093002e0114394800d047e0a1c1448223057a1a2c69488d905ea0b8424b8c868127028437f889f09da1ca4a90828b103a1c64319823f035a102c00080e9088210f484c84c30c7d021639386ad011a41c443582bd22821a5c0428093008a1ca405386df0d6e1ae438c92350311029e39486ef0e4e1a5c356907110da43ec4358565107a1c6435b85850caa30d421784310d06062404bc2c729ed024e02e86970e4e30441a0818909a247aa048c4dd02ed023639386ad011a00ec1968729214e006c43580e322820bc487b81ad036e0d3438c408d8d2e037c04681890d7201d425483b108723204069408fa4b2200c7da9010810b12342548084811b128c02e408583121c9c950886b220e481a041c6ad0fb101be2fa8fc480db0b9c274406b942220bc3f68abe808b0cb4016402b803600b4000832d01361bbc0718ddf00560c548dd8c9d058a370403c80d12a9a056c16c8ee926c210b46a880050b9d00ae75581511cf24e146ac401b805a0ce4888801b006600b419c8001065a1bbc015831726de05240be814b008a137c15b806b26324cac6d9823f001a0c8c11380bd045e35ea035c03300d90116016832d0672026c015817d02ea05e40a5801b006605249b78001001a01b4275931900d60114041845680d708fc02281ef1c1a347417e8e2705a6357a022c1ab009e1a7407a402b805a0ce4000832d00564c646d3823f02fa4bc400d8033008a01ac03781a30106115c1428525051608ba037c511056e06a2035c00d02fa0ce4000814f034606a4041806b056e1442035c23f08ae01ac1698722808b4bc4878402b805a006c0198339000200ac0be804500db0034036822f1ec20b44773406d801a08fc1118da505a63b2a022c17902fa053c0168339065a4bc47c9809b0002006c11f8d690aca00cc00687d705ca0114213817b1b3e0bd434595bb1385011613e83cd1cbe0b44726402b805a000404d802b008a0ff4065404580564a14001802d0672006c000823f001a05ec1fa82d11d763d941f685aa805700b419c817502f201149788001065a047c01586650cea1afc23c8455063e072c46981f7074e013a015c02d023e011419c92f1003600cc000832d02f205d492e81cb03ee013c1bd80d9090e477c01582c9063e1014469800d047e0e9c2f1817b029e0fd41688190808b00b419c92f1003600041968505026e214c236804503ee53d40e54045805a0ce400084a707a1006e00d804502f200b419c8bfb000601b443b818680db4a143b440679b22361c0b18d20808b00b419c809b02fa3ee4275401b805a) (ReplayFast.packedGroup 6 0x1c020807f0572026c06a800c80ff001c07d804100e205b402b809b002e0b8c091856500fe010c003801705c609b4205806c80ff22ac38f88af037e1f8a036c4d92b5e485a013c007002e14842608245004e059415b82a707da14440ee8fba804f001c00b8521048a0dcc339866500ae026c076802724ae13c4032806d1f7501969b78344804f001c290801709820dcc0768043048a19cc332805700fe4e141f680650196009c970806d01a501fe003852103f101b6018845480cb001c2908017048a015cade90ce80af001c00b80fb0dda0ed419890b30cca19cc35d805707da01940b280cb17fe07a4036937f2365019e35381b721ed0106021800705c6019c15b869d02ca116c04d86ed008207043bc80e3072607440e2934f00121c4c1274041800e010407d809b00fe03040338017071203842dd8a3a81c31a3c3a840c191361dc4450407f90ce0b9480e8ae680cf001c03382b901f6026c02080470019019e00381e7008203ec070845b002e0b8c1368123075e03b482683b507da01dc9d085a7033a01fc0e681ef022a001c2448041000e03ec04d80170462052c0a78241008e07540608dbf00ce123c6438df681db001c00b82e3024609b41d780fb0d764e84076871304c903b6003801705c6048c13683af01f6079c35d819d0982014c1aa8d4080134d3c00440778d76001c37683e507c2156c5f18cf909dd0106020868701a1010604d8077045a010c86a87f522060104076944d05c9010604d80770662010203bc4910d4a22c40858077008503b600382e306b20cca052c411024d001e00687070136001c0494041845a122c444400788ce01040528225000e0c9490e8001047e026c80d8347051a086c26a80ed124a248441b885f10ae21843e490b90e5a13542f2804300aa10442d1958d027e13ecaca80ef82de18e2076c68f01a1001e0528225243a0004233901b0856001c04d8325167a0d1c56f84310d1e31ec35984af15c6094c1398b4b05e21aaa06cc4d90085029621584670082026c06c80a50bca13540a081a51f6102962f284d51f62217c42b88610f92207c85c872d06ca135404d86870bca086c492892100860154208846f0b46563404484fb0c16020405281670e7e15f425040d980860c9477d8b3c816f0bfc17680b72561012e0fe82010df10106233809b0082012c0234041813603540c1810b243a000480d86b501b2001c376823f0d2e0f045b881e10dbe0bc418082ff219601041f683af28fe013c69b80dd19c2389c7a388431c0d036604d80ee81ab03640dd404b8136012c07680d901aa03be21588ee81db026c35e80ed02d223ba076c0430136012c3438bc310ae42e442f881f09da46b465484130a122b8a06ac0d510c21cb4021809b00961364208956481b30ca40e140d58136010c90b804a81a31cd402140958822010a048d1ff01aa024409c809500063e0c00080d109ba03fc28a40d5812204e404a8003000e12dc34b84bb0daa1b7417f91ff1b82147c73b82b281a3001c7768bbf05650256001800709d613fc04a939702a9025600384eb0a06000c25c84b50122034406a90cf1206000477b81f50129035625a80d1097211fc956809481a34ab406840d381a6359c06a836f079e337206ac15d1955034e74c8ce7079e3a6a068c3211d8a0c2414840cd87e2120a062c2bd10d6450438384dd17f61bf4431865e818714d436d40bf88621acc4158666817b060482440bb907e1f7c3e2822d1109024e049804300e6012c3e280bb107e32a40ff87ef0f82201c92e8565049502ee021804b0f8a01cc2768377076e10442f38ca90fe21f241ea835d01e102e614f827a816f1ae434a80bf0dbe16640264093809601cc3e2804301261e448438ca88127012c03984ed0fbe221408587c50d660b041758377089e0b543f240918006038a039c04b0f8a223403485b90b6e181c3e0888520561f7c0a095e30f52414a034c04b111a01a4200804b0f8a2214160888d00d220fc26e84a50d4e0bd403982eb0202046a039c1410f221e5c7ec885120aa2024a308093102501a602587c500861f7c442806900e61e443cb8fd910a2024441f9461289a024e45d82470ee902460be944d0eea038c17f8301012206b419e409185420e1c42540738f8a2214160926305e205f407140698f8a1f7c2f382551025017686a88aa809710ac233804300ba21fc457871f0582012c233805d11561c7c215887f00860cc488481ff0fc5017621580430bce01a445883cb21aa01cc3f887f510ce440c90e8cbb00b901a6021842b08ce0edc00380691102435403987ef0212450435a82bd018901a6359810b045a113c0848cc32bc50176198888880970804059404380961c9c04881890086012c3c1809b00ba01a441c8121045a080444f901b0e510246021804b08ce1e0a034c04300961e0c21581e68097012c034817d0122111c0f340918126137402e804301222e8405b850f149d02de0218afb2ae251345c887a30d3a450469491ed21ad024e02e85e5057e1a3c192907a80d3012c034809281330c940da409380862e2426a805d02820c940764069809601740a08467031210c403480fb024a024c80e84d522621fbc883859301322bdc17284590aca09d204cc04b00ba050426a91310fea1d6c3f791072282407400b82c1045a3fdc9039263047e)))) (q (q (ReplayFast.packedGroup 6 0x2e00a80830d1a01dc01585270a361b0c34b80df00162b7c63d8043017e2cf421c86b9181a1582005c043000e01dc00d80e30602020c00a84d70076159415a800b108a01dc04184d700760c340229523002a149c00d80e306020ad400586dd18c6417c34b86d304d6016c18782a70aca01ac1db82f101be17140458439226e16fc4808a5e8117001c308807705ce005404185eb0a3613ac7678b0107fe21b47e2836d21f6152c52f403b800e01dc00d80e301be1a5c01d85c5002e01d406584eb01fd020e003802b1102011441783cb111a01dc00a90a710da21ac62f90fb2282020c1a5803328d61b6c447925905960af417a85170aca2914a55887e8107001c446802b1102011441783cb214e21ac8a0886900361ab403b801501c60af449582f10862291443f81b706d2223a03bc007005601dc440803d16a901de0038045002a01dc44683cb105e1824808886d10d643eca27888f01161b6c04180328117001c03b83cb002a0114417888d0c12404443690fb289e223c825802d0002006c145881d2b9606b4058909910c60f143ce84e51d11020e00386b7111a0f2c35680450dde005461a842f08621a5c341809710fd01de003802d0002011437780150a361a3401e8b11158e010c03b86c30d2e0af405f8bab181a1ae470986df058e3e4ca7b8bcf100a514c0db82d105ae36a203bc0450066001c29b4041800e0244089402b800e00ac021888d002a05048f4402b80560b04182801506c20d2c020868d00ee23bc8eb804309ae37c491491db14a21e441b486fd14bd01de02080150d1a00ac1b0834b0086135c57a808c808300ac1b0834b00861a5c0a08c1120ba3f2c43f84d10ab900ae1e58fd3000e2c4200ac007008200541a5802b1faa2f1c0228033157e029c5094057825a013a015c007008200541a5868700562c4402b8b55064a01dc10d80430be2565c03fc2bd05ea1a9c3c49141053a0b7c175819b05d101de01580570696001c343818e80af00ac0198053001900ae1a586a10d0e00ac19282bf212d00ae015834b00ae01dc0218adf0d3a3ef442e88070a0e55bc68782b680ef0d2c350869d0d0e0114a7282b7008617c47de935f10ba18442838a8880af0ca402b803305ca488402140578086012e9108ade80570d2c343802b00960c940688b3c809700ac63d804b056e1a741a5805700ee2b7c283885d1f7a010a03bc6a10d0e425a02bc02b06961a1c0038bab16221acc02b402b801a001c27580330055014e00395148097001c0258053006654540064053800e07645aa404b8696012c0068c7b064a2b7c59e82f50d4241c48c1886a8097001c1a586a10d0e00cca72818d01222bd400d81a6802b0104025808f002a00f63358042802b001c0298b110d1e0af400a8bab0d6610c401e8057889e2d5201ec0071622011456381b317ea2f3a00ac0070d1e014c2ff808f0bca015402183b7007a2d5419280150df62b1c42f92250f924914078403d8d86303435c86950dde0d5c70982c7005a016c00086df20d650649a180a1285202ac01e4053800e023c2f2805314ce0ca402b8045158e323c30581fb00aa3ecc42f8fb70085015e003805314ce023c5aa944d22061f1a02ac00706ed014e02a8053011d0156003808f0d862c44172818d00aa01140458a8880ab001c0478b110c12148c56f405380a61a3c1178af480a726a4047404b80821a3c1be804b11a2014c0468a1280a7001c5e3804124523ecc5a58857008a3ed48538abe8097001c5e380410d1e234457a4041918a001c020804b069623cc0228033105e1b6c145802d000208fa025c007111a0f2c35680410c12012c36d85e900a60114838882f10da020c14581fb2096159412c94c5035a457c4474053800e223444088ef0185012e003804b05e217fc1e582bd111a1ab4020907110d645041749263035a21fc84c888f036e20bcab382a1033e02da025c0a90bfe012c4408053053e559c8ec8043033e02b40558007111a0f2c356804120e221a4843869502823f2c0f184d10a5d014e0038881111a0f2c356804120e221a47ec82bd249620ba025c01b01c5010600380410a0201140ca4041800e22341e586ad056e20bc3088041076617742e884bf069623cc01986db03f61c341af886d10d2010c09e90870bea382c267404180820b9c00382b7097e300c0ca4041800e2234417861107961ab415b86db05ce12fc1a5869d11e61a2c17a80430dde0edc2fa85df042e08540a38fc5005a006c27e87730a3a1974189831704d603f44478cb7099e1afc08b934f10c608d2013c2b905ce0d6418c830f0559001e00381e7004e010407d834a8083012c00381e7004e010404d8881045a0f2a025c68701a201062338027000e079c020809b167901060ec8027000e079c233887e804f001c0208057004e015402982b9008601fc03b804b01320b04059409988ce22ba03bc07f013201da03fc0430182136403f40c181360104233871e80ff01dc003802700aa014c021921710be026c15b82b9002e01042338a33167e0de41834077800e03ec020846700e1019e17a806680ab01dc02b8007013603ec02080e308ce01c49a7804309a6010c235805500fe1fcc4578861242d01fe02180550fea1fcc8818861242e22ac82a871e80ef119c0bc817500ae001c00b807f0e2e07b403b80ca80ff) (q (ReplayFast.packedGroup 6 0x1b7c2b2931f0085004e00f85ad0f96573443684ed005a000400d803d0c1202840208c6f09a2523402186f70bce10441ec80a30025007e276801b008a00f43048211003e1344020401f8682523438f8045115500762008011803a00f4008401d803a011400881d902010076014817d003a007c053802100720324071401f8052007c01c803300221a3c01880e1001900c600080110bca00a40be84ed0c1600c40fd828b17ba0ca4064822b1dba3a1c42f885d1e3a00dc0cb904b103e201c362825d040618ca018c4ed05ca00c45e1804280630af417a86a70056030c42f885d103e4504403851721ee55bc46c8669035e15ec02c80810085007e080801d80221a3c2f28305021200442f29451064a4c1c44b80b310ba2124375801e802300a42768011003a0114039401d8022020c305802909da00740198068803b0044041808b00a6025ca9d805b003a1e542c0808b0a2e01da00ec0110116025ca9d805b0d4e412c40f881d140a06b42b285810c3a01dc07d855f08620db423487dd0f2e145a008c01d0062226c082801110d2087c42c4011806a0074018889b1196231c01484ed020a21a48438fd9057e05047f184a3048e0ee43f08207040a01c421b8011094a1fa4030902b09c6238413c8fa4806b0074018889b0c1222840fe8141200e219a018c029003a00d4018855110d23f64843886b06c213b415f88b7116a02d4925838b01aa091c1be4031806a00c41b082e4806b00742a8886b100e450445885172ade343c38f4031803a154443591410c1200c439c871f0a2e22c2018c551005217a4350801d00621824345873909c621ac403886d103e05f4482401d803a010a00fd4610d1601fa00ec033008a14ec3508029006205f41db868b003a351c0aa401d8066011429d8029006205f4276801f220a007200fc55110d6201c8a0886d103e1be417287550ea6020446688d90a2e0af42be857b003d007601980450a761544435880710da207c00e887d140a0bd4444401d8066011429d855110d6201c8a0802909da15f42bd801d05160a4c45c88bf0206222200fc66900b1007601980450a7615f42f3855110d6201c3508029007200040be84ed003a007c44488b7116a3f1c1018c42803f00cc022853b0ada15444358807228221b4350802900720004304817d09da007c4568517205622aa018c4dd0053022403d800b006a00a41f68031049a025402f403180f600a41f68089006a052c0a780bb001602c40188e6f1a263dfc6e380a51ef900a601a8089029605d405d807b008e02c41328e09193646d43c980290c020a3a023c089006a052c0a780bb001a012470483391d7602e402382f5030501260448035029e02ec00684d100164a1405c804701a2060c1a08d0f119900d605d808900f6038c03280351a6e1d0c9a78001016211ec0a8804920120582024ccdb078e276201ac07b0016038c03283ed07f2025404f8cb51d463e44740824d02de05c40248d750f764d3c3c98131078e3e6c21a845b0cda173c1818f13071e00d47d081cd0875019607180bb001a022403d800b029a46ec06383ed00ca093402184111a2e375471a8ea3256e05c43a78f7d0f02000413b823f1e26089c24040658162508403240c781c646ec005804308223b14804954d055102ee00580450036038c804954d00860aa4208809f237641cc762409f9d463a0473881c91bd1022603d80a10112002c021841100f6116c05d8f9d01ba0dc4270877707ca0fb42268f891f5a3e547d1809f114e06c463a409f829239d46ed80eb0535022600580430822179c03d808902da05e4074823f013e116c05d8f9d197e346427d83e507da109c22280c70ffa3e546bd8fad1f12077c31483c911da20d43e18251043a564a04fc0a100f5022605d800b0086104403d8f9d01120fb463a408980f60fb445391bb01c501ee00580891a36027c7d580d7008610441e98f9f1f16110c22283a7096201ec0bc8dc1203e46ec1e840d7813e02247d58d1b0016010c20883d31f3e3e2c0a981790889027e06b80890016010c2088f9f0eee036c0a5926d013e038a06dc00b008610447cf877701223e9c06d817901d213342138dca81b7045406d40d78016010c2088f9f021a042c08680e30cfa0aa406b91bb1b81043633e8456821739e4005804308223e7c755815f1afe035c33e82a8813f03fc7c140898016010c2088f9f01ba0dc422693150016010c2088f9f01ba0aa41d08f97089a3e9c2708faf06e23e2c755901f01c6053404f8e791bbe4d3c075845b0535017e074814f029608fc68b8e711baa00340448541098a1cfc02f94148177002c2698042800f001c05d4109800e07ca083c0070a61040600381da81f7001c2f640f5800e0662078c007059903b6003816a81c3001c08640d5800e23e2069c00711cd0016003800481a3001c46b40c3800e2292060c007118502fe00388ba816f001c36040b3800e2a52058c0070669029e0038b6c8143001c275409b800e2baa04cc007128d025e00388848117001c41f4083800e204a03bc0070fbd01ae00387c480b7001c3e04053800e1dd2025c00714fd00ee0038a1a8057001c4544015800e2d72005c04300160d2c00a80830d1a2f0c42e88570f123ed493b80070056002c019834b010600545888a6700a600fa015c043000e00ac5aa804b0105) (ReplayFast.packedGroup 6 0xa9c176831112ae0e7420281230b8e003c008801305ee02bc01191b51a6d004e09c84c302a246ec07f846d01a61a0c225815a802341cca6a400f8002005c00783ed253603fc88c81508007000400b801901960044254800308c2004c0714019802212a400186dd01c5004e153804c8023000434b801700220014009817502f211541ee83a702ad004e0008011000a1a5c06f80170016004c03c8c1f003210b42cb80a110e20fe460e80e5010e34da00cc001054d004e005859f0142165c0008472802300040058011203e24b405082a70b3d00460008697002e05d40bc83dd08ea09240ab4007808600040058007003216b43f980110d2e037c40a813d002612a407b80a1000606f407c40138002001c2d687f3102a04f432786611952404c34b84c9119e004c4359141003a006c0aa80e305e20c040008007202616b43f98ca90c9e198434b84c9119e004c4359141003a24bc32e8659085e0edc06f8c1f003e22cc45687e3004e01bc062401f800e007c4578d0700b9007e35c86d700e90076003871f11621bf457140198002004434b80df000e002c02285ad0fe6010c3279013195210bc38f86b909520da47dc807515c60c042b288748023000400580430022007407180070b5a1fcc40a813d0f96005c11f800d003e00cc9788b9904323adc1e68021080a00642e1835e80434024aa686d129aa34da00cc0010196048c2058018803f000400580430022007400b80b10689007600080070b5a1fcc654872d09a605b400d834709f6027420586d905ce0dd2008c001000e16b43f988151952193c32c86530f96005c1268045112a224444d823f001a004414c886b100e007417a88b0803b000400b823f049a21f4367856509320d245b280198bc25632009c007202242744594011800e1ffc003927710cd001e0008011011e008402d808b000e010c0228083003e004c02980970bea0edc00e40078032001a010c001002e0e24008401d8a3a183c03387970b810066000801100320eb402d40198002004415b80190aca007482340198032007e009805303f607f4041804500d500660008043076e004c0298011012e0b3c005801f0c1e006200fc00100220b3c005801300a617d428e80971f7e204441e8018803b000400980530022010c2fa835d002e0adc04b82e7059e099c005805508160edc1ea87cb1a76006604180450ee201aa009c00100220adc009801908721a7400b94b3090a04cc12180ab0342015c2558c9f0a5e0d9c0a6802f021e03f433d86752526033424340198002004400c82cb067612b200cc0770022006400e8033000d0076000850080330044009801d00020d4400b84bf084600642aa84ca803b000402d80830c1e025c0db8011057a1acc00982b70182022c019868b05ea01ac00b80f122f6314410082430266077c2b987950f2252640c981a100ae412c3c384330232097c70082e08027000400880970bb6174c2ee820d0412083c10580830d3a004c028801d00b6070425f808b016e258c11b8565005e4a8c378401d8002004c03b8011056e082c104869d0ee6010c0d9833b0832022c1d280170a1e12541f283e9101e002a009c00100220eb400080970412020c02d80110ba6083434e806b0bba176c0e083b10116258c03385650f224a8c7ec958320a900460008011002600740bc801b01620b9c199401d802600440008017068a023401980b080270004009801105720becab383eb011a14340f785a704b610e435f83852b1e45f495240138002004415c801305f648941049567015a0e5c1f5850d01f607bc12d804f2b1e04c428792b1014201f46168c0a80270004009806b0106080403b8011012e143c090800a802700040318011802601dc00892130022004c03b80bf00ea000404b82bd00a61594186878b00b60344022923f010500460098077012e0af405f805301160bd4353801d035a0ba43ca8c5f0022496200ec001012e022c17a801d01a2011404182bd1192016c16586a700a6490c2b2925918be213c344401d8002025c04586a705ea0af4029803f0f161e142b285690f1e016c1d181ad05d1004e05f80ed012e1acc34882bd00a617bc28d843126a6198c49588030f0a1e5c3ea92590aca145c04586970026136c63582f10d6e451402d800b0ac6010a009c001012e1acc15e80d1008a020c5fa842100b500462b2856924ba016a000c02100260004348801100ee146c00f80970016010c15e8b1c8023010c00e800b08220004009869100aa004425483b70d2e1ae436f8565265a0d7464f40018042004c0498021002602fc0098021008a00440168001004a041c11f40258d2a02a49a18357041a02ac05694b303c601448a4802e8043008400580430822009441b88610e5a215c85c885f0f921794ac6881509f6028c09e816d02a1009606c80248043008400840138052004c01e80252b9a21b440f85ad0f961fcc30480310d5a00d444a88910072010c2f383b708220eac3278815263e05cc1ec928918ae0e54095813f03be0874077403981ce004201ac025005203cc00840318b5a1fcc01888b0805300942d687f3005200c665480428053004c01e80250e3e404c02140258022002c010c17d0041004e008801b0026002c010c025003f004404881348027004c1db804280275734436881f00221a5c00986b90952))) (q (ReplayFast.packedGroup 4 0x75c42b88611f6a1cb427c80bd009600ac24c856a801f136403684fb00961fec3fc872b1f6a4114328870c801b00040b68375081613ec3978fb08013001c19380010012001400d817902ea05b400380170086002c26c82e700060d1c04e800109b2029c036840b019613d42b287ed002900260008017047e001400d817902ea05b400380430be2002c26c82e7000609341938009001a102c067840d019613d42b281ed15c603d4358800f014e026400a8d8b22c61264856400fa516424c5ac400d89b201b427d80a723ea1fe2004c007064e001400d8003000e002c02185f109b22b9c849809a800b000c07190090002038c00b8345000a003400080a10011003600080e3000a001c001868f08160bc400b80430be2002c26c800f008a00cc006823f0f32217c42e88570f92450485c8fb500220b943ff803b2b1a20545af90f7035e0f32008c2271361003e00080e3000a001c0078017068a010c00880ff07ca0f8444380b10cde1a7c1c0800d0d1e17c400584d91bfa0342008c00101c60014153804305ce001c00586d1095a00345a680d0800b003c071800b125a165c0008003002e0b9c13682b7019607d42d385c7000a028484c83c7236d003e00080e3002e000c00780cb2a9a04a2007c001002e000c23080e30272130c21c834505ce) (q (ReplayFast.packedGroup 1 0x4ab407140038002000c00b800700160b9c02184d90be200140b6817502f2006c11f8009001a003c20580cf081a032c27a856503da284c8b18cad006e) (ReplayFast.packedGroup 0 0x8003000a005c04240058006000413883f302fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37207 : (runProg 6 (evenMask 217) (s37207,get4 s37207 0) p37207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h45 h47 h64 h74 h78 h91 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s37207 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),Z4727,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2025 103),Z5986,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2788 117),(R Z7218 u31 31),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4134,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z2236,Z6510,Z2236,Z2236⟩,⟨(R u121 Z2944 121),(R Z7414 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R Z4354 u91 91),Z493,Z493⟩,⟨(R u96 Z1439 96),(R Z5476 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2482,(R Z6826 u47 47),Z2482,Z2482⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4594,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z1803 103),(R Z5688 u102 102),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2691,(R (R Z7036 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3548,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,(R Z5093 u91 91),Z1084,Z1084⟩,⟨(R u103 Z2062 103),(R Z6162 u74 74),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7257 u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z225,Z4183,Z225,Z225⟩,⟨Z1211,Z5231,Z1211,Z1211⟩,⟨(R Z2266 u42 42),Z6630,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3000 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4385,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R Z5501 u91 91),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6891 u74 74) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨Z903,Z4618,Z903,Z903⟩,⟨(R u68 Z1851 68),(R Z5706 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,(R Z7091 u74 74),Z2713,Z2713⟩,⟨Z3591,(R (R Z7842 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5129 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,(R (R Z7292 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z340 4),Z4230,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,(R (R Z6698 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3050 u91 91),(R Z7512 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4414,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5554,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2609,(R Z6943 u47 47),Z2609,Z2609⟩,⟨Z3376,(R Z7691 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z956,Z4670,Z956,Z956⟩,⟨Z1925,Z5839,Z1925,Z1925⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7133 u74 74) u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1156,Z5174,Z1156,Z1156⟩,⟨Z2204,Z6402,Z2204,Z2204⟩,⟨(R u57 Z2928 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4315 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u26 Z1312 26),(R Z5425 u91 91),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6763 u64 64) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3100 u128 128),(R (R (R Z7538 u31 31) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4492 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1734 u42 42),Z5579,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2663,(R (R Z6998 u47 47) u94 94),Z2663,Z2663⟩,⟨Z3471,(R (R Z7729 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z990 4),Z4701,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2005 103),Z5858,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2753,(R (R (R Z7172 u64 64) u74 74) u128 128),Z2753,Z2753⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z4732,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2029 103),Z6022,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2808 53),(R Z7229 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4156,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1185,(R Z5215 u91 91),Z1185,Z1185⟩,⟨Z2240,(R (R Z6530 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z7431 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4358 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5488 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2491,Z6833,Z2491,Z2491⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7601 u31 31),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4602,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5692 u102 102),Z1818,Z1818⟩,⟨Z2697,(R (R Z7044 u31 31) u74 74),Z2697,Z2697⟩,⟨Z3566,(R (R Z7814 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R Z5098 u91 91),Z1093,Z1093⟩,⟨Z2073,Z6210,Z2073,Z2073⟩,⟨Z2866,(R (R Z7262 u31 31) u47 47),Z2866,Z2866⟩⟩,⟨⟨(R Z254 u14 14),Z4187,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1217 96),(R Z5249 u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2271 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3010 57),(R Z7486 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4393,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u26 Z1518 26),(R Z5506 u91 91),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2576,(R Z6908 u31 31),Z2576,Z2576⟩,⟨Z3327,(R Z7650 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z915 u90 90),Z4654,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1859 68),Z5800,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,(R (R Z7097 u74 74) u94 94),Z2717,Z2717⟩,⟨Z3596,(R (R Z7848 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5134 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2173 106),Z6326,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2908,(R Z7304 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z347 4),Z4238,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5304,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u45 Z2318 45) u47 47) u61 61),(R (R Z6712 u64 64) u128 128),(R (R (R u45 Z2318 45) u47 47) u61 61),(R (R (R u45 Z2318 45) u47 47) u61 61)⟩,⟨Z3072,Z7520,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5558,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2623,(R Z6968 u47 47),Z2623,Z2623⟩,⟨Z3412,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z968 u91 91),Z4676,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,Z5843,Z1931,Z1931⟩,⟨(R u117 Z2740 117),(R Z7145 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨(R Z2215 u47 47),(R (R Z6446 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2932 121),(R Z7366 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4323 u91 91) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u31 31),(R Z5429 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u103 Z2444 103),(R Z6790 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3104 u128 128),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z4498 u102 102),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u106 Z1752 106),Z5583,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2668,(R Z7005 u31 31),Z2668,Z2668⟩,⟨Z3501,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1006 68),Z4708,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2010 103),Z5863,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2757 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z5066,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,Z6078,Z2044,Z2044⟩,⟨(R u53 Z2821 53),(R Z7238 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4169,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1195,(R Z5219 u91 91),Z1195,Z1195⟩,⟨Z2248,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2248,Z2248⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7441 u47 47),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4362 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5493 u91 91),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2502,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2502,Z2502⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7619,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z859,Z4609,Z859,Z859⟩,⟨(R u4 Z1828 4),(R Z5697 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,(R (R Z7058 u74 74) u94 94),Z2701,Z2701⟩,⟨Z3574,(R (R Z7822 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨Z1101,(R Z5103 u102 102),Z1101,Z1101⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6230 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z2881 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨(R u96 Z1223 96),(R Z5255 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2276,(R (R Z6669 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z3014 57),(R Z7491 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4400,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1588 96),(R Z5526 u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2598,Z6921,Z2598,Z2598⟩,⟨Z3351,(R (R Z7672 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z924,Z4661,Z924,Z924⟩,⟨(R u68 Z1864 68),Z5809,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3864,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,Z5158,Z1132,Z1132⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6350,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R Z7329 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4245,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1299 26),Z5308,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2348,(R Z6734 u74 74),Z2348,Z2348⟩,⟨Z3086,(R Z7525 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4478 u102 102),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u1 Z1674 1),Z5569,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,(R Z6979 u47 47),Z2646,Z2646⟩,⟨Z3418,Z7708,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,Z5847,Z1939,Z1939⟩,⟨(R u117 Z2744 117),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,Z5182,Z1165,Z1165⟩,⟨Z2224,(R Z6482 u47 47),Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4342 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1394,(R (R Z5448 u91 91) u102 102),Z1394,Z1394⟩,⟨Z2467,Z6798,Z2467,Z2467⟩,⟨Z3158,Z7576,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z767 15),(R Z4503 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1779,(R Z5673 u102 102),Z1779,Z1779⟩,⟨Z2673,(R (R Z7015 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3531,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1013 68),Z4716,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2014 103),Z5868,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2761 53),Z7198,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z5071,Z1070,Z1070⟩,⟨(R Z2052 u39 39),(R Z6126 u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2836 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4178,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1206 u32 32),Z5226,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2261,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2261,Z2261⟩,⟨(R u121 Z2977 121),(R Z7453 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R Z4368 u91 91),Z546,Z546⟩,⟨(R Z1495 u94 94),(R Z5497 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2506 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3259 u128 128),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u26 Z882 26),Z4613,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1836 4),(R Z5702 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,(R Z7077 u74 74),Z2706,Z2706⟩,⟨Z3582,(R (R Z7832 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6274,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2892,(R (R Z7286 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z328 u79 79),Z4218,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,Z5281,Z1231,Z1231⟩,⟨(R u106 Z2281 106),Z6682,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3028 121),Z7501,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4408,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R Z5530 u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2602,Z6933,Z2602,Z2602⟩,⟨Z3357,(R Z7685 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z938,Z4665,Z938,Z938⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5814,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2729 53),(R Z7126 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1151 u31 31),Z5162,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6382,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2921 57),Z7341,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4250,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1305 26),Z5312,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2362,Z6750,Z2362,Z2362⟩,⟨Z3093,(R Z7529 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R Z4488 u102 102),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6983 u31 31),Z2659,Z2659⟩,⟨Z3465,(R Z7720 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z984 4),Z4693,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,Z5851,Z1948,Z1948⟩,⟨(R u117 Z2749 117),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3970,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5188,Z1176,Z1176⟩,⟨Z2232,(R (R Z6492 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 Z2940 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4349 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u26 Z1409 26),(R (R Z5452 u91 91) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6808 u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7581,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4507 u102 102),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z1792 103),(R Z5677 u102 102),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2680,(R (R Z7030 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3539,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z1023,Z4722,Z1023,Z1023⟩,⟨(R u103 Z2021 103),Z5872,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2781 117),Z7213,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1039 53),Z4728,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2026 103),Z6006,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2805 u102 102),Z7220,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4142 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5208 u91 91),Z1181,Z1181⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨(R u121 Z2945 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4355 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5477 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2485,(R (R Z6828 u64 64) u128 128),Z2485,Z2485⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7588 u31 31) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z811,Z4596,Z811,Z811⟩,⟨Z1805,(R Z5689 u102 102),Z1805,Z1805⟩,⟨Z2693,(R Z7038 u74 74),Z2693,Z2693⟩,⟨Z3550,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,(R Z5095 u91 91),Z1087,Z1087⟩,⟨(R u103 Z2064 103),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2847 117),(R Z7259 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,Z4184,Z228,Z228⟩,⟨Z1212,Z5232,Z1212,Z1212⟩,⟨(R Z2268 u42 42),Z6634,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3001 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4386,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u26 Z1505 26),(R Z5503 u91 91),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩,⟨⟨(R Z911 u90 90),Z4620,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1853 68),(R Z5707 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,(R Z7093 u74 74),Z2714,Z2714⟩,⟨Z3593,(R (R Z7845 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5131 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2163 106),Z6301,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2904,Z7296,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),Z4232,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),Z5295,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2293,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2293,Z2293⟩,⟨Z3052,Z7514,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z631 78),Z4415,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5555,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2610,(R (R Z6945 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3378,(R Z7692 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z964 u91 91),Z4671,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1926,Z5840,Z1926,Z1926⟩,⟨(R u117 Z2737 117),(R (R Z7135 u74 74) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1157,Z5175,Z1157,Z1157⟩,⟨(R Z2210 u47 47),Z6406,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7362 u31 31),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4316 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u26 Z1313 26),(R Z5426 u91 91),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u103 Z2432 103),(R Z6770 u31 31),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3101 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4493 u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨Z2665,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2665,Z2665⟩,⟨Z3472,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z999 68),Z4702,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2007 103),Z5859,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2754 53),Z7177,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5058 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,(R (R Z6026 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z7235 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4162,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1186,(R Z5216 u91 91),Z1186,Z1186⟩,⟨Z2241,(R (R Z6532 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7432,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4359 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5490 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2493,Z6835,Z2493,Z2493⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z7602 u31 31) u47 47),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5693 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,(R Z7048 u74 74),Z2698,Z2698⟩,⟨Z3568,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z5099 u91 91),Z1098,Z1098⟩,⟨Z2076,Z6214,Z2076,Z2076⟩,⟨Z2875,(R Z7263 u31 31),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z262 78),Z4188,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1219 96),(R Z5251 u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2272 106),Z6654,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3011 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4394,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5508 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2581,Z6910,Z2581,Z2581⟩,⟨Z3331,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z916 u90 90),Z4656,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1860 68),Z5801,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,(R (R Z7098 u31 31) u74 74),Z2718,Z2718⟩,⟨Z3601,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5135 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2174 106),Z6342,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2909 u128 128),(R (R Z7306 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4240,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5305,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R u45 Z2319 45) u47 47) u61 61),(R Z6721 u94 94),(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R (R u45 Z2319 45) u47 47) u61 61)⟩,⟨(R Z3073 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4419,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨Z2634,(R (R Z6970 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3413,(R (R Z7702 u31 31) u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z969 u91 91),Z4678,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1933,Z5844,Z1933,Z1933⟩,⟨(R u117 Z2741 117),(R Z7150 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1162,Z5179,Z1162,Z1162⟩,⟨Z2220,(R (R Z6448 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R (R Z7367 u31 31) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4324 u91 91) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u31 31),(R Z5430 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6792 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z4500 u102 102),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1761 u102 102),Z5584,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2669,(R (R Z7006 u31 31) u47 47),Z2669,Z2669⟩,⟨Z3503,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1008 68),Z4713,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2011 103),Z5864,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2758 53),Z7191,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z5067,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2045,(R (R Z6098 u64 64) u128 128),Z2045,Z2045⟩,⟨(R u117 Z2833 117),Z7243,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4170,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R Z5220 u91 91),Z1198,Z1198⟩,⟨Z2249,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2973 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4363 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1484,(R Z5494 u91 91),Z1484,Z1484⟩,⟨(R Z2503 u128 128),(R (R (R Z6855 u31 31) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3256,(R (R Z7622 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z864,Z4610,Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z5698 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,(R (R (R Z7067 u64 64) u74 74) u128 128),Z2703,Z2703⟩,⟨Z3575,(R (R Z7826 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,Z5106,Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2883 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4200,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1224,(R Z5256 u102 102),Z1224,Z1224⟩,⟨Z2278,(R (R Z6670 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z3015 57),(R Z7492 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4402,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z5527 u102 102),Z1594,Z1594⟩,⟨Z2599,(R Z6923 u31 31),Z2599,Z2599⟩,⟨Z3352,(R (R Z7677 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z928,Z4662,Z928,Z928⟩,⟨Z1871,Z5811,Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R (R Z7118 u74 74) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,Z5159,Z1135,Z1135⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6358,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2917 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1300 26),Z5309,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u45 Z2350 45),(R Z6736 u74 74),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨Z3087,(R Z7526 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4479 u102 102),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6980,Z2648,Z2648⟩,⟨Z3420,(R (R Z7711 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z978 4),Z4688,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z5848,Z1942,Z1942⟩,⟨(R u117 Z2745 117),(R (R Z7160 u47 47) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3915 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨Z2225,Z6486,Z2225,Z2225⟩,⟨(R u121 Z2937 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z1397 26),(R (R Z5449 u91 91) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2469,Z6799,Z2469,Z2469⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4504 u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1787 u39 39),(R Z5674 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2674,(R (R Z7021 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3534,(R (R Z7763 u47 47) u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z1015 68),Z4718,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2016 103),Z5869,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2762 53),(R Z7199 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5072,Z1076,Z1076⟩,⟨(R Z2053 u39 39),(R (R Z6130 u74 74) u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2843 117),(R (R Z7248 u31 31) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4180,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),Z5228,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2263 u42 42),(R (R (R Z6600 u31 31) u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7455 u31 31),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4374 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),(R Z5498 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z887,Z4614,Z887,Z887⟩,⟨(R u4 Z1837 4),(R Z5703 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,(R (R Z7079 u47 47) u74 74),Z2707,Z2707⟩,⟨Z3585,(R (R Z7836 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,Z5112,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6286,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2895,(R (R Z7289 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨(R u106 Z2282 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3036 121),(R Z7509 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4410,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u96 Z1640 96),(R Z5531 u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2605,Z6935,Z2605,Z2605⟩,⟨Z3359,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z940,Z4666,Z940,Z940⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5815,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2731 53),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1153 u31 31),Z5163,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4252,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1307 26),(R (R Z5419 u91 91) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u106 Z2386 106),Z6753,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3094,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z4489 u102 102),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨Z2660,Z6988,Z2660,Z2660⟩,⟨Z3467,(R (R Z7722 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z5852,Z1949,Z1949⟩,⟨(R u117 Z2750 117),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4122,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5189,Z1177,Z1177⟩,⟨Z2233,(R Z6493 u94 94),Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4350 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1410 26),(R (R Z5453 u91 91) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6809 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3183 u61 61),Z7582,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4508 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u103 Z1796 103),(R Z5678 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2683,(R (R Z7033 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3540,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u53 Z1027 53),Z4723,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2022 103),Z5954,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2783 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2027 103),Z6010,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2806,(R Z7224 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z174 68),(R Z4144 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R (R Z5210 u91 91) u102 102),Z1182,Z1182⟩,⟨Z2238,Z6526,Z2238,Z2238⟩,⟨Z2946,Z7423,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z500 15),(R Z4356 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1447,(R Z5478 u91 91),Z1447,Z1447⟩,⟨Z2487,(R Z6829 u94 94),Z2487,Z2487⟩,⟨(R Z3209 u94 94),(R Z7589 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u1 Z814 1),Z4598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1808 103),(R Z5690 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2694,(R Z7040 u74 74),Z2694,Z2694⟩,⟨Z3563,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5096 u91 91),Z1088,Z1088⟩,⟨(R u103 Z2065 103),(R (R (R Z6168 u64 64) u74 74) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7260 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4185,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1213 96),Z5233,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2269 106),Z6646,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3002 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4387,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u26 Z1507 26),(R Z5504 u91 91),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6904,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3323,(R (R Z7642 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z913,Z4650,Z913,Z913⟩,⟨(R u68 Z1854 68),Z5798,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,(R (R (R Z7094 u64 64) u74 74) u128 128),Z2715,Z2715⟩,⟨Z3594,(R Z7846 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5132 u102 102),Z1125,Z1125⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2906 u128 128),(R Z7298 u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4234,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),Z5296,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u45 Z2302 45),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3061,Z7516,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z633 78),Z4416,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5556,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2611,(R (R Z6958 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3380,(R Z7693 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z966,Z4672,Z966,Z966⟩,⟨Z1928,Z5841,Z1928,Z1928⟩,⟨(R u117 Z2738 117),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,Z5176,Z1158,Z1158⟩,⟨(R Z2212 u47 47),Z6422,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7364 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,(R (R Z4321 u91 91) u102 102),Z384,Z384⟩,⟨Z1343,(R Z5427 u91 91),Z1343,Z1343⟩,⟨Z2433,(R (R Z6778 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3102,(R (R Z7560 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z4494 u102 102),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1736 u42 42),Z5581,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,(R Z7003 u31 31),Z2666,Z2666⟩,⟨Z3495,(R (R Z7732 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2008 103),Z5860,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2755 53),(R Z7179 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z5061 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2041,(R (R Z6028 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u53 Z2817 53),Z7236,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4164,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1189,(R Z5217 u91 91),Z1189,Z1189⟩,⟨Z2242,(R Z6546 u94 94),Z2242,Z2242⟩,⟨(R u57 Z2951 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,(R Z4360 u91 91),Z517,Z517⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5491 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2498,(R (R Z6838 u64 64) u128 128),Z2498,Z2498⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7604 u31 31) u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5694 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R (R Z7050 u47 47) u74 74),Z2699,Z2699⟩,⟨Z3570,(R (R Z7817 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1099,(R Z5100 u91 91),Z1099,Z1099⟩,⟨(R Z2082 u102 102),(R Z6224 u47 47),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2878,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z268 78),(R Z4194 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1221,(R Z5252 u102 102),Z1221,Z1221⟩,⟨Z2274,(R Z6662 u47 47),Z2274,Z2274⟩,⟨(R u57 Z3012 57),(R (R Z7488 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4396,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1581 96),(R Z5523 u102 102),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2582,(R Z6914 u47 47),Z2582,Z2582⟩,⟨Z3337,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z917,Z4658,Z917,Z917⟩,⟨(R u68 Z1862 68),Z5807,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z7099 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3602,(R (R Z7851 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R Z5136 u102 102),Z1129,Z1129⟩,⟨(R u106 Z2176 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2910 u128 128),(R (R Z7319 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4242,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u26 Z1289 26),Z5306,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z6722 u31 31),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R Z3074 u64 64),(R (R Z7522 u31 31) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4420,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6972 u94 94),Z2635,Z2635⟩,⟨Z3415,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z970,Z4682,Z970,Z970⟩,⟨Z1935,Z5845,Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R (R (R Z7151 u64 64) u74 74) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1163,Z5180,Z1163,Z1163⟩,⟨Z2221,Z6470,Z2221,Z2221⟩,⟨(R u121 Z2934 121),(R Z7368 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1366 u31 31),(R (R Z5445 u91 91) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7567,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,(R Z4501 u102 102),Z758,Z758⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨Z2671,(R Z7007 u31 31),Z2671,Z2671⟩,⟨Z3506,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z1010 68),Z4714,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2012 103),Z5865,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2759 53),(R Z7193 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5069,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R (R Z6100 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2834 117),Z7244,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4172,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R Z5221 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2252,(R (R Z6590 u31 31) u47 47),Z2252,Z2252⟩,⟨(R u121 Z2974 121),(R (R Z7450 u47 47) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4364 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1485,(R Z5495 u91 91),Z1485,Z1485⟩,⟨(R Z2504 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3257,(R (R Z7626 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u26 Z869 26),Z4611,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u4 Z1833 4),(R Z5700 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z7069 u74 74),Z2704,Z2704⟩,⟨Z3577,(R (R Z7829 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z5108,Z1105,Z1105⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6250,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R Z2885 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4206 u102 102),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1226 96),(R Z5257 u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2279 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3026 121),Z7499,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4404,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5528 u102 102),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2600,(R Z6929 u47 47),Z2600,Z2600⟩,⟨Z3353,(R (R Z7681 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z930,Z4663,Z930,Z930⟩,⟨(R u53 Z1877 53),Z5812,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),(R Z7122 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3868,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6362 u94 94),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2918 57),(R Z7334 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4247,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1301 26),Z5310,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u45 Z2351 45),(R Z6740 u74 74),(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨Z3088,(R Z7527 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R Z4480 u102 102),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5571,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R (R Z6981 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3422,(R (R Z7717 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,Z5849,Z1945,Z1945⟩,⟨(R u117 Z2747 117),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3926 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,Z5185,Z1169,Z1169⟩,⟨Z2228,(R (R Z6489 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2938 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u26 Z1398 26),(R (R Z5450 u91 91) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2472,(R Z6803 u47 47),Z2472,Z2472⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7578 u94 94),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4505 u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1789,(R Z5675 u102 102),Z1789,Z1789⟩,⟨Z2675,Z7023,Z2675,Z2675⟩,⟨Z3536,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z1016 68),Z4720,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2018 103),Z5870,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2763 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5088 u91 91),Z1079,Z1079⟩,⟨(R Z2055 u39 39),(R Z6146 u74 74),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7254 u47 47) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4181,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),Z5229,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2264 u42 42),(R (R Z6626 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7458 u31 31) u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4375 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),(R Z5499 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3261 u128 128),(R Z7633 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z891,Z4615,Z891,Z891⟩,⟨(R u4 Z1838 4),(R Z5704 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,(R (R (R Z7081 u64 64) u74 74) u128 128),Z2709,Z2709⟩,⟨Z3586,(R (R Z7839 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z5113,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2897,(R Z7290 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z335 4),Z4226,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5283,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 Z2284 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3037 121),Z7510,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,Z4412,Z599,Z599⟩,⟨(R u96 Z1649 96),Z5552,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2607,(R Z6937 u31 31),Z2607,Z2607⟩,⟨Z3373,(R (R Z7687 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z947,Z4668,Z947,Z947⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5816,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2732 53),(R (R Z7131 u74 74) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1154 u31 31),Z5172,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2191,(R (R Z6398 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z2926 57),(R Z7350 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4313 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1310 26),(R Z5422 u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6755 u31 31),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3098,(R Z7535 u31 31),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z706 15),(R Z4490 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨Z2661,(R Z6989 u47 47),Z2661,Z2661⟩,⟨Z3469,(R Z7724 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,Z5853,Z1950,Z1950⟩,⟨(R u117 Z2751 117),(R (R Z7170 u47 47) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4130 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5190,Z1178,Z1178⟩,⟨Z2234,(R Z6494 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2942 121),Z7400,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4352 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1419 u32 32),(R Z5474 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6818,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3205 u128 128),Z7584,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4510 u102 102),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1797 103),(R Z5679 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2684,(R Z7034 u47 47),Z2684,Z2684⟩,⟨Z3546,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u53 Z1032 53),Z4724,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2023 103),(R Z5958 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2784 117),Z7215,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1043 53),Z4731,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2028 103),(R Z6018 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2807 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4154,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1183,(R Z5213 u91 91),Z1183,Z1183⟩,⟨Z2239,(R (R Z6529 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z7424 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4357 u91 91),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1452,(R Z5479 u91 91),Z1452,Z1452⟩,⟨Z2489,Z6831,Z2489,Z2489⟩,⟨Z3211,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5691 u102 102),Z1815,Z1815⟩,⟨Z2696,(R (R Z7043 u74 74) u94 94),Z2696,Z2696⟩,⟨Z3564,(R (R Z7807 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R Z5097 u91 91),Z1090,Z1090⟩,⟨(R u103 Z2066 103),Z6190,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2859,(R Z7261 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R Z250 u14 14),Z4186,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1216 96),Z5234,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2270 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3003 57),(R (R Z7485 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4388,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,(R Z5505 u91 91),Z1509,Z1509⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,⟨Z3325,(R (R Z7649 u47 47) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z914 u90 90),Z4652,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1857 68),Z5799,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,(R Z7096 u74 74),Z2716,Z2716⟩,⟨Z3595,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5133 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2167 106),Z6318,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2907 u128 128),Z7303,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4236,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5297,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R Z6710 u64 64) u128 128),(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R (R u45 Z2316 45) u47 47) u61 61)⟩,⟨Z3068,Z7518,Z3068,Z3068⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4417,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5557,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2613,(R Z6962 u31 31),Z2613,Z2613⟩,⟨Z3382,(R Z7695 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z967 u91 91),Z4674,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1929,Z5842,Z1929,Z1929⟩,⟨(R u117 Z2739 117),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1160,Z5177,Z1160,Z1160⟩,⟨(R Z2214 u47 47),Z6442,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2931 121),(R Z7365 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,(R (R Z4322 u91 91) u102 102),Z387,Z387⟩,⟨Z1349,(R Z5428 u91 91),Z1349,Z1349⟩,⟨(R u103 Z2435 103),(R Z6784 u31 31),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3103 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z4496 u102 102),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u106 Z1746 106),Z5582,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2667,(R Z7004 u31 31),Z2667,Z2667⟩,⟨Z3498,(R (R Z7736 u31 31) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2009 103),Z5862,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2756 53),(R Z7185 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),Z5064,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2042,Z6054,Z2042,Z2042⟩,⟨(R u53 Z2819 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1192,(R Z5218 u91 91),Z1192,Z1192⟩,⟨Z2247,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2247,Z2247⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7434 u94 94),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z523,(R Z4361 u91 91),Z523,Z523⟩,⟨(R Z1472 u61 61),(R Z5492 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2501 u128 128),(R (R Z6845 u47 47) u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7617 u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4608,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5696 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R (R (R Z7052 u64 64) u74 74) u128 128),Z2700,Z2700⟩,⟨Z3572,Z7819,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R Z5101 u91 91),Z1100,Z1100⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R Z2880 u64 64),(R Z7269 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4196 u91 91),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1222 96),(R Z5254 u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2275,Z6666,Z2275,Z2275⟩,⟨(R u57 Z3013 57),Z7490,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4398,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1583 96),(R Z5525 u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2585,(R (R Z6916 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3341,(R (R Z7666 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z922,Z4660,Z922,Z922⟩,⟨(R u68 Z1863 68),Z5808,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3603,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1130,(R Z5137 u102 102),Z1130,Z1130⟩,⟨(R u106 Z2183 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2911 u128 128),(R Z7322 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4244,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1294 26),Z5307,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6730 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R Z7523 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4477 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1668 1),Z5568,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2639,(R Z6973 u31 31),Z2639,Z2639⟩,⟨Z3417,Z7706,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z973 4),Z4684,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R Z7153 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1164,Z5181,Z1164,Z1164⟩,⟨Z2222,(R Z6481 u47 47),Z2222,Z2222⟩,⟨(R u121 Z2935 121),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1367 u31 31),(R (R Z5447 u91 91) u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2465,(R Z6796 u94 94),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7575 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4502 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1773,Z5586,Z1773,Z1773⟩,⟨Z2672,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2672,Z2672⟩,⟨Z3527,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1012 68),Z4715,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2013 103),Z5866,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2760 53),Z7197,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z5070,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2047,(R Z6114 u74 74),Z2047,Z2047⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7245 u47 47),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4174,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,(R Z5223 u102 102),Z1205,Z1205⟩,⟨Z2259,(R (R (R Z6597 u31 31) u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4366 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1487,(R Z5496 u91 91),Z1487,Z1487⟩,⟨(R Z2505 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z875 26),Z4612,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u4 Z1834 4),(R Z5701 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,(R Z7071 u74 74),Z2705,Z2705⟩,⟨Z3579,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6270,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2891,(R Z7284 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u103 Z317 103),(R Z4208 u102 102),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1228 96),Z5280,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2280 106),(R Z6678 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3027 121),(R (R Z7500 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),(R Z5529 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2601,(R (R Z6931 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3355,(R (R Z7684 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z935,Z4664,Z935,Z935⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5813,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2728 53),(R Z7124 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1148,Z5161,Z1148,Z1148⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6378,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2920 57),(R Z7340 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4248,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u26 Z1302 26),Z5311,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u45 Z2356 45),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3092,(R (R Z7528 u47 47) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4486 u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5573,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6982 u94 94),Z2658,Z2658⟩,⟨Z3462,Z7719,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1946,Z5850,Z1946,Z1946⟩,⟨(R u117 Z2748 117),(R (R Z7164 u47 47) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3954,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,Z5187,Z1172,Z1172⟩,⟨Z2230,(R (R Z6490 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R Z7395 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4348 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,(R (R Z5451 u91 91) u102 102),Z1404,Z1404⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7579 u31 31),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4506 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1790 u39 39),(R Z5676 u102 102),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2677,(R (R Z7026 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3538,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z1018,Z4721,Z1018,Z1018⟩,⟨(R u103 Z2020 103),Z5871,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2780 117),(R Z7205 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z5090 u91 91) u102 102),Z1082,Z1082⟩,⟨(R u103 Z2061 103),(R Z6150 u74 74),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2845 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4182,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1210 96),Z5230,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2265 u42 42),(R (R Z6628 u64 64) u128 128),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z2999,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),(R Z4376 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),(R Z5500 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6888 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,Z7635,Z3263,Z3263⟩⟩,⟨⟨Z897,Z4616,Z897,Z897⟩,⟨(R u68 Z1848 68),(R Z5705 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,(R Z7089 u74 74),Z2710,Z2710⟩,⟨Z3589,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z5114,Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z339 4),Z4228,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5292,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2285,(R (R Z6697 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z3039 121),(R (R Z7511 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4413,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5553,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2608,Z6942,Z2608,Z2608⟩,⟨Z3375,(R Z7689 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z950,Z4669,Z950,Z950⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5838,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),(R (R Z7132 u74 74) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1155 u31 31),Z5173,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2198,(R (R Z6400 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4314 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1311 26),(R Z5424 u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u78 Z2390 78),(R Z6761 u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3099 u128 128),(R (R Z7536 u31 31) u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4491 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1724,Z5578,Z1724,Z1724⟩,⟨Z2662,(R (R Z6991 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3470,(R (R Z7726 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z989 4),Z4700,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2004 103),Z5855,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2752 117),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4132 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5191,Z1179,Z1179⟩,⟨Z2235,Z6506,Z2235,Z2235⟩,⟨(R u121 Z2943 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4353 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1438 96),(R Z5475 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2481,(R Z6819 u94 94),Z2481,Z2481⟩,⟨(R (R Z3206 u94 94) u128 128),Z7586,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4512 u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1802 103),(R Z5687 u102 102),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2690,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2690,Z2690⟩,⟨Z3547,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u53 Z1036 53),Z4726,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2024 103),Z5970,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2786 117),Z7216,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37207 ok37207)
