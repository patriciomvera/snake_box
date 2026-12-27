import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s36437 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3211535) (lf 693635716005134350) (lf 155659)) (node (lf 8412526040113556504708) (lf 1135009369739460666) (lf 8560172052492199690288) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 94564040474668) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605909) (lf 7516930132) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 10403029131) (lf 3350935) (lf 7674521155976508391444) (lf 10403029131)) (node (lf 33538124849165) (lf 123154362925152) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026930679425286276) (lf 1135002771931217966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162274341) (lf 1022418279878557708) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5570207763) (lf 3309929) (lf 7969714098252183502870) (lf 5570207763)) (node (lf 797232803100295312) (lf 98962086723612) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724082829) (lf 9371873831031705026614) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 1022420480244023328) (lf 8389533805) (lf 8389533805))) (node (node (lf 102264984453258) (lf 8926396444) (lf 6494001599448057430048) (lf 102264984453258)) (node (lf 855785096552431766) (lf 1035951066443415580) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008921229322158224) (lf 9371981919621785370682) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 1022431477910601798) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3473693) (lf 828747003361427470) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1144026463994478597) (lf 8117450202418946539582) (lf 6715398561535624495238)) (node (lf 69823216672815) (lf 8412724198492798189612) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553499295948) (lf 117655261102166) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 81000834017453136398098436) (lf 3293511) (lf 6936696429023057936404) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 1135033558861054054) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 837768492777685044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 882783598934523918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 3424627) (lf 7969849206241004863510) (lf 46732801155093)) (node (lf 12282388643) (lf 918836583665713180) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898132620) (lf 1035927977370370102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 1022435873675477028) (lf 7584211047) (lf 7584211047))) (node (node (lf 4228128791) (lf 1144008872278605868) (lf 7231970441589584003104) (lf 4228128791)) (node (lf 11585104751533025091634) (lf 783720898799976492) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 51133264076821) (lf 963882476483821644) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072827) (lf 5903624713299868942348) (lf 2072827) (lf 2072827)))) (node (node (node (lf 581639) (lf 3326247) (lf 6493992582353198022670) (lf 581639)) (node (lf 11342766245) (lf 125353251864660) (lf 11342766245) (lf 11342766245)) (node (lf 4228259873) (lf 810743597954924590) (lf 4228259873) (lf 4228259873)) (node (lf 53332555800657) (lf 1144039658134208602) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 113811198713999) (lf 3490133) (lf 8560081965106489327636) (lf 113811198713999)) (node (lf 34637770711055) (lf 837764092583575580) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 98963563380788) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 124804905746454) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 972865490777735200) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 1026932871938015260) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448463) (lf 8265069188806141919290) (lf 14027448463) (lf 14027448463)) (node (lf 7584211049) (lf 1022425978875985968) (lf 7584211049) (lf 7584211049))) (node (node (lf 6509830173) (lf 1008905281503756340) (lf 7969885240535582031904) (lf 6509830173)) (node (lf 4094124085) (lf 7527091331768779194412) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748119) (lf 1035940071998275660) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718399) (lf 846761401736724492) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1187973) (lf 3424565) (lf 7305766415188206534670) (lf 1187973)) (node (lf 90067113590792198824411146) (lf 123154228576346) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624713411) (lf 7896125293534955274286) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 9371981942711529554020) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436088337) (lf 3539291) (lf 828747003898298390) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 927837185984806940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 9372080995515052818484) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 124807187480636) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 102263641554972) (lf 990895282450038844) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 7516880924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298487368) (lf 9371909862027747311674) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 811091) (lf 936852083230507068) (lf 811091) (lf 811091))) (node (node (lf 55528357404707) (lf 1135007170581987382) (lf 8560136018197622521894) (lf 55528357404707)) (node (lf 33538661785629) (lf 9297996777246626889772) (lf 33538661785629) (lf 33538661785629)) (node (lf 14564384969) (lf 1135020364117262414) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 7674638245168773726220) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 7674512145478718750734) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 112159246417996) (lf 8560280138883256778800) (lf 30239724216359)) (node (lf 516151) (lf 1144008871808499756) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 1035951066443415636) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 11476787339) (lf 3506497) (lf 747682210471264276) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 56630687899719) (lf 1026916380069101614) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 1022424876948422668) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161191059) (lf 3441003) (lf 8117315072439892623382) (lf 14161191059)) (node (lf 97318457376912) (lf 98963563118620) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510062301381) (lf 1135007169977679926) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1022425977802244128) (lf 7315693645) (lf 7315693645))) (node (node (lf 33537319477261) (lf 138547525812252) (lf 7010555469509138186272) (lf 33537319477261)) (node (lf 3825639465) (lf 125351842578460) (lf 3825639465) (lf 3825639465)) (node (lf 6107603027) (lf 927853679062138956) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1044959922079203408) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 3440927) (lf 891797398144729102) (lf 1089541)) (node (lf 8486322024707295297670) (lf 113258623877198) (lf 8560280146579838173246) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 8486529189186280128556) (lf 140200551866551) (lf 140200551866551)) (node (lf 16913244364) (lf 9371954913417183887446) (lf 16913244364) (lf 16913244364))) (node (node (lf 774698310208405636) (lf 3457357) (lf 7674566191972782178324) (lf 774698310208405636)) (node (lf 130303739076749) (lf 138546787516423) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528773) (lf 9297996781644673400884) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999238) (lf 1022438071222370318) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 8117450180428713984022) (lf 83418980840614172431630340)) (node (lf 6863008549520194945170) (lf 102260621656092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523106831) (lf 9372080996614564446262) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 846767996055027750) (lf 8523735143) (lf 8523735143))) (node (node (lf 157234323783702) (lf 95666437832750) (lf 8560136014899087638560) (lf 157234323783702)) (node (lf 105016045559987) (lf 8412499018511429255212) (lf 105016045559987) (lf 105016045559987)) (node (lf 51132995510293) (lf 9298122895628379537484) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566557) (lf 7674512144379207122956) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1630343) (lf 3440941) (lf 6789194530728616263694) (lf 1630343)) (node (lf 11879653541) (lf 9060614228) (lf 11879653541) (lf 11879653541)) (node (lf 4094107681) (lf 819750797209681966) (lf 4094107681) (lf 4094107681)) (node (lf 6510288977) (lf 1144052852273938522) (lf 6510288977) (lf 6510288977))) (node (node (lf 7600842263877932630150) (lf 3490135) (lf 8117414150532183326740) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 963864884028997660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 1035926877187555380) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 846759199962005526) (lf 909421) (lf 909421))) (node (node (lf 963870386017198214) (lf 3506559) (lf 990883187822133286) (lf 963870386017198214)) (node (lf 101716973625493) (lf 113255335444508) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040714439) (lf 9371873833230728282170) (lf 16040714439) (lf 16040714439)) (node (lf 7584161841) (lf 1044959919931719728) (lf 7584161841) (lf 7584161841))) (node (node (lf 15033704592) (lf 1144013269854748677) (lf 8560226086891635212320) (lf 15033704592)) (node (lf 33539064504365) (lf 8412535047308448284716) (lf 33539064504365) (lf 33539064504365)) (node (lf 14430134471) (lf 1144026463994773580) (lf 14430134471) (lf 14430134471)) (node (lf 1040509) (lf 990876589812842508) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1253521) (lf 3408183) (lf 7674728318260832927758) (lf 1253521)) (node (lf 11611234443) (lf 126452897726554) (lf 11611234443) (lf 11611234443)) (node (lf 14161633475) (lf 8486430111093989425198) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1144040757645934694) (lf 1859683) (lf 1859683))) (node (node (lf 11879456911) (lf 3375461) (lf 891797398681600022) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1008901980485435420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 837769593765707830) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 124807724351556) (lf 1941675) (lf 1941675))) (node (node (lf 14563877015) (lf 8926167068) (lf 990896381961666622) (lf 14563877015)) (node (lf 105015777091763) (lf 1008923970718318620) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298454544) (lf 102262098313274) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 990895278759051324) (lf 2056419) (lf 2056419))) (node (node (lf 55528894341157) (lf 927843786880041018) (lf 7674674293757002055728) (lf 55528894341157)) (node (lf 103916399665325) (lf 918828888023990316) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008925627905540248) (lf 1026933972255146062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 8117396131735627300876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 6493929531958414721038) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 112159112249420) (lf 7969876248729490063420) (lf 88859811084653856798556166)) (node (lf 1040447) (lf 963864885774172204) (lf 1040447) (lf 1040447)) (node (lf 68725987057741) (lf 125351842578516) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 855768601528352788) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1035953267681312868) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 9372080992216517935150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 1022438071088152588) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 12013756563) (lf 3285391) (lf 7010591492808599076886) (lf 12013756563)) (node (lf 3959857203) (lf 918834384642424860) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301325) (lf 9371909859828724056118) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1044959918857977888) (lf 7315497005) (lf 7315497005))) (node (node (lf 51129237020685) (lf 783720902088310828) (lf 8117360113933724549152) (lf 51129237020685)) (node (lf 12416639145) (lf 1135033558256893980) (lf 12416639145) (lf 12416639145)) (node (lf 6107586579) (lf 9298086866831360507980) (lf 6107586579) (lf 6107586579)) (node (lf 1900728) (lf 693632417335984140) (lf 1900728) (lf 1900728)))) (node (node (node (lf 565253) (lf 3178789) (lf 6493974567954688507918) (lf 565253)) (node (lf 3825541159) (lf 113258758275150) (lf 8117540277710028996676) (lf 3825541159)) (node (lf 1144019321196298414) (lf 9371981911925203976236) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114603727) (lf 9371981935014948159574) (lf 17114603727) (lf 17114603727))) (node (node (lf 918828891648401540) (lf 3457359) (lf 6936714443421567451156) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 139647037456496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 918833286070501428) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 846758100450377748) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 3375485) (lf 747685509408800800) (lf 810731505810817156)) (node (lf 33538661720085) (lf 102262098051100) (lf 33538661720085) (lf 33538661720085)) (node (lf 12322920481182758551622) (lf 8265060181606887161914) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 1022425978204897318) (lf 8523735087) (lf 8523735087))) (node (node (lf 1318945) (lf 1035923580733145134) (lf 7969849211738563002400) (lf 1318945)) (node (lf 105015911276699) (lf 6862999537914772619308) (lf 105015911276699) (lf 105015911276699)) (node (lf 102762974726248130400518164) (lf 1135019264605634636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852565098911132447113276) (lf 6493929530858903093260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 335897) (lf 3359023) (lf 7674638246268285353998) (lf 335897)) (node (lf 15637815465) (lf 139646433132551) (lf 15637815465) (lf 15637815465)) (node (lf 499745) (lf 837765193840148526) (lf 499745) (lf 499745)) (node (lf 12986944727638820388896) (lf 1035951067114553440) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1140973581) (lf 3227993) (lf 8117423157731438084116) (lf 1140973581)) (node (lf 105015240155303) (lf 1035922479140667420) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 1008905280094470196) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022431474689376278) (lf 892971) (lf 892971))) (node (node (lf 2214797335) (lf 94567060045852) (lf 936845489851727920) (lf 2214797335)) (node (lf 828761849185206420) (lf 113257214492700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1712209) (lf 1035930175722389562) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1022424879901212728) (lf 974965) (lf 974965))) (node (node (lf 2885984291) (lf 100064618512438) (lf 6936804524210208047140) (lf 2885984291)) (node (lf 68723570860077) (lf 7527109346167288709164) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1008919572671791182) (lf 1777753) (lf 1777753)) (node (lf 8389533793) (lf 7674566187574735667212) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1646745) (lf 3277113) (lf 8117459183229922230286) (lf 1646745)) (node (lf 12550758563) (lf 9060614234) (lf 12550758563) (lf 12550758563)) (node (lf 55530505183301) (lf 1008901980485746734) (lf 55530505183301) (lf 55530505183301)) (node (lf 811043) (lf 1022395190134030348) (lf 811043) (lf 811043))) (node (node (lf 14026940557) (lf 3506533) (lf 1044919786012475414) (lf 14026940557)) (node (lf 62125695688749) (lf 1135002771930857500) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132458639373) (lf 7896125297933001785398) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 124809334964316) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 117656804573212) (lf 972891879056801872) (lf 12416458905)) (node (lf 105015777091735) (lf 1144031961552699420) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858316945) (lf 8486511182484352008250) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 1022424880303865918) (lf 1728691) (lf 1728691))) (node (node (lf 125905692565667) (lf 102263641817146) (lf 7674692308155511570480) (lf 125905692565667)) (node (lf 103916332548268) (lf 9298077842039919706156) (lf 103916332548268) (lf 103916332548268)) (node (lf 12765696388745191374922) (lf 1144027563506401358) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 7674521152677973508110) (lf 1597575)) (node (lf 127005338443943) (lf 1035940073407561804) (lf 8117504244514963456060) (lf 127005338443943)) (node (lf 4228341807) (lf 1026915279752085548) (lf 4228341807) (lf 4228341807)) (node (lf 51132995575837) (lf 138546787516500) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 42334217805837) (lf 3342661) (lf 990876590349713428) (lf 42334217805837)) (node (lf 103915728511141) (lf 1144039658604183652) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007486173379) (lf 8264961099116549947444) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062975421309026468) (lf 792711606386950158) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 29139004465171) (lf 3457393) (lf 7674692293861860409366) (lf 29139004465171)) (node (lf 12550840499) (lf 1008906378532012060) (lf 12550840499) (lf 12550840499)) (node (lf 130306960629901) (lf 1008906379606097974) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 1022420480512458788) (lf 16980484301) (lf 16980484301))) (node (node (lf 10478164998020239958028) (lf 1008900883457245228) (lf 7674674284960909033504) (lf 10478164998020239958028)) (node (lf 833265998702641304) (lf 1144052852273938460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972369477) (lf 1008918473160163404) (lf 48933972369477) (lf 48933972369477)) (node (lf 1024123) (lf 7231763265011608305676) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3162407) (lf 7305631307199385174030) (lf 1613957)) (node (lf 7046766629) (lf 117656804573268) (lf 8560280156475442823248) (lf 7046766629)) (node (lf 1144019321196298414) (lf 6862999539014284247086) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17047486670) (lf 123152819290202) (lf 17047486670) (lf 17047486670))) (node (node (lf 5301723147) (lf 3260753) (lf 7231916391796985692180) (lf 5301723147)) (node (lf 1433647) (lf 1144052852877934716) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 8265069185507607035956) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960348811304) (lf 1022431474555158548) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3691192343) (lf 3473789) (lf 855771900465889312) (lf 3691192343)) (node (lf 93091568025196665124454420) (lf 112155823800348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858300559) (lf 9371864826031473524794) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 1022420481317765168) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509830173) (lf 1144009971790233646) (lf 7674728328156437577760) (lf 6509830173)) (node (lf 9224227824150619963546) (lf 8264952087519248678956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12618104419557713788998) (lf 9298167931624653324364) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104999932092) (lf 720660612170121228) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1187975) (lf 3522863) (lf 7010609502809062080526) (lf 1187975)) (node (lf 3959791659) (lf 117656804786262) (lf 3959791659) (lf 3959791659)) (node (lf 401441) (lf 837765195719196718) (lf 401441) (lf 401441)) (node (lf 15101272273) (lf 1144037459111051360) (lf 15101272273) (lf 15101272273))) (node (node (lf 2214731789) (lf 3391835) (lf 8560226080294565445652) (lf 2214731789)) (node (lf 131403519221903) (lf 810743593928343580) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107521091) (lf 1035926877858742324) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 124805576867876) (lf 811083) (lf 811083))) (node (node (lf 3825410069) (lf 98965106622492) (lf 990893083426783288) (lf 3825410069)) (node (lf 34638441930791) (lf 6040485916) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192783) (lf 963872580879171642) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 882808887701962812) (lf 958515) (lf 958515))) (node (node (lf 12013838499) (lf 100063074762757) (lf 8560081975002093977638) (lf 12013838499)) (node (lf 8389107765) (lf 8264979109117012951084) (lf 8389107765) (lf 8389107765)) (node (lf 12691760790363645214744) (lf 963883577471844430) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1729451534465237088) (lf 6936768482219049484300) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 1006739467) (lf 3440955) (lf 693636815919431700) (lf 1006739467)) (node (lf 33538124898341) (lf 1035951068523839584) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 963865985285799982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 1022405085738827788) (lf 1859747) (lf 1859747))) (node (node (lf 7674638256168252850316) (lf 3424615) (lf 6936696430122569564182) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 918833285130780700) (lf 7583703057) (lf 7583703057)) (node (lf 100344827939107644646129676) (lf 9371864823832450269238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 792721501991600160) (lf 1663147) (lf 1663147))) (node (node (lf 10403070090) (lf 123154362794012) (lf 1044956070164627548) (lf 10403070090)) (node (lf 105015642742935) (lf 7516930076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322191048) (lf 8486529196882861523002) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566517) (lf 1022431477776384068) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229502117) (lf 1035930175722176519) (lf 7305793455477668479024) (lf 125906229502117)) (node (lf 1135011022429913260) (lf 927836088755142700) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555817037) (lf 117655261069396) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195149) (lf 7969930265536739541004) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286731) (lf 3260687) (lf 5903624714399380570126) (lf 286731)) (node (lf 8412526040113757855876) (lf 1144016568994218042) (lf 8117459201921619902512) (lf 8412526040113757855876)) (node (lf 516155) (lf 1008900880974118956) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 138546787336276) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 11476770955) (lf 3375425) (lf 7969669061156398088212) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1135030260326170720) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026932878448541828) (lf 1008901981559586862) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 64328208785445) (lf 846753702403866636) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10134659219) (lf 3342697) (lf 8117288050842128351254) (lf 10134659219)) (node (lf 97318457409704) (lf 1008905279020367900) (lf 97318457409704) (lf 97318457409704)) (node (lf 121509793849541) (lf 100061598613558) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 1022421579755667488) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143888187405) (lf 7516422151) (lf 7010510433512864399392) (lf 18143888187405)) (node (lf 855784546461073558) (lf 123152819290140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008921229187940496) (lf 1135009369001164858) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 1022438074980466758) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3490077) (lf 846761401870942222) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1144026464464650316) (lf 8117459209618201296958) (lf 8486285992611741450374)) (node (lf 8523341879) (lf 1008900882047959084) (lf 8523341879) (lf 8523341879)) (node (lf 15034196172) (lf 1135024762163773526) (lf 15034196172) (lf 15034196172))) (node (node (lf 112709673787531) (lf 3342663) (lf 7010483405318030360596) (lf 112709673787531)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489772093574) (lf 8264979113515059462196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 1022424877082640398) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 46732801187861) (lf 3473779) (lf 8117423158830949711894) (lf 46732801187861)) (node (lf 12282388627) (lf 927843783054671900) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 1022438072698765348) (lf 8523751535) (lf 8523751535))) (node (node (lf 4228128783) (lf 810743599364210734) (lf 7674692299359418548256) (lf 4228128783)) (node (lf 11585104751533025091626) (lf 7895990184446622285868) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 64327403610181) (lf 8265105227498765598796) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089211) (lf 6493920523659648335884) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3309867) (lf 7674584203072756809742) (lf 1171591)) (node (lf 11879653543) (lf 126452763508820) (lf 11879653543) (lf 11879653543)) (node (lf 516145) (lf 6863008546213539004462) (lf 516145) (lf 516145)) (node (lf 6510321753) (lf 126451354222682) (lf 6510321753) (lf 6510321753))) (node (node (lf 113811198697611) (lf 3408215) (lf 7010609506107596963860) (lf 113811198697611)) (node (lf 91276186993368266130636814) (lf 918828887084204060) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012103) (lf 1144013269855010868) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 1022405086409916438) (lf 15638241481) (lf 15638241481))) (node (node (lf 819738705199775878) (lf 3408255) (lf 990879889287249952) (lf 819738705199775878)) (node (lf 103915996995749) (lf 112157702848540) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967695) (lf 8412643141396086767674) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 1022431476434206768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805772432) (lf 98964972896308) (lf 8117459193125526880288) (lf 10805772432)) (node (lf 4094124077) (lf 819749695819005996) (lf 4094124077) (lf 4094124077)) (node (lf 14564384967) (lf 9298194953222417596492) (lf 14564384967) (lf 14564384967)) (node (lf 140204511707326) (lf 855768600991481868) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253509) (lf 3473717) (lf 7674701296663068655630) (lf 1253509)) (node (lf 11745468587) (lf 123154362794074) (lf 11745468587) (lf 11745468587)) (node (lf 14161584323) (lf 918829989012013102) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1144039658134306916) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436219409) (lf 3318163) (lf 846761402407813142) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 95663149137948) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198019) (lf 837769592289312822) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 138001327013948) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 112159246352412) (lf 891817190159335486) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 138546787287068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553310987325458780586000) (lf 1008908577555562554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 1022431477239513148) (lf 811059) (lf 811059))) (node (node (lf 55528894275619) (lf 1135007170716205110) (lf 8117423167627042734118) (lf 55528894275619)) (node (lf 68723570810925) (lf 9371783753541599313964) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564384921) (lf 1008919573745631310) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 7969786150348663422988) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8117234003248553295886) (lf 1138821)) (node (lf 56628540153895) (lf 963882476215304197) (lf 7674692312553558081592) (lf 56628540153895)) (node (lf 8523341879) (lf 963864884297777196) (lf 8523341879) (lf 8523341879)) (node (lf 53332555767885) (lf 123152819290196) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 13624270987) (lf 3522881) (lf 792718206745051156) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 1144037459110920199) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687883331) (lf 1035923579323858990) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132933) (lf 1022425976460066828) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403111059) (lf 3457387) (lf 7010555464011580047382) (lf 10403111059)) (node (lf 97318323159184) (lf 1135006070465789980) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306155323589) (lf 1144014369366638646) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 1022431475360464928) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521677) (lf 139646903238684) (lf 7305703374689027883040) (lf 51129505521677)) (node (lf 3825639449) (lf 1135032458745249820) (lf 3825639449) (lf 3825639449)) (node (lf 5704933443) (lf 7896134317226884448332) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 1022438076188426328) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 106501) (lf 3473695) (lf 936833394418515982) (lf 106501)) (node (lf 1384489) (lf 113258758094926) (lf 7674737355146901635140) (lf 1384489)) (node (lf 140200551866543) (lf 1026915280557473836) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 8486529212276024311894) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 918813498284261508) (lf 3490125) (lf 7969714097152671875092) (lf 918813498284261508)) (node (lf 130304812884109) (lf 138547525812336) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999206) (lf 124804905730068) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 8117459187627968741398) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 1008908577555300380) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 918836584202731578) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927759) (lf 1022420480646676518) (lf 7449927759) (lf 7449927759))) (node (node (lf 157234323783694) (lf 1008901982968873006) (lf 7231979448788838760480) (lf 157234323783694)) (node (lf 105016045559979) (lf 783720900679024684) (lf 105016045559979) (lf 105016045559979)) (node (lf 102762974726248130400632900) (lf 9371909871923351961676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566525) (lf 8117234002149041668108) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 204817) (lf 3457325) (lf 7010555459613533536270) (lf 204817)) (node (lf 12416524453) (lf 138547525812308) (lf 12416524453) (lf 12416524453)) (node (lf 499769) (lf 9297978763947629002798) (lf 499769) (lf 499769)) (node (lf 53332287299617) (lf 1026943867859796064) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 927837190414786694) (lf 3539287) (lf 8560136008302017871892) (lf 927837190414786694)) (node (lf 91277957943849737030778894) (lf 94564040146972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564335817) (lf 98963563429940) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 1022420479572934678) (lf 893027) (lf 893027))) (node (node (lf 963870385950048390) (lf 3539327) (lf 846773497304154160) (lf 963870385950048390)) (node (lf 103915996881045) (lf 963883575726948380) (lf 103915996881045) (lf 103915996881045)) (node (lf 13893165199) (lf 963872580610719802) (lf 13893165199) (lf 13893165199)) (node (lf 62129454063665) (lf 846777891659677752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123156108083344) (lf 1144013270325116980) (lf 8117540257918819696672) (lf 123156108083344)) (node (lf 33539064504349) (lf 819749697698054188) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430134423) (lf 9372081008709192351820) (lf 14430134423) (lf 14430134423)) (node (lf 8523751521) (lf 6493974566855176880140) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1384593) (lf 3424567) (lf 8117450176030667472910) (lf 1384593)) (node (lf 11745452195) (lf 7516930053) (lf 11745452195) (lf 11745452195)) (node (lf 8338874188302428700867) (lf 927837188266770478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 9372081023002843512934) (lf 827491) (lf 827491))) (node (node (lf 14026940559) (lf 3391845) (lf 936833394955386902) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 1026916379263352860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140421) (lf 9297996782744185028662) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 124808529657936) (lf 1958115) (lf 1958115))) (node (node (lf 10805780629) (lf 5637373959) (lf 936856484968005700) (lf 10805780629)) (node (lf 101717107957927) (lf 1035945568885194780) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461164236816) (lf 1135009369000984634) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 1022438074309378108) (lf 2056403) (lf 2056403))) (node (node (lf 88253503491431971867082756) (lf 102263641767994) (lf 8117396151526836600880) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 8265060173910305767468) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388745191374922) (lf 9298194954321929224270) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3383707) (lf 7231970430594467725324) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 6789077437138304417806) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 112159246467148) (lf 8117450201319434911804) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 9298122878036193493036) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555702301) (lf 1144039658134208596) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 1155085) (lf 3227973) (lf 882790199292624916) (lf 1155085)) (node (lf 103915460059301) (lf 125353251962980) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821732469624815622) (lf 6863008549512073887796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070778040484) (lf 1044959917515800588) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161240211) (lf 3375473) (lf 7969822184643240591382) (lf 14161240211)) (node (lf 3959873587) (lf 927841584031383580) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323533) (lf 1008906378532306998) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 1022408385884373028) (lf 16980484325) (lf 16980484325))) (node (node (lf 51131384569877) (lf 783720902222528556) (lf 8560081971703559094304) (lf 51131384569877)) (node (lf 12416639129) (lf 1144040757645852700) (lf 12416639129) (lf 12416639129)) (node (lf 14430134467) (lf 9371873843126332932172) (lf 14430134467) (lf 14430134467)) (node (lf 1769656) (lf 5903597691702104670220) (lf 1769656) (lf 1769656)))) (node (node (node (lf 1155205) (lf 3195173) (lf 6789122473134578204686) (lf 1155205)) (node (lf 7046766631) (lf 1135020364721520718) (lf 8117504250012521594950) (lf 7046766631)) (node (lf 139650796044470) (lf 1135001672419770412) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114521807) (lf 1135024762163953750) (lf 17114521807) (lf 17114521807))) (node (node (lf 1171471) (lf 3178833) (lf 7231862348601457147924) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1144052852273938437) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 918833287546896436) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1022420479438716948) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 98966046916740) (lf 3391869) (lf 792721505682587680) (lf 98966046916740)) (node (lf 64324987297813) (lf 1135009369000722460) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182758551566) (lf 8486421110491804434490) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 1022431475763118118) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214830105) (lf 95666438012974) (lf 8117423164328507850784) (lf 2214830105)) (node (lf 105015911211163) (lf 7527082324569524437036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761367) (lf 1144026463994593356) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 7010438364923710062604) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598041) (lf 3408175) (lf 7969786151448175050766) (lf 598041)) (node (lf 15637881001) (lf 117656670388310) (lf 15637881001) (lf 15637881001)) (node (lf 3825606689) (lf 837765194242801710) (lf 3825606689) (lf 3825606689)) (node (lf 15101305049) (lf 9298194964217533874272) (lf 15101305049) (lf 15101305049))) (node (node (lf 2214731791) (lf 3277145) (lf 7674728321559367811092) (lf 2214731791)) (node (lf 97318524477583) (lf 94565516541980) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 87971265798176) (lf 909411) (lf 909411))) (node (node (lf 3825410071) (lf 95666437472284) (lf 990888685380272176) (lf 3825410071)) (node (lf 846776247694688404) (lf 1135020364117164060) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53331750412365) (lf 102262098264122) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007733) (lf 1022431476971077688) (lf 1007733) (lf 1007733))) (node (node (lf 3422871587) (lf 100064484343862) (lf 7969876235535350530084) (lf 3422871587)) (node (lf 68723570860061) (lf 7600896322462261133356) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287348821) (lf 113257214541902) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024113) (lf 8117288045344570212364) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1646761) (lf 3309881) (lf 8117504219226196017166) (lf 1646761)) (node (lf 12550758539) (lf 138547525812314) (lf 12550758539) (lf 12550758539)) (node (lf 55531042086981) (lf 95665028497454) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 1022398488668962828) (lf 1876195) (lf 1876195))) (node (node (lf 11879587985) (lf 3539301) (lf 6125039690877872898070) (lf 11879587985)) (node (lf 7583703087) (lf 1144009971319816220) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 918834385582129206) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859755) (lf 138003474497628) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 8926216220) (lf 990906277566316624) (lf 14563942553)) (node (lf 101717107859607) (lf 123151745499164) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 1008908578629353530) (lf 123709085573265) (lf 123709085573265)) (node (lf 137454121795762) (lf 1022431477373730878) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 125906229436579) (lf 1008908580038639674) (lf 8117414165925346115632) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 9371864818334892130348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1558312547387064394) (lf 9372081009808703979598) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260681) (lf 7674737324360576057356) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 8117243010447808053262) (lf 1204363)) (node (lf 127005338427555) (lf 112159112429644) (lf 8117540273311982485564) (lf 127005338427555)) (node (lf 69823216705583) (lf 94565516918828) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718556701) (lf 139646433362004) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 6051252713483388846100) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1144039658738401380) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023109831) (lf 819754095744565300) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1022413881966198798) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3482023) (lf 8117414151631694954518) (lf 46731190509587)) (node (lf 12148170915) (lf 100063074762780) (lf 12148170915) (lf 12148170915)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 1022424878559035428) (lf 16980484269) (lf 16980484269))) (node (node (lf 10478164998020038557708) (lf 94566926385196) (lf 7969822190140798730272) (lf 10478164998020038557708)) (node (lf 1531963) (lf 6641611587432091074604) (lf 1531963) (lf 1531963)) (node (lf 48933972369429) (lf 112157702914124) (lf 48933972369429) (lf 48933972369429)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3211559) (lf 7674566188674247294990) (lf 122887)) (node (lf 3825606697) (lf 9060434004) (lf 3825606697) (lf 3825606697)) (node (lf 4228325425) (lf 7527082325669036064814) (lf 4228325425) (lf 4228325425)) (node (lf 139653010866382) (lf 1135030259721961562) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 5301985295) (lf 3342673) (lf 7674638249566820237332) (lf 5301985295)) (node (lf 34637904994343) (lf 783720896249823260) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047159881) (lf 927840486801653812) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960214593576) (lf 1022435872601735188) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5838675991) (lf 3506557) (lf 882793498230161440) (lf 5838675991)) (node (lf 93091568025198314593222676) (lf 963882476215304220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448519) (lf 927843783457488954) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 1130506872374657072) (lf 17114718415) (lf 17114718415))) (node (node (lf 270361) (lf 837768495663366196) (lf 7969876233336327274528) (lf 270361)) (node (lf 9224218816401005428890) (lf 810742498443296812) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12618104419557713788950) (lf 9371954907919625748556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1139548160517701820) (lf 747682209934393356) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253511) (lf 3309873) (lf 7674692289463813898254) (lf 1253511)) (node (lf 3959808043) (lf 1135024762163740677) (lf 3959808043) (lf 3959808043)) (node (lf 11806195463340117327904) (lf 9297996778346138517550) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 15101272225) (lf 9372081019704308629600) (lf 15101272225) (lf 15101272225))) (node (node (lf 3288473613) (lf 3440987) (lf 8560280123490093989908) (lf 3288473613)) (node (lf 105015105904807) (lf 819750793317302300) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107521035) (lf 9371981916323250487348) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 137999850618918) (lf 811051) (lf 811051))) (node (node (lf 5972893717) (lf 100064484048924) (lf 855787293628678204) (lf 5972893717)) (node (lf 34638441930775) (lf 123151745450012) (lf 34638441930775) (lf 34638441930775)) (node (lf 62127843434513) (lf 8412679170193105797178) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 1022424880169648188) (lf 974947) (lf 974947))) (node (node (lf 12013854883) (lf 100064484524086) (lf 8117396146029278461990) (lf 12013854883)) (node (lf 4094009373) (lf 8412553061706957799468) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210438467608) (lf 9298122896727891165262) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 7010555458514021908492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885787659) (lf 3473723) (lf 5903633724897170210836) (lf 2885787659)) (node (lf 24741897609229) (lf 1035951068658057312) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840311491) (lf 9298122879135705120814) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1022407284762116108) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3457383) (lf 7010483406417541988374) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 927840484519739420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827939109294114897932) (lf 7896134305132256542774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023323630321834) (lf 1022413883174158368) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12483518610) (lf 125353386082332) (lf 6125057710773940551712) (lf 12483518610)) (node (lf 855785096552530086) (lf 138546787336220) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8265082710607389065360) (lf 1026922977138868282) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 1022435875822960708) (lf 7852564565) (lf 7852564565))) (node (node (lf 6641602578041397330052) (lf 102263507779642) (lf 7674728336952530599984) (lf 6641602578041397330052)) (node (lf 138551150149804) (lf 9298086849239174463532) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057755) (lf 1135024762163740756) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244301) (lf 8560226075896518934540) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286739) (lf 3178773) (lf 6493920524759159963662) (lf 286739)) (node (lf 1368103) (lf 927853682350473292) (lf 8117504237917893689392) (lf 1368103)) (node (lf 8523341883) (lf 1026915279752036396) (lf 8523341883) (lf 8523341883)) (node (lf 68725718605901) (lf 139646433181780) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624254603) (lf 3408193) (lf 8117243013746342936596) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1135030260460388448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026932878649892996) (lf 9298167915131978907694) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 1022420478901846028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3359083) (lf 8560009908611962896406) (lf 10403094675)) (node (lf 797232803100295312) (lf 1026919677798285340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 112713566560397) (lf 1008906378532257846) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1130507970812559392) (lf 7584194605) (lf 7584194605))) (node (node (lf 33537319477269) (lf 9060614172) (lf 6789194540624220913696) (lf 33537319477269)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 1144016568390123578) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1022435876628267088) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3522845) (lf 855768601125699598) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1144026463994478599) (lf 8117504245614475083838) (lf 8486322021408760414342)) (node (lf 8523341871) (lf 9298167914032467279916) (lf 8523341871) (lf 8523341871)) (node (lf 16913268957) (lf 1008923971792142422) (lf 16913268957) (lf 16913268957))) (node (node (lf 112711552835723) (lf 3375437) (lf 7231844334202947633172) (lf 112711552835723)) (node (lf 103915460010125) (lf 138546787516421) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 8486340042399976734772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 891790799799894030) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 8560145016600784257046) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 102260219002908) (lf 12550824099) (lf 12550824099)) (node (lf 8707854109071898083468) (lf 1135007169977909302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 1044959919126413348) (lf 7584211023) (lf 7584211023))) (node (node (lf 4228046863) (lf 837765197128482862) (lf 7969840204539308245024) (lf 4228046863)) (node (lf 11585104750433446281258) (lf 783720899202629676) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 48933972254741) (lf 8486466156383682871372) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 6936642381429482881036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3375405) (lf 7305658328797149446158) (lf 1237127)) (node (lf 12416524455) (lf 7516880901) (lf 12416524455) (lf 12416524455)) (node (lf 516129) (lf 819750795733286958) (lf 516129) (lf 516129)) (node (lf 6510321745) (lf 138546787516506) (lf 6510321745) (lf 6510321745))) (node (node (lf 783705509597364358) (lf 3424599) (lf 7231970434992514236436) (lf 783705509597364358)) (node (lf 91277957943850287122169894) (lf 927836086473162780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 963869282344288308) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 792716004433461270) (lf 15638241449) (lf 15638241449))) (node (node (lf 963853893275631750) (lf 3441023) (lf 1044923084815794208) (lf 963853893275631750)) (node (lf 103916265447589) (lf 1135019264605519900) (lf 103916265447589) (lf 103916265447589)) (node (lf 13893198023) (lf 927843785336537146) (lf 13893198023) (lf 13893198023)) (node (lf 7584211025) (lf 1022435874480783408) (lf 7584211025) (lf 7584211025))) (node (node (lf 123156108083344) (lf 98965107114036) (lf 7969930276531855818784) (lf 123156108083344)) (node (lf 4094124061) (lf 819749696221659180) (lf 4094124061) (lf 4094124061)) (node (lf 14564384919) (lf 9371981929517390020684) (lf 14564384919) (lf 14564384919)) (node (lf 8523849841) (lf 936833394284298252) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1384581) (lf 3522869) (lf 7969849201842958352398) (lf 1384581)) (node (lf 11611234467) (lf 125353251864666) (lf 11611234467) (lf 11611234467)) (node (lf 13624729795) (lf 9371864819434403758126) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 9372081021903331885156) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731956877) (lf 3375457) (lf 855768601662570518) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 963865983540641820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197963) (lf 8264979114614571089974) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 124807321698366) (lf 2056429) (lf 2056429))) (node (node (lf 10805780631) (lf 113258623778844) (lf 936853186433122366) (lf 10805780631)) (node (lf 93696104730989123407757334) (lf 139646433132572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901283135817486237712) (lf 1026922976333479994) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 972880880249536572) (lf 679987) (lf 679987))) (node (node (lf 55528357437477) (lf 918836587625283642) (lf 6936804530807277813808) (lf 55528357437477)) (node (lf 68723570810909) (lf 918828887621337132) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272265) (lf 9298167932724164952142) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 8117360102938608271372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 693636815516778510) (lf 1204357)) (node (lf 56628540203047) (lf 963882479369502796) (lf 8117423177522647384120) (lf 56628540203047)) (node (lf 516143) (lf 8265105209906579554348) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 1135030259721961556) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11476885643) (lf 3547567) (lf 828747003764080660) (lf 11476885643)) (node (lf 97318390292645) (lf 1144037459715145824) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687948871) (lf 1135002771931398190) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 1022431474018287628) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013723795) (lf 3506539) (lf 7231916392896497319958) (lf 12013723795)) (node (lf 1466419) (lf 1144013269854748700) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 963870383332311094) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1022435873407041568) (lf 8389501005) (lf 8389501005))) (node (node (lf 51131384602653) (lf 139646432673799) (lf 7674638256163890004000) (lf 51131384602653)) (node (lf 11511025036863824265240) (lf 1144039658134208540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5704933395) (lf 927853679464792140) (lf 5704933395) (lf 5704933395)) (node (lf 15638143161) (lf 1044959922884509788) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 172037) (lf 3490079) (lf 990876589947060238) (lf 172037)) (node (lf 2751782949) (lf 1026933973664432206) (lf 8117459212916736180292) (lf 2751782949)) (node (lf 140200551833775) (lf 9298185928430976794668) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101255887) (lf 1026938370301657174) (lf 15101255887) (lf 15101255887))) (node (node (lf 7527046280383705464964) (lf 3408207) (lf 8117288049742616723476) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 139646903238768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286983) (lf 7600977391653600460852) (lf 5973286983) (lf 5973286983)) (node (lf 1044962122311188646) (lf 1022405086275698708) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 810731505810817156) (lf 3187075) (lf 8117504223624242528278) (lf 810731505810817156)) (node (lf 29140480991253) (lf 1026922976333217820) (lf 29140480991253) (lf 29140480991253)) (node (lf 43435743043599) (lf 7896125300132025040954) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 1022421580158320678) (lf 7449927727) (lf 7449927727))) (node (node (lf 1288063580436086798) (lf 1008901983103090734) (lf 7305766425083811184672) (lf 1288063580436086798)) (node (lf 105016045559963) (lf 9297942734051098345516) (lf 105016045559963) (lf 105016045559963)) (node (lf 102762974726248130400632852) (lf 1008918473160212556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389501021) (lf 693636815382560780) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 335889) (lf 3506477) (lf 7231916388498450808846) (lf 335889)) (node (lf 15637749925) (lf 139646433132549) (lf 15637749925) (lf 15637749925)) (node (lf 4094042145) (lf 7527109347266800336942) (lf 4094042145) (lf 4094042145)) (node (lf 6510288929) (lf 9298185957018279116896) (lf 6510288929) (lf 6510288929))) (node (node (lf 927837190347636870) (lf 3178841) (lf 7231979442191768993812) (lf 927837190347636870)) (node (lf 105015240155307) (lf 1008900880973791260) (lf 105015240155307) (lf 105015240155307)) (node (lf 15638077641) (lf 1135006070466101300) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 1022424877619511318) (lf 1007725) (lf 1007725))) (node (node (lf 1253401) (lf 3277185) (lf 855780696558911536) (lf 1253401)) (node (lf 846777897163571364) (lf 113255738097692) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16040714383) (lf 102260621869114) (lf 16040714383) (lf 16040714383)) (node (lf 7583965233) (lf 1022420481854636088) (lf 7583965233) (lf 7583965233))) (node (node (lf 123156108083344) (lf 1144013269854748679) (lf 8560280130087163756576) (lf 123156108083344)) (node (lf 68723570860085) (lf 9297978762848117375020) (lf 68723570860085) (lf 68723570860085)) (node (lf 14430036119) (lf 963883575726997582) (lf 14430036119) (lf 14430036119)) (node (lf 1040497) (lf 6936696424625011425292) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646737) (lf 3473719) (lf 7674737325460087685134) (lf 1646737)) (node (lf 12550791339) (lf 8926396506) (lf 12550791339) (lf 12550791339)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1144052852273938544) (lf 843875) (lf 843875))) (node (node (lf 10805715085) (lf 3424613) (lf 972862191974416406) (lf 10805715085)) (node (lf 1450033) (lf 1035923578652311580) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 9371783759039157452854) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 138002669191248) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 9060384796) (lf 990899680496549956) (lf 12416393365)) (node (lf 101717107957911) (lf 117655261069340) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858317001) (lf 1144016568389943354) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 1044938474623098940) (lf 1859795) (lf 1859795))) (node (node (lf 88255274378863047984037892) (lf 963872583899070522) (lf 7010609521500759752752) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 8412634126500250615852) (lf 139100906021037) (lf 139100906021037)) (node (lf 1558312547454246994) (lf 9371981930616901648462) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3178761) (lf 8117414146134136815628) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 6936651389728249266190) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1008918475643289676) (lf 8117459208518689669180) (lf 88859811120685952419553286)) (node (lf 4228341815) (lf 9371909854331165917228) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057693) (lf 1135033558256894036) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 42333143932939) (lf 3260741) (lf 936833394821169172) (lf 42333143932939)) (node (lf 95119232770189) (lf 125353386180708) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768226848774) (lf 819754093865517108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 124804905680910) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 8117396137233185439766) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 100061195714588) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121509793800333) (lf 100063075057718) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 1022413883442593828) (lf 15906676941) (lf 15906676941))) (node (node (lf 51131384569869) (lf 837764097616855084) (lf 6936804522011184791584) (lf 51131384569869)) (node (lf 12416622761) (lf 138546787516444) (lf 12416622761) (lf 12416622761)) (node (lf 14430134419) (lf 963882476215369804) (lf 14430134419) (lf 14430134419)) (node (lf 15571026104) (lf 6493893502061884063756) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1220741) (lf 3260709) (lf 6936696425724523053070) (lf 1220741)) (node (lf 3288670245) (lf 1135020364855738446) (lf 8560226107782356140102) (lf 3288670245)) (node (lf 139650796044462) (lf 1144008871808729132) (lf 139650796044462) (lf 139650796044462)) (node (lf 15034138830) (lf 1144031961552912470) (lf 15034138830) (lf 15034138830))) (node (node (lf 3154255887) (lf 3211601) (lf 6936768486617095995412) (lf 3154255887)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 9371864822732938641460) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 1022421578950361108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 98966248267908) (lf 3416479) (lf 828750302701617184) (lf 98966248267908)) (node (lf 93091568025198314593337380) (lf 1144016568389681180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920480632667160590) (lf 918836586081779770) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718439) (lf 1022418282294476848) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214830097) (lf 95666572230702) (lf 8560145022098342395936) (lf 2214830097)) (node (lf 9224227824150620029098) (lf 7600869300864496861228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106587207) (lf 8412724216084984234060) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105000063196) (lf 7674521151578461880332) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 598057) (lf 3440943) (lf 8117360104038119899150) (lf 598057)) (node (lf 1400875) (lf 117656804606038) (lf 1400875) (lf 1400875)) (node (lf 466993) (lf 8264979110216524578862) (lf 466993) (lf 466993)) (node (lf 15101305041) (lf 9371981940512506298464) (lf 15101305041) (lf 15101305041))) (node (node (lf 3288473615) (lf 3342681) (lf 7969930269934786052116) (lf 3288473615)) (node (lf 105015240155279) (lf 1135001672419213340) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107537483) (lf 9371954894725486215220) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 124805308432416) (lf 909387) (lf 909387))) (node (node (lf 5972893719) (lf 95666571690012) (lf 1044931880908816432) (lf 5972893719)) (node (lf 846777897163456660) (lf 1144027563506122780) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 62127843434573) (lf 1135009369000935482) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 1022438074040942648) (lf 958563) (lf 958563))) (node (node (lf 11208532131) (lf 1008906381015384118) (lf 8117450188125295378468) (lf 11208532131)) (node (lf 4094074925) (lf 837764094328520748) (lf 4094074925) (lf 4094074925)) (node (lf 48934106603593) (lf 1135020364117213262) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024097) (lf 6936714439023520940044) (lf 1024097) (lf 1024097)))) (node (node (node (lf 7379454317793767374980) (lf 3359035) (lf 8117540248023215046670) (lf 7379454317793767374980)) (node (lf 1417261) (lf 1026943869269082208) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 1144009971320127534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 1022399588180606988) (lf 1892579) (lf 1892579))) (node (node (lf 14027071633) (lf 3359079) (lf 6493974572352735019030) (lf 14027071633)) (node (lf 7583703085) (lf 819754091852234780) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947140) (lf 918834387058524214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056395) (lf 1022407286104293408) (lf 2056395) (lf 2056395))) (node (node (lf 14564139161) (lf 9060433948) (lf 1044949473094860880) (lf 14564139161)) (node (lf 105015642841255) (lf 125351037190172) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 9298167921729048674362) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566565) (lf 1022435875420307518) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413531813) (lf 1008908580172857402) (lf 7969849220534656024624) (lf 99517413531813)) (node (lf 138551150198964) (lf 927836086876094508) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 117653784674388) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7969885229540465754124) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 720660612304338958) (lf 1335435)) (node (lf 127005875298467) (lf 112159246647372) (lf 8560280145480326545468) (lf 127005875298467)) (node (lf 8523341883) (lf 1135001672419590188) (lf 8523341883) (lf 8523341883)) (node (lf 68725718491165) (lf 1144052852273938516) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 6493974571253223391252) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 126452763590758) (lf 130304007577765) (lf 130304007577765)) (node (lf 7896134315035445444742) (lf 7527109350565335220276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 846754801915494414) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 29139004497941) (lf 3359091) (lf 7231979443291280621590) (lf 29139004497941)) (node (lf 12148170899) (lf 1135007169977434140) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 9371954895824997842998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1022425978070679588) (lf 15906480301) (lf 15906480301))) (node (node (lf 85837127663781805736230924) (lf 94567060602924) (lf 8117396142730743578656) (lf 85837127663781805736230924)) (node (lf 34638576115755) (lf 6862972516317008347180) (lf 34638576115755) (lf 34638576115755)) (node (lf 46734814781461) (lf 1135019264605585484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 8117206980551277395980) (lf 1007707) (lf 1007707)))) (node (node (node (lf 188423) (lf 3227943) (lf 8117288046444081840142) (lf 188423)) (node (lf 7046832169) (lf 123154228576340) (lf 7046832169) (lf 7046832169)) (node (lf 4228325409) (lf 810743596478529582) (lf 4228325409) (lf 4228325409)) (node (lf 17047404750) (lf 1144037459110920282) (lf 17047404750) (lf 17047404750))) (node (node (lf 81605370723237347941498886) (lf 3375445) (lf 7969786154746709934100) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 810742494416699420) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 98962086985780) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 1022438071625023508) (lf 15638257893) (lf 15638257893))) (node (node (lf 5838659603) (lf 3539325) (lf 891800697484918816) (lf 5838659603)) (node (lf 103916265447603) (lf 112156226453532) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858267791) (lf 7896134307331279798330) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 1022421580829409328) (lf 17114718383) (lf 17114718383))) (node (node (lf 270353) (lf 927840488210939956) (lf 8117450185926272122912) (lf 270353)) (node (lf 9224227823600260169882) (lf 9297969755648862617644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12618104419007622332438) (lf 1026932872743518284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 792718206208180236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3195187) (lf 8117414147233648443406) (lf 1384583)) (node (lf 3959775267) (lf 1135024762163740679) (lf 3959775267) (lf 3959775267)) (node (lf 4765294659) (lf 9371783754641110941742) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 1035953266137808996) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957261) (lf 3473755) (lf 720660612841209878) (lf 5435957261)) (node (lf 105015105904783) (lf 837765192095219740) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214411) (lf 1135006070466281524) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 124806382174256) (lf 614443) (lf 614443))) (node (node (lf 3825475609) (lf 100064618266652) (lf 936852086921494588) (lf 3825475609)) (node (lf 31339772698647) (lf 125351037141020) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 963872582355566650) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 891816086956720188) (lf 974931) (lf 974931))) (node (node (lf 8338730055520019054755) (lf 100063074762759) (lf 7674692302657953431590) (lf 8338730055520019054755)) (node (lf 8389107757) (lf 8486340038001930223660) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210304249880) (lf 1008919572671840334) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 7231916387398939181068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885804043) (lf 3506491) (lf 6493929535256949604372) (lf 2885804043)) (node (lf 33538124898317) (lf 123152819290117) (lf 33538124898317) (lf 33538124898317)) (node (lf 918844288368394372) (lf 1008901980485795886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971941) (lf 1022408384273760268) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1543675923) (lf 3178857) (lf 7305631311597431685142) (lf 1543675923)) (node (lf 97318524526761) (lf 98961684070428) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912724082885) (lf 927841586313281590) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613))) (node (node (lf 12483518602) (lf 126452897726492) (lf 6493992592248802672672) (lf 12483518602)) (node (lf 855785096552530070) (lf 139646433181724) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 941365585509941392) (lf 1035930176393625658) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 1022438074846249028) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412490009117514285188) (lf 102263641997370) (lf 7969876242132420296752) (lf 8412490009117514285188)) (node (lf 1564735) (lf 9371873825534146887724) (lf 1564735) (lf 1564735)) (node (lf 53332555816989) (lf 1144031961552699476) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260685) (lf 8117540246923703418892) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548899) (lf 3195157) (lf 7010429358823966933006) (lf 548899)) (node (lf 25841275035683) (lf 112159112200268) (lf 8117540266714912718896) (lf 25841275035683)) (node (lf 4228309039) (lf 94565516869676) (lf 4228309039) (lf 4228309039)) (node (lf 51133398229021) (lf 1026943867054456916) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 10403045515) (lf 3440961) (lf 720660612706992148) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1144037459110920197) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 9371954891426951331886) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1022421578413490188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013707411) (lf 3391851) (lf 6494001593950499291158) (lf 12013707411)) (node (lf 97318457409680) (lf 1035926877187244060) (lf 97318457409680) (lf 97318457409680)) (node (lf 121509793849485) (lf 100063075008566) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 1022424878290599968) (lf 8389501029) (lf 8389501029))) (node (node (lf 51129505521685) (lf 138547391594524) (lf 6936768493214165762080) (lf 51129505521685)) (node (lf 3825655861) (lf 1144037459110920220) (lf 3825655861) (lf 3825655861)) (node (lf 5839167571) (lf 9372080998813587701818) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1022438075651555408) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 882790198889971726) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 113258623828046) (lf 8117540274411494113342) (lf 8486322024707362447494)) (node (lf 105015911309487) (lf 9371954890327439704108) (lf 105015911309487) (lf 105015911309487)) (node (lf 138553499295948) (lf 9298167937122211463254) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 112711552868493) (lf 3440973) (lf 7305631310497920057364) (lf 112711552868493)) (node (lf 130304812884133) (lf 138547391594608) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 837768494254080052) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1022431474152505358) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 7674728322658879438870) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 963872580610506780) (lf 12550824083) (lf 12550824083)) (node (lf 1695823) (lf 1144014369366868022) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1022413883576811558) (lf 7584210991) (lf 7584210991))) (node (node (lf 1288063580436086798) (lf 918829990421299246) (lf 8117414157129253093408) (lf 1288063580436086798)) (node (lf 11585104751532957909034) (lf 8264925065921484406828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 64327403610133) (lf 963882477960216652) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072701) (lf 7010429357724455305228) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3391789) (lf 8117315068041846112270) (lf 1368199)) (node (lf 15637749927) (lf 8926396500) (lf 15637749927) (lf 15637749927)) (node (lf 4094107697) (lf 8264961095818015064110) (lf 4094107697) (lf 4094107697)) (node (lf 6510321697) (lf 139646433362010) (lf 6510321697) (lf 6510321697))) (node (node (lf 927820697673220230) (lf 3473751) (lf 7969840197942238478356) (lf 927820697673220230)) (node (lf 91277957943850287122169870) (lf 94563637493788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 1008905279020679220) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022413882503069718) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 990882088310505508) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 1144026463994478620) (lf 103916265447573) (lf 103916265447573)) (node (lf 13893197967) (lf 9298086856935755857978) (lf 13893197967) (lf 13893197967)) (node (lf 7584161873) (lf 1022438073504071728) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033704600) (lf 1135006071070359604) (lf 8117504229121800667168) (lf 15033704600)) (node (lf 8389107771) (lf 8264961094718503436332) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 1135019264605814860) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523849825) (lf 972862191303327756) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1646725) (lf 3359031) (lf 8117423154432903200782) (lf 1646725)) (node (lf 12550774955) (lf 126452763508826) (lf 12550774955) (lf 12550774955)) (node (lf 14161600707) (lf 927837186790375470) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 1135033558256975974) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10805715087) (lf 3514795) (lf 882790199426842646) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 95663551791132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 927853687049044106) (lf 8412553067204515938358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941707) (lf 138001461231678) (lf 1941707) (lf 1941707))) (node (node (lf 12416393367) (lf 113258757996572) (lf 972881983452151870) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 117653784674332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 101553901350691461298487312) (lf 1035930175722438714) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 1022435875286089788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528894308389) (lf 927843786745823290) (lf 7010591507102250238000) (lf 55528894308389)) (node (lf 68723570745373) (lf 7896125292435443646508) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272217) (lf 9371954909019137376334) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 5903633721598635327502) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 963882479503720524) (lf 8117423179721670639676) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 8412679162496524402732) (lf 8523341871) (lf 8523341871)) (node (lf 53332555767837) (lf 1144037459110920276) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 13624369291) (lf 3178821) (lf 846761402273595412) (lf 13624369291)) (node (lf 103915728511147) (lf 1035953267547095140) (lf 103915728511147) (lf 103915728511147)) (node (lf 98530627489893313900199942) (lf 1144009971320356910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022435872064864268) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161207443) (lf 3539307) (lf 8117360108436166410262) (lf 14161207443)) (node (lf 3691421747) (lf 837769590141796380) (lf 3691421747) (lf 3691421747)) (node (lf 130306960662733) (lf 9298122883533751631926) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 1022438072430329888) (lf 8389500973) (lf 8389500973))) (node (node (lf 33537050976269) (lf 139647037456412) (lf 7969786161343779700768) (lf 33537050976269)) (node (lf 12416639157) (lf 126451354222620) (lf 12416639157) (lf 12416639157)) (node (lf 6107619411) (lf 927853680941187148) (lf 6107619411) (lf 6107619411)) (node (lf 1900760) (lf 5460875833932270125068) (lf 1900760) (lf 1900760)))) (node (node (node (lf 303109) (lf 3522847) (lf 1044919785475604494) (lf 303109)) (node (lf 3288670247) (lf 113258624057422) (lf 8560226106682844512324) (lf 3288670247)) (node (lf 105015844192430) (lf 9371972904725949218860) (lf 105015844192430) (lf 105015844192430)) (node (lf 17114603735) (lf 1035945569556414550) (lf 17114603735) (lf 17114603735))) (node (node (lf 918828891447050372) (lf 3440975) (lf 8560009907512451268628) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 139646433361927) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 7896125296833490157620) (lf 7047028807) (lf 7047028807)) (node (lf 1071983720075411622) (lf 1022413882368851988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 83572884127876) (lf 3219847) (lf 738678310154043424) (lf 83572884127876)) (node (lf 31339638464533) (lf 1035930175722176540) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 918836584605384762) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 1022424878693253158) (lf 8523735119) (lf 8523735119))) (node (node (lf 157234323701774) (lf 1026916381478387758) (lf 7674701306558673305632) (lf 157234323701774)) (node (lf 103916399648923) (lf 9371729710346070769708) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726246480931749908) (lf 112157702963276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389369917) (lf 5903633720499123699724) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 598033) (lf 3522861) (lf 7305703364793423233038) (lf 598033)) (node (lf 12416589993) (lf 139646903238740) (lf 12416589993) (lf 12416589993)) (node (lf 499761) (lf 7600896323561772761134) (lf 499761) (lf 499761)) (node (lf 6510223393) (lf 9371972933313251541088) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187857) (lf 3211609) (lf 7969849205141493235732) (lf 1187857)) (node (lf 97318524510351) (lf 1026915279751708700) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638143177) (lf 1144013269855060020) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1022425977131155478) (lf 893003) (lf 893003))) (node (node (lf 1677910037) (lf 3309953) (lf 882802294323183664) (lf 1677910037)) (node (lf 846777897163571348) (lf 1008919572671741980) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8781587041621250719886) (lf 1008908577555513402) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 1022421581366280248) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2617548835) (lf 100064484294710) (lf 6936768495413189017636) (lf 2617548835)) (node (lf 33539064438813) (lf 9371765739143089799212) (lf 33539064438813) (lf 33539064438813)) (node (lf 972895731106496662) (lf 113255738146894) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040481) (lf 7010483400919983849484) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1384601) (lf 3522871) (lf 7969885230639977381902) (lf 1384601)) (node (lf 11745452171) (lf 7516930055) (lf 11745452171) (lf 11745452171)) (node (lf 55530505150531) (lf 95663552102446) (lf 55530505150531) (lf 55530505150531)) (node (lf 811075) (lf 138001326563388) (lf 811075) (lf 811075))) (node (node (lf 11879456909) (lf 3457381) (lf 990876590483931158) (lf 11879456909)) (node (lf 3288719405) (lf 95665028186140) (lf 3288719405) (lf 3288719405)) (node (lf 51132727140365) (lf 918834385179476022) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 124809066528856) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 117656670355484) (lf 990900780008177734) (lf 14563877013)) (node (lf 105015777091751) (lf 1135024762163740700) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573325) (lf 8412724206189379584058) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 1044959920737026108) (lf 1859763) (lf 1859763))) (node (node (lf 88255274414891845003001860) (lf 102263507599418) (lf 7231970450385677025328) (lf 88255274414891845003001860)) (node (lf 139100905971885) (lf 918828889500385324) (lf 139100905971885) (lf 139100905971885)) (node (lf 1558312547454246986) (lf 1135020364117442638) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 3211529) (lf 8117423153333391573004) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 7305586271203111387150) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1026932874152804428) (lf 7969930291925018607676) (lf 88859811120685952352403462)) (node (lf 69823216705591) (lf 1008900880974168108) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718556749) (lf 1144040757645852756) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 42333143965709) (lf 3293509) (lf 972862191840198676) (lf 42333143965709)) (node (lf 103915460059277) (lf 1135032459349426276) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211393151171) (lf 819754094268170292) (lf 118211393151171) (lf 118211393151171)) (node (lf 1044961022799544484) (lf 1022405085873045518) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1220629) (lf 3441009) (lf 7010609507207108591638) (lf 1220629)) (node (lf 12282405043) (lf 100061598367772) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1135007169977729078) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 846766896543399972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164998020239958036) (lf 94566926204972) (lf 7010591498306157215776) (lf 10478164998020239958036)) (node (lf 12416622745) (lf 139646433361948) (lf 12416622745) (lf 12416622745)) (node (lf 117661905731730) (lf 112156226519116) (lf 117661905731730) (lf 117661905731730)) (node (lf 15571026104) (lf 7010402336126691033100) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1351813) (lf 3309861) (lf 7010483402019495477262) (lf 1351813)) (node (lf 3825541157) (lf 117656670355540) (lf 8117540284307098763344) (lf 3825541157)) (node (lf 139650796011694) (lf 9372080991117006307372) (lf 139650796011694) (lf 139650796011694)) (node (lf 17047486678) (lf 9372081014206750490710) (lf 17047486678) (lf 17047486678))) (node (node (lf 5301739535) (lf 3244369) (lf 7010555462912068419604) (lf 5301739535)) (node (lf 8707709976289488437388) (lf 1144052852273938439) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973352521) (lf 927840485325258804) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 1022424877485293588) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3441021) (lf 846764701211131936) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 927853678659469340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448523) (lf 9298077849736501100602) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 846773493613166640) (lf 16040911055) (lf 16040911055))) (node (node (lf 270365) (lf 1135002772535476270) (lf 7305793446681575456800) (lf 270365)) (node (lf 9224227824150620029082) (lf 810742496966901804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 1008918474234003532) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105000063164) (lf 8117243009348296425484) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 79791760605869320014184452) (lf 3457327) (lf 7010591488410552565774) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 117656670568534) (lf 3154485291) (lf 3154485291)) (node (lf 466977) (lf 8412553062806469427246) (lf 466977) (lf 466977)) (node (lf 15101304993) (lf 1135030259722092640) (lf 15101304993) (lf 15101304993))) (node (node (lf 5435957263) (lf 3359067) (lf 8117504222524730900500) (lf 5435957263)) (node (lf 131404458762415) (lf 1144008871808172060) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107553867) (lf 9371972909123995729972) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 137999447965728) (lf 909355) (lf 909355))) (node (node (lf 2214797333) (lf 98964972404764) (lf 846777895350665272) (lf 2214797333)) (node (lf 1499191) (lf 117653516222492) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 1144016568389894202) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 855787289937690684) (lf 958547) (lf 958547))) (node (node (lf 11476967587) (lf 1008906381149601846) (lf 8117360117232259432486) (lf 11476967587)) (node (lf 4094074909) (lf 837764094731173932) (lf 4094074909) (lf 4094074909)) (node (lf 103971162662587912732344344) (lf 8486466157483194499150) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 925793) (lf 7674584201973245181964) (lf 925793) (lf 925793)))) (node (node (node (lf 1138699) (lf 3391803) (lf 8560280120191559106574) (lf 1138699)) (node (lf 26941055131685) (lf 1026943869403299936) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 8265105211006091182126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 124804905664524) (lf 1859779) (lf 1859779))) (node (node (lf 14027202705) (lf 3408231) (lf 6789122477532624715798) (lf 14027202705)) (node (lf 7583703081) (lf 837768490630152220) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056363) (lf 1022408385615937568) (lf 2056363) (lf 2056363))) (node (node (lf 102264984453258) (lf 123154228576284) (lf 990910675612827736) (lf 102264984453258)) (node (lf 105015642841239) (lf 126450683035676) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 9371954898024021098554) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566549) (lf 1022425980218163268) (lf 8389566549) (lf 8389566549))) (node (node (lf 125905692598437) (lf 1035930175722176517) (lf 8117423173124600873008) (lf 125905692598437)) (node (lf 138551150198956) (lf 8412643133699505373228) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555817045) (lf 1008923970718318676) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326217) (lf 8117459182130410602508) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 792718206342397966) (lf 1597579)) (node (lf 127005875364007) (lf 1135019265209892940) (lf 7969876249829001691198) (lf 127005875364007)) (node (lf 4228309039) (lf 1144008871808548908) (lf 4228309039) (lf 4228309039)) (node (lf 139103322218701) (lf 1008923970718351446) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 6789122476433113088020) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 126452897808486) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 7600896326860307644468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1022420479036063758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46731190542357) (lf 3391859) (lf 7674701301061115166742) (lf 46731190542357)) (node (lf 12550856883) (lf 1144014369366392860) (lf 12550856883) (lf 12550856883)) (node (lf 8707800064226900869260) (lf 1026920778115612726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1022431475628900388) (lf 1957999) (lf 1957999))) (node (node (lf 2214780943) (lf 1135001673023848492) (lf 7010609512704666730528) (lf 2214780943)) (node (lf 94905178124558541550665770) (lf 7527055302971760164908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133264076869) (lf 1144026463994544204) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007675) (lf 693635715870916620) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3309863) (lf 8560009904213916385294) (lf 319495)) (node (lf 7046897705) (lf 123154362794068) (lf 7046897705) (lf 7046897705)) (node (lf 516153) (lf 8264952088618760306734) (lf 516153) (lf 516153)) (node (lf 1843297) (lf 125351842578522) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431691) (lf 3424597) (lf 8117360107336654782484) (lf 113809185431691)) (node (lf 34637904994319) (lf 819749693805658140) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399367) (lf 1008905279020630068) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 1044959918052671508) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838921751) (lf 3359103) (lf 936836693758705696) (lf 5838921751)) (node (lf 101716973740197) (lf 1008918473160097820) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730831) (lf 927843783860142138) (lf 16040730831) (lf 16040730831)) (node (lf 16040714415) (lf 1022424879364341808) (lf 16040714415) (lf 16040714415))) (node (node (lf 794657) (lf 98964972716084) (lf 7674737335355692335136) (lf 794657)) (node (lf 1548349) (lf 9371756731943835041836) (lf 1548349) (lf 1548349)) (node (lf 14564384979) (lf 9371972922318135263308) (lf 14564384979) (lf 14564384979)) (node (lf 14093884496544902529086) (lf 828747003227209740) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646727) (lf 3375413) (lf 7231979438893234110478) (lf 1646727)) (node (lf 3959775243) (lf 1135024762902249558) (lf 3959775243) (lf 3959775243)) (node (lf 13356277955) (lf 918829987132964910) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 9298194966416557129828) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288604689) (lf 3490139) (lf 792718206879268886) (lf 3288604689)) (node (lf 105015105872015) (lf 918829986595848220) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980291) (lf 1144013269855240244) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 103364428587068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972959257) (lf 102263507337244) (lf 972880883940524092) (lf 5972959257)) (node (lf 34638307581975) (lf 126450682986524) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418129) (lf 9298122885732774887482) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 1022425979681292348) (lf 974899) (lf 974899))) (node (node (lf 1351717) (lf 100064618741814) (lf 8117414160427787976742) (lf 1351717)) (node (lf 8389107741) (lf 837764096207568940) (lf 8389107741) (lf 8389107741)) (node (lf 15101272279) (lf 113257214591054) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3522875) (lf 7010438369321756573716) (lf 9597722763)) (node (lf 26941055082509) (lf 123154228707424) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 95665028546606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022413881831981068) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3422724115) (lf 3211625) (lf 7674566193072293806102) (lf 3422724115)) (node (lf 97318524526737) (lf 963869282075574300) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301387) (lf 9298086854736732602422) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 846764697520144416) (lf 7584194661) (lf 7584194661))) (node (node (lf 102264984453258) (lf 7516422149) (lf 7010501426313609642016) (lf 102264984453258)) (node (lf 828762948696850582) (lf 1026943867054456860) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1008921229322190992) (lf 9298194943326812946490) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852433461) (lf 1044959921273897028) (lf 7852433461) (lf 7852433461))) (node (node (lf 8412526037914533249156) (lf 1135009369605242938) (lf 8117450194722365145136) (lf 8412526037914533249156)) (node (lf 4228341815) (lf 963864884029325356) (lf 4228341815) (lf 4228341815)) (node (lf 51133398294605) (lf 123151745499220) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326221) (lf 5534689832924518449166) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p36437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e629d1c03500663ad474381831e054e861948772a73f1984963539d84b20f0c96e539b8f361ca43df53998efa19ac38582ef04ae0f543438285272f23b44958848a72b215c43d526ba4d61d9a9c9c035006e4e4618b838f06a14e3e33281cca71b07a478c536980ae4da4050538b865e0cc422d538980c201941805387a4c6220a9c2c5df0f1d4e0e18f837a91df246c47747f192521fc402b53818ad24d169a28056a6ff121c2a7534f80ae4d3c0f5537d91da24ac49b537b82ce01d29bcc2d104454dde2748628a6ab4d5c9aa8792a6eb2334408c92d10214dce2f38074a6ab05c49aa491f926a247c3b35371a6d6049c4678807925e201a9b7c7c90faa2a329b6cbbf079a2f8a9b5c4b30bb94da63fc87eea6cb17ec9b253679bfe185c6d653658c0a18046cc4db9a6ca4d9c6dc85ff1c194d9e2fb85f91b394d9671d8db10c16380a9b1c16902854d863c087891a5121ae495886a977b0f5c1ed8bbca53f1e8c94f535f8efa248649589210ecd4d7621982e2a6b710142058ceaa6b323ec43d52e18f0e16e4970869e916b22d43fcc92f0ff14d5e0b9935581e601d29a9c7cf15094d46265878e94ef03d403a4a7594ea29dc03a534f90661fba9a6d25110d14d2e2ee87f380ae1fcc4695349868e0fd29a2d3450fe14d1e2b588d191a24d1649488b695372a6454d8074a68703ac03a534182ea01d20bec7a502f705f400d817aa67f0e8c99c85f2a67b0e0c1bd810b02ce0512981c7a30e7a4c0a99dc79d06260e9c2f6933990fe223447053378f461cd43e153238f164c8a462c92b1189241e39285550dbe241c298533581ee01d293ec79f0c0e49f2999c88d10fd4cc643688fb923623ea27dc66b11d22294344828109f54cbe9318930a5bb1e7c1ff92dca4f71e7c201932707421b7493d532d8f3e17ba995c0f70b064ca6039830aa64f100c92252e38cda4b8a992c0e9018d4c8e09f8366a643123434f531f830e424298ec09908e613e298dd0d1030a46ca98cc0bb262f06dc0d5531589ba146a989c4c900e917ae2c785eaa6231fcc02b4907920e24d4456487391c621ca987c58f0b751fae3f588449217242c36f4933836e04fc05d81ac8fc71f8c499530d84da1bea3f3c7e7057a20b40d548d79282235a985c06d00e20712968c49b03912146085814a860f4b444284303860e01ac181530989ca138c01346a38cda1a8a983c6750e6e126c357530589ba4aca981c42b0f854c0621687c2a5ff091c1208692a5fb19d433c8222a5f34be436f49058fd6241436f52fb8dbe0b14483893510a5490e45588e71099237e46f924324e54be648685eb25ef1f9c46f52f5926a2362979c4e109be009a2bfc57f11b14bc60118178a5df023c2348113004d4bb635986a0a5d723e44a252e98cee19e401348a9923622a292ec61f24b913de382855509a6026427b52b38e3a4aca43bc5890bfe17aa42cc6730e261a4a3f4c7e910b11f963cd87bf128a1f9443589430fc621dc12d8313259e0e7c223836090ab215447cc92b11f14b9e12d82c4a5cb095c17882c4a493492436f52e3891a1a8a970c8fb1236231a96fc0ef06114b3e3df92cf05894b76189839ea5b7096c18983a6a5b317ac96bc4f725ab235c4a088a4a5a7235c968c9411261215e48d8856a59f215c48d89468fe724443f952cd88be127a965c037048207540ff52c986e20e62963c0f3039902a6019829f01514b1608481070ee54b0e18c83b4a5830c5c1be52bf8b7e1dca95ed2bb238212ac8e252bb895a12dc8df52b9806a05b403a52b783aa07f2232c04908ca137424e52b5a35a12bc8da51b7a36e12ac25491b8a36f46fc25891b68a8b1514232849ca47b48f495a84a3094214ec22f851aa56b12f425f851aa47b151491e52b38f4a099c37d517b845e08d48bd52b1808e091403a412d820a04b2957c42f0e7a10ca956c10502da04b2955c5c90ee54aa60b881c2a54f12fc952c53b0b014a8e02484c300e947263a4874d23914a8614f830aa53f1e94219529d8cea4a6e3d18772a5330a94946529786a60e6294ac34507314a4e94680ab0e3a0aba948c3ad02ed4a3e07681c2a51b00cc0544833925e20ca944c24125114a2e0b881caa513011c0ea8224a50f011c1218226913724b444d45758aea01d2942c877126a209a941c799250217bc1d088d70eb21fac49887b0a5031e6443a887d0fd61f9c49888df0bda17bc3ab86cf0f6149fe20c80bb035549f61d2927b8eca17c293cc267056a0abc1dd808101de02aa93bc1e907c2229a93ac7a10e261eda939c79b0f0a108c3df5271899a01d2937d26d0f6224c43f58875123a0e7c36d8766a4db1b2c3688767073e49ae490892b10f149a60818132914f1864239877b013219ac34488ed0fca2124453924f0dba13e2933c0690bd1499645586df0fce2432931c94110e915fe3f189428af315e4036857ea49f1c44927524b8cd61df4385924aa4c30c641a9525f8ce61a4292ec7190f75496e1f081e9024642c2445c7e911154966263878ea4af04fc0d452558f9e39a2929c94324a324d443b524f81320a22926c311073d492e0f48688a49324d448352478f3a162430085eaa48b1e741d1493f928224fa921c7e7129149061ed80991f9948fe1ed80990331072633a8739043e1aba0e3c1c700d2072291ec465094948ee034806f0615) (ReplayFast.packedGroup 6 0x33d45e582571206135468a52e18fb61f8296dc7b5259e4b663e78d18a59f187c67a8d071a2a21de26a8876a5931df49e252a180564da2499c40912654a563cf933e89f71c2c27d490789a6241a949c79b259d49f63ce92d88fcb106c3f252798f4a49e2937c79924dd022e021808aa4db19cc9f4524d86464f5a91ec66d25c1253e26a927c9283105499d4935a79e4cf2497c03325251b36366926c8d2319cc348492d8f0e4c82495c0492479229e38888a68a6f13fc29b49298f364faa493c7a3260124960c393dc924706149d3491d8f3e493248dc04726f124663cd93ac8bd71e742f5491182ce4b22487c72725c9242e20992da90ef1e7443b48f584964a52475c0ef25410e8e3cf83a28d0b19ac3424125805a049234fc66d0d3d07b601781ec83df00bc0f741eb805e07aa23bc03108ed11d6018847488f300c423c409f8056027a04dc02b01350276015809c814300ac0504141807a0502094c02d025102f601d80bc842300fc1084213807e084a107c03f041d085e01f8216825700b40954215807e0852093c02d024d1246020849089270104249448f8082123a24ac04109291a8633686a0908f24d4423481d926a2072473c93511d5210e4a088429173250447a48679282219a44ac911112920d648888348ffb24443fe48039222200a44fc9111171224e4948892907b24a441e480992522022446c929113d21be446886e90cb2234432484f911a213a417c88d105d209644688249193239c46448c191ce2302455c8e7115520b6473882c9047239c41149039236242a476c91b123121864958860917f24ac45f4899925623b2440c8811131238e440890291ab220446a48bb910222ea451c8811145098647182609203238c480485b91c6216a41fc8e3107d20de4718836921b238c4a74315925e0c523eec92f0fb9224649788908fb724b43ed4839925a20e23b3c9270ecd2426492876690bb248c3b34843923a1d9a36fc90f0dbd1fde48686de8feb242436f431590ba0c52130c84304c1015e3fb80568fdf1fd402b47ed8fde015a3f0c7ed00ad00263f080088fbf1f7c00447dd8fba0022a07c4730e121dec27c8093056a077c344487f90fe2234a06c94b0f7d4bb6390866d25d9502e20e83a10eca1e6c1d186dd0ebe1b5c3df94079286236649a88d90be50e7e3cf839e874f1e7c1d343a18f3e0e821d2c79f07491ec63cc87b08f7f1e6c3df45ef8f3a17ba2f9c79d0be517b63ce85ec8be31e742f846878cd61a1a344c66b0d1149de3889276a7eb010c9fa5363808a4d8a992c043264902a607780a8a5ff19cc97f52cd80924b32428c04510a149763d0925ca5871e9496145458092151295bc241256d4ab601a92ac825b00d40964221808e0882111c0470445089602382248453011c11444a180921282252c0490949127e024849e893b012424e44a38092128a3e1c7a30f85089e023822683fb00dc0fe43bd8f4a0ef23dcc7a10f7102be01980ae815700cc05541dd8cf20772235c67708d504ce01a8132825f00d409740c980860322066c04301991abe33a86aea4d300d49344145808a05120a3c045028d052e022814a829301140a440cb8086032a062c0430189031e02180c6815b00cc05640b1806602c2098c0350261050e0228142826b00d409a46938ce61a4a34bc6730d2d1ab633a86ac8d5719d435546a98cea1aa20fdc03703f5080e01b820283ff00dc0ff4201806e080223fc03908fd11f601c847c890700e4241448180721202242c03909090ed63d283b4876f1e941db43b98f4a0ee21ddc7a507751a5633986948d3319cc34c47bb8f421eea3dbc7a10f6d1ed63d087b4a7ef010c9fb52fd808e4bf29decd25277a3124690872d1a1a502433687930ba2501c67e848d25c2161c68354098f92349aa03c631280b1f5468c47db8fb60022a01c65b0bd1500609f8c7881170314044808b0df54ffe9ff82f305ea2eb29ffcc8d05de30ca9fec4a10cee119c3b951e58ee604548f253fb8de609cc138877327f3164c2ca8026a42f485c8d186492349485e327864d242d479637991e4a6e3056c0189370a3cb1bc404892e8a32b47948ca8455230d479622b845923c911a623484e70af7006c2cb45378a6e19542bd53f781d614e49fac08b018d4fce136842705cd4fc6021804705c94fbe33986930f22092c9ec53ed8e1607a414253eb8e5a1e043df53e98cf21bcc0ff82b0a7cf47ac22b9190a7cb134c2a98532a7ab0e4c9ea4691a4b21a429f1d3730ccd4f867f790d1030646ca9efc17303994dce2f29372a7934f245a28d9d0c0636c29eec1831f914f6e0b481670f254f663c7879102ea0e629ebd3cf0042042c1118382a7ab0e4403a50a7a152400c29490a6a7a73f3c851819123654f468d690370a5246ba9e7c045008e0e0a9e6c61908e645b29e5c013002a05e29e4d3c90c32181c70153c996c617fc5bd53c7836e06fc5c248758cda1cb43c4820d0d411fae3f58874a78b19ac474885f0d0e0cd435893c3870a1e429e0d3a9036e42829dfc8631097246c42553bd8d621e429ddc4d7248d4ee60db8ed4a76f196c0e553b5806a00dc93053b38faa25da9d8c1b722654b7612d92dca49b096c92653af851e1bea9d6c58f0bd922c648d88b0a75700340058180a75344dc9d3c1831f814e9601c913aa6e316949b8539983d2)) (q (ReplayFast.packedGroup 6 0x1f5469294490f261e3c35e8d1f0d621cd43d184d70cea277c4ed86af27ca086c16d944b0b0a164c2ca85f3004e341c46e88ef0d861bec3da84e10c455136239913a8d871dec361544b8ee6173c08692cea7cb312439993e4a8934cdc1fe87350f4619d42e885c30b7e341c35486af0bee16249d682470d7a236c47087731a3e22fc999830d03b61dec2d5822108e61f549818cf51a4a33a438c941ca5b70f943d8521788ea220402b4d218e261ed23eec4c109861e3a361c6fd0e321a142398cf48d231b0c348407d9a4201f469387810e521f7490b862d1a2a34343e492db1a4950c63048b1aa42f01f490b52d9923e250a3eec07d1a42349c394878119fa345468387dd2851485e96c8d2680fb348403e862f2862343203ed2171a1a346403e8d150faa3494a1a8d070b1e01cc03885d30bee511c1df839907d60fbc6748bcb04b217b499c9326a88f49d43db8d1f0e321dec67a944588e641baa21c087018950d63c893d7899e1e4a90bcd210c6633f43958d1900fa1f546928d0700e201b44ed80730bc21e3c95184cd0f2634543198cfd1a324f5c2fb93e918922384981882f039633a40df8403035204dc2e7876d286a1edc90b871b07862f2aa20c3eb085d50fe08592cf82ce050a8dfc2530d8d01f603e8d21237e4b3c68687872862349c39487c9082234943df894325ea50bc68a543d849e0e62a18c6311a2a33f4395866d0f0e123446c892d0d62163c3c785d10b72341c46192f52851236626b858f11b223daa0fc5b9118a236a967c62d0c5e33f49678d26a78b09b41da52cf9a421cac2ef8d210f021f242088d250f7e250c3c792f504a64b3c36351c193ba17ba43fc41d10fe502a8dfc07d1a3250c48df817502da05c4a0f83971a1a326c0df8d070ba64f1485551bf80fa50c40348d190b0233f40ba817100de34841cb8c9b037e1f54692878f0d8e49d438983bf0f6a17d4a1e8d0d094612348e091bea87b348467e872b1a0e1f3c69387d51a4a4f5c9d68c4911c24c0c9998ce908060c441d05431a8623464a0f87d51a4a17a468681491a3201f43c782530d8e49d438988f50d320e6498081bf07d605ec0e390dd287744f42db9140a8730bbc22d5431a86218d2964c1e9259147063278649238150de04380cca863348468c807d0faa3494a18878f04a61b1c33992751a2a50d61df87a119fa135c1cc83eb067a0fbc67487731796100c12c8585252950c667e872b1a2a341c2e185d119fa34642fb863927d24f5c47088d7189220bc472930319d206fc2018651035614a40e3817b22794f160918b1aa6d31c249b4448b891641be2ff93c510ed1f1e0fc834c80fb01f43e390398bce1e4a4eed2d30f611f7697b89490fb9276638787b08fbb10443df448b88da11cc68f871324bd01f6a188d0d1a321f1c81c87d51a4a41bca0a873f0a4e0ae4690878700de27644ee93030f221e4c3e18d1519d2341c36385d107fa163c2fb81bf24ea17b41df88db11c2235c462882f266623942dc930f03564c9c328848b027a035c03e80bd04ba1f74400506fa86218d281ccd19282a1f1ca1890391a1a346403787a30e7634543e18d070b1e17dc3ea8d250f221b1c33992750e261ed431184dd20db17b437d88e126660efc1fe82550756491467450399892343468c80691a4233f425185810196123405d906d0c9e192481c817320dd50ce0a088110fc150c63e385e30f254b3e38992cf0f6950be2c785f3123213542fa8cf5285b1c643da542b810e031aa14d3e90c062c6a3e3c7c71a4250a46868787285a3494a1586311a4e345439492db8822163c3df894325ea4b6c38c8cf509aa17c43038b1aa85b1f1ca1694098c625022a16cd21285250ae6868cfd091a1cac3c38d150b1e135c2f988dd11b623ec462869f0b721ac42e88796a8534cfc3e354218bf213542f547c79a321f1ca0f9420a84f347ca12c7132847188c3da541f8c6650523e3cd19282a348467e8d19283e1f1aa10c5e90f25507e39e872b0f864c0c68a83fd19d2135c0df87d51a4a1e4468387930d6216242fb85d10be6237447088d711f620bc99988e5035619442a9852919ea1a7c38c875f283b1edc1df83a0a83703ac065541991622372a0bc7190f6d50563e78d26a827163c302941189aa17c29f5c8b10a654eb63198cfd27d23452752c2510d8d1f1e75287c70c5e34646248ea50f8e4eb46928d210e5a4f9668393d78c6633f468a80bb0bee4fa446e88b127ca33d438c87b727ae1ed29f4c58927bb135c2f853d78bea0efc3198cfd1a2a02ec2c484d70be2237447088b1104a20bc299864f1636065c93f812319d20fac64d53c58b564ef645f88daa75b3a943e3862f28091f1e3e38ea4a74f13542f747c79892349c2128d211252250c97a894711de341c9d387c71a494e9e96d87910dfa1c4c38c86b11a3e33d49bcc77b26d311cc34247c79a4e1f1c68c933f8bbe1e4a99ec7070f614cee12d83a6915f22bc46285b8a64303a406552e584ae240a752d3bd1d4a4b92980c45f09413a963c987910d6234346908c490e5a19b498086fd0e261c6438d86c719ea2f2c03582572642128c67e80cb091a02ec49684d31d4a492447b53218c62345468c879d0b1e13542fc92f8a6031ed432985e8a5cb31246938d21277a1094494894325ea251c3cd872d0cda4b6c37e87190e36) (q (ReplayFast.packedGroup 6 0x63c9d454bfa97e17b4316947aa5271cc494946d38f3a2d843698b08a94f1e74a5354f191b622fc46e88ef1c36398c6e48b970b121dec38484730b5e1a2408b812303be498466f54ef8bea52dc70d54ed8e6e126c35454eb82462e5aa74c1e90efa1a1aa73c6dd074d52aea73862d28f652aaa73c5f5297d5396a548e330c5a37bca71c4d70bdd53863af87bea9bf0f3448e54dd862e0d3aa6dd4590f6d536639e8926a9af106499d54d5871e1e4aa69c6d10f61534613182e6a99f098c37d54cd83d20cd2a3fd4bf28fe17b2a5bc5890bd9525ea5b85ee9c4b01f47129496a99711cc3445497972e06dc1ef85f5292e386aa64c1f906a5525e5cb87770b12525c2f688e125ee209449d81990f62024c37e87070e1e398c61a81f904ce0fa415a54c78faa3962a62c7e30f61530e26b87330a6953061c28792a97f17b42f7858909ae374aa5ec1bf036e2e0aa43c3af0ee5389603e8e250c5e18c420485f500fa5006a3d85ed11c220bc981948715de50040db81a8a90f521c09f81a9035e02ec0db8b50a90f2db46ec81b7290d38962fa84091c4952163ea8b829c4b52149818e24a90b17b42f7858f09ae1f54a424e2591c220bc3ea8b83190606dca4381a91bc604fc71252d98626105496c54bb89aa4cb2a5cc423027e2464a5bd469035152d61069322a96721bc3b354b18fd21b7aa4ec31328e5525e2c48cdf0ef21e645cb81230bda236c97b88bf127616b4a4b85d1293952be36c85f0a91f1de4387948ea95b01fc01354ab8bea17b2a54c5f51231529e6cd86d319654b6e3bc92daa94b37bca51d49f09ae250c97a85eea94332ec3698dd2a92f2e5c66f830f0ef20f94a4b8920a93f1cbc939549d8ea21e143c48b9719be39a41f287b10e0e33d4731549b8e1a1ec2a4cc70d13b9525e36587b0a92b04fc24685bca927058c0a152d991c24bdc9998949074e1b5c93948df928217b436b88de8da716243c2830f0efe1b4c96c85f0a92307e434952d98daa1b6496c92728da71e1446d92f7124225243699272a6631e24106887526620d82a47c3e30f61523633687891241522e20a8d84a5cb1ccc972548989ae13546c75487883e51b2a42cde31c4b18cc712548381761ccc1635481a67217baa3fc63328f551f637c82b2a8f7163c2c48df8a8f304fc3c585d3261d51de26b80bb0e6614caa3ac313074151ce94083a0a8e305a40a4546f883e105462c546d89ae02ec2f7946b835651a641788e0a8cf03b428f546599a2320c48e8d72a8c7518c66e83cb1b05518e1f283d3194d51864328766a8bf137431a545d848a089aa2dc06b00de0712a2cc6e10f85515e39e87c2a8ab01b40e554538dba17caa28c0690b05513e18c834ea89b0eb40bd42a7854e1beaa25c165028551260fc94478e2e1a62a18c715090150be1f587baa8530c441d254278786508612c83a2a82b1cfc37d540584ce0ed29a2c3190ee541b61dd826d086d15969a285649a3f099c9614d1581064a32686c93b1a0f208c0cc4cf58d7a1e3a364c46308f90cfe44688b680fb01f419f8737280a349483686310c5a349c68a8d0d1a0e50bc97b894911b6231446e88ef0f06163c3618cf508221efc3648d1f0f1e1aa42e884870b71347e35886bd26f2347aa04c6b10f1d41b668c807d067e50546838d19280a349439b8675266e18cc6868d150b1e174c2fb944720da33d4a1088db118a50243a8877b0b72347c24386ad8d7a1ab2a04ccf51a0e3454a229426a0db1e8426e871920d95016a0494049937048c0cb46ad8d521ab4370873925fe326c11053e583b207ea977c12307ca16bc3d888c1127533a607582e69937075434949df88be1272361c61f28591afe39a84c1099e1aa219fc07d13be18f468a8c9b067e122e2f286be867f34342c78cfd067e347c6748d251a0e1deca1488dd11de122c3c786b10d861ed430f936919e9122e3bd85d10ca61ed438c86c319ea1ac42454ce9867e347c99b83fd19fa135c38392ef260633a41e3943125054bbe686858f19fa135c62492ef286217c2977c7750e0e4cdc26b88dd25ee4bbc49d94310f614bbe458885707fa1cd439980bb0a6a121c3578205089e0b2219fc7350d7a1e4435486ab048a1274233845f253a1a5c19f93d893bf326c03e85df13be1afe35f878e93bf326c2ef8cfd0c5e349c397807d1a2a135c3c787930d621af468f93e50e7251243e48d2513be121c3538d072852237447088ef11624ccc36185350f6e02cc1df82eb281609b467449df8f4201f439c867513be276c357944b04361dc49fc8d0704de50a446e88e111de4ccc36187b70df60efc977940b077a33a2a24c07d0bbe1e3c35e8d1f0d621e4c3178d270cea1f2469287a128924aac683942911ba23bc36187b7075210caa24c7a100fa1ce468f867513be276ca2586af0b26086c16d8d07090250a446e88ef0d861ed437d86570c3e4bbc58d8cf5036e5132a0ed33928154f9664d862f1a4e345467e8c49084a02ec683942911c220bc98b8b1a993718e431a8c9b19f94eb61238220993701f499b83fd0e6a1e8c68c8d150cea51243ea8d250f1e1ac435e8d1f27ca4aac1868c9b260633a468385f7275a513c47086e726665072a27c7a30bee4eb446e88e111de4ccc36183a704aa1bea64dcc49085e0ea418c87b719361c6c9cc8bcaa7cb346468a807d266e) (ReplayFast.packedGroup 6 0x3fc319897f00fa5364147840d08063162147c07d0c6606b41df88e1266620bc07f861f297a05ec0e38ed50e3213a43d085f52a2206ac0d487c100761d6c8a0815513060fc4a3282750c9244fc288850909fe3ee489d86fb00560344a8f84b3051e0a4c04f9133225e1fec11a87f09307055401d83bf0b664ccc4128ed50f420fbc18b83030da64aac8998197227a115406a802d01fa12b489a814106de0d1440a917b262125fe4709333105e20940d6861f297a071c07f817b0f4217d420481ab0eb64504a3a8d731aa6192489f8509166244ec2d281968eb7235c47288e126663b542e885c3257e44f418683a11ae6351429486508da72cc4a138ad28bab505c0d641bb80d20c2207fc5f52a2a52fc0d695150c3e19543298cbb0bea237446d88e125ee23bc454884b104a20bc445894929e21d6c31e80ff077e0fac1f681ba862b109c0f0c26d077906ee0dd807d0da6529c0db81e0837710440dd81b716da2b4c58487830f7e1e3c22c86d70e524fb49ba8b8e837710440d58c9b016607840dd94c108b507860cb819901322eec0918c0683770bb45b68ad30f060bbc3df8aef0e3e4fca07fc8c5117e49d4a3d894908220e6c3d0879d0f6e1b8437186e70dd21bf438d8e2d036e06f40dd897f13062d845a18b6d15a62e243c1937f0cd61dec23994450d1224242d786850baa08e40f481e101fe0c543f64e2d835602cc2a78e2d00fa0c7c1dd87730226119c2cb52bb89aa13e2716d4b924e62db46fc8da7182238b436a931c8eb74bdc4a485f5035a32eca8a861f29e22384445882f11b6218446e86570caa194c31f87a10c5a52243ad83eb07da0efc2089409257606dc22b8b6116a22b4c584872f0f1e1dfc3df875f0f020cd45c781e926eb1af45c452bb80fa525c0d5803d063e0efc2d98793070a0e4c22d813501aa4dd41d6836f1daa4504843913125564aec0aa85db005a08bc3f95375a35e46c485184b702aa176c07e93750281326e5a18d9b193632caa04c79d29465282712c1230b5d1d6e93a9489082222a4477879d0f6e1ba437e871b2a4a527c397807d0f7e0c7c3ad83b5084e3894972946d036e2b4a712d4091c4954965a88dd31b1e37a498e8bf8a9e323844128b97036e53c41df83eb280153c693a94f08bb34dd42ec5515997654540d6552391ae206aa8ad51707d60efc2fa951529de17b42c4951d8f9e382aa8ac8e1104a52f4a8a9400aa2f505c3115515a97a1f3c5c18e0b19a2048c1eb8196a8032e5c70d8c9b19bd32ee0d687a10bea32ec317863128020c7c21495010dde1bac1de94fd8ee6539608994ab8b2e007c0bc540180fa1024a0054a9827e1e2ca8a4cbb835a32eca52c429063e1e84a8094d9266e1bbc375873b077a18d43b985cb06fa0e0c122924c997732eca3fc5f528fd4de63c987b7070a1ba41b1830d077532ee65d88e09c4b3224639937918c532ee41281ad19761ceca5e81c71c4a1f0aa39c71b25b30fb43db4e258f42188c38c84dd0f6e0eb41d58ed50df532ee0d6807d297a10247128b510bea188c6e987190f6e0efc1f58197024632ea712c5f5260651b457785f50c4631cc38c87b7077e0fac0cb8123188106b62fa86250ca638940d694ab1b06237446d88e110ae21ac417933328e639b496c940b00fa0f04a6a8cdca8e7100c31786311c6637bc26b947300fa5364646825b24fe4c9c2269482a8e7100c189813f0f160e84a4b937788920d8a0d6ce250c4a17d40d68e6d29ca38940d68e6d26ee01f431285f5172a4bdc4a488e1105e0c7c7368411036e06a409b94a50c5a38cc3c187bf0e621ca4a398c8ca94b0c7c7368def0e5e51b43df8c8d0f0251ce2138e67043e0e0a9bbce250c4a194c2fa9377295238cc31694a4a6ef1e1420888db25ee21ac46289490f7e527c38f87291bde399c3168e330b1e04fc2de84872a2d06b671286250bea18bc3188e331bde163c26b85f111ba236c470885710d6231441781ad00fa53645ca8c8d06cb06dca7e41ad881204fc3c585bd090e123473387350d5e4c0c1028c8d06ca02ec39981ad08a60b22712c6250bea3894a5588e125ee4ccc49d93770f923614a8e875928e554761e394d3264d4dde3128e2529562384999882511b6231443586570caa194c31f85f50c5e18c4a8e807d29b24ddaa82cd4528da31629bbc5f502f654140db83df033244fc8a09137096e0fdc13a951f26ee548606e856b116a027aa8fc07700f2033480e550596625414577551d881252746ae8d450b1e04fc3c585bd090e12346be87352a2f1abc10294c106c93896a8b8e250bea1f245cb8e1b036e0f7c2c487770bda238497b88251276065c3d8811702461c3c66f8c3507d25432712c6250f7a18bc712831f08525404a6c93370dde0ef449a924d00de09141be951b82160512926d24d044600740bc5519aa1639b2a63c7c9298d545e3e48e24aa2b0e1c1878362aa27103412b9482aa23071ca87c17b22715276204949caa1b0e3ca6e550b8f921f3c72b5509881235cc6ae9507837e495aa82c3c72a07096c9935473878e100ca39550188521f0aa7fc6ef077953f6206946ca93b0f1ca4e54fb8e361edaa7cc31f0ee553de32484f4a9eb1744a04537f8f0649cc211813f0e3e06bc2de80b326fd53ce034812ea753354c5988d351af6162426a877b0e1211cc2d784f90126)))) (q (q (ReplayFast.packedGroup 6 0x1a9c34d918306ba120433d868f22fe0cbc0e7952b83de20de1098835907220c2406c8371019000e4058069094e000c32c85830a1a20d23fec35d039e084a001c16f02d243ec4058175232e01a403784a7000619642c140038a7646b425491ab09d23f3ca9590a301fa014c02784a70a124f4c0018481004a150481b80790ffa0272001c053009e0154001552f88be4c0435e8480aa5b1fe4400552b8a764ad2a94d0a300a6013c274850d1f9e4f4c03c8127051e027241ad1ab095214ec8d6480b8bc6129ca9491af00d219642c047fd8ff62024092832b065e07fc8bf40038cf61a3c8bf832f024a202c3fe8835013a000c0f75529894e12ac25891ad13be46aaa93c45f08f902f603c80bcaa4b1e3422a9196aa3f465c22a9188aa2b01fc07280c6aa231dbc1bf5509810603c40555505849207faa7fc24b03f953e6187838706694c4e01c9312a9e312dc32580e1270153be2cb8772a997163c2c38e02a97f2f641ee8d74a16700b4018802f2165159e11782148ac315840278566a9730dc40a446bb8fde240435d52ef8ef24bbaa54c25b058d4c0625e9300a94f073c0f554a5853607f2a51c3c107aa0f5c56054a185aa03a4180549f86de0b44a2e548d8832096c93f9285074551563e78b96a8031e94a7c537982de04d298ed2c502654b960b994550bd149e604c819c862b0c7c18a524f864e0eea8d0c0ed01611f7e0b28148865b039c0654261810205e207fd4a101fe2de49bc8e470bea500432b861f1c0236bc20881b704c238843c185870fbe0cb41df87b307d60fb46658c1b0efe048c04c9277033a38fc410881f1036212c45f893f0b5e1efc23686d70d32077c927432d863e1e6c93a8e3f065a525c63f842727890cb66d784730e121dec33585f5128e251447788bf12421a242d781df065a528a3efce210f061044700807d027e1f7c1df83eb19961dfc1c3830f02460cdc1b18a6f90ce217a3efce2100fa04fc0db94a721f24f6c0a4426181fe2de40db93791c8e1044a0086570caa52843d2862d1bbe098418f87df04da109c78183bd25561dcc9e8859514d7021c0bc47df96f206dc208861f1b5e31fc05d87df07da306c18182ef01323f2c81880e501611f7e30f8daf09a638043cd8a6d24ea38fc335877b0e1211cc3ef894711de4b943448c1b03be1c6c93c47df9b5e380493a8e3f08e624a4721848b294e12148d042618c3e36bc6ef84d31c8e1cbc0db8e010f3601f43c2949f128a252c430888b263a0ae413083bf07d6526c6654261928e22a4477861f1b5e38045358a6f073617d493a8e3f0cd61dec3848473294a240c27c86890b1616340e8807b013209843ef531d80fa377c723841118fe10dc05d931d291a40dca1b83b8a94b187c6d78e0108e61c243bd866b0bea251c4a288ef117e248434485af061a0c3c0ef94a3822e0d4c665540181fe4de4a0054a181fe39149bc87c91c8d525e21287310f7d52366ef827304da033463f8425291950e61eb94a0a6ff0fac18c87b70dd20eea9bcd43901fe2de40db937f0ca6195c31786311c42377ca4b807d081204fc9bc933721f6390c0a4848d00e2128c8d653799c4201f43c5813f081206dc2158c7f126620a4416886b11124c74a519378a92f10a4a4b537f81fe2de40db9439294a01f4204937ea94f0efc1ed87b70e36306aa51c3ad10a21edc87c871b07b6306a9bfcb790c46380438c87b726fe0efc1f5888719965286430949b8efe0e1c187948982460cdaa1cc0ff16f203fca1c86570c5e18c46ef8e21036e522499b8e43091a525c03e8409027e46b487d84a50046052aa4bcddf12fe5364a1b8c7f081a523605d9036a91303fca1c862f0c62377c72283df1c4217d4214842b00fa31fc4998829104e23143f18e0100fa1e2c09f87770b0e1ec42de8707090e123471f86ad1c8551fe20494a8a8db0c3ca465465863e0df2a1cc0ff1c8a50263ea8e38a80338e49d4c7cf1c8d4dfe98187b718fe4c761df83eb07da332c60d83872871456e3978e2d8f061efa65dc7772935326e1f3898293b31ceca8049838eee27624bfc31f085253fca80492787721bbc3e1475b863e10a41db45d58e12532a147c7fd101506b618883c1074103fe07f817b035a17d42ea88dd11b6238414788a9117e209499986230ca6195c493898308221d6c1df897f281606dc6a99139032e10cc09194d5194d1d6e208817b24ea4ea4a13875b2815260e6c28b970806509c0db83c5186a44dc1f79400924f175414786230cae238499988db117e237445480ff035a17d43178631124e1ecc4c18409081a100c03e94d918b1260e1df87a112fe06dca44817b1daa525c89c87c1130601f4a6c9505264e0e8412a830d0df611a43b94983a8ea04fc6ae497f877e2cc436983a107de0c44584492782f649d49d48403284e1d6c89b915b264e51d40db87c104b601f44938aee8eb70f14a7d8ad28bab03fc2fa947f29de17bc2f686d50eba16246a98b61078a21fa147c0ff035a187ca5e817b038e3b5438c87a10bea2384412882f26660a3c31b86350e7613742ea86fb077e09549938b311aa654240cb807d024653646538c5907de0c0c5ef82ef22650a3e4709333035a187c07f828f0f9e2e0c6b983c528150a3e4709333104a06b430f94bd01fe17d42ea83bf051e3614a008403284e0fbc61a428f877e) (ReplayFast.packedGroup 6 0x24c2484c7d70fa6242255dc71705652426574827915e122ae46b887690bb0bd41424755863e0ed23a9c90510891d06481885c84f31d4c3618adf15c61d542fa8ae70f3a162426a82790f6e0efc3a0846d08e62bac92f86990be22bbc35886bd03be237446d92f70e062bb442588ed10c219b4390890311562b7412c8abb07de2b641888909066a1e1c1c2933f15c922ae38183bf28e62aec17a828b0e8b13b43a747418d862b7c3a0870315dd1d0657786c315be1d5457384d515c616242fa85f111ba22a427a855515c21f343188af289f753e4187946084fb23bc46e427995c61b0c56f871315d611cc577871b15761d543d986fd15ce13543ce85f50ea61d64181866b23a609f4344868504f21d043a3890509f509f64788899115613d427c874504fa1fd28e9d1ef0e921d34479c68509ea230645588f08eb3121426492588eab2b8c3618adf0ea61ed43dc86e10dfa1c6c38983bf15762bac57784730eaa0fac56e830305ea1d6456d939d06260ffc43d887911de21ac34286b10d662bb4355878f0f2208142ef838515ca1e2c1b0475995c62b7c5758473071e50d4242875923fd1d565718adf15d611cc55d875315b207a434488f111e6230443287550ba2177c57285870b561d662ff8ae68eaf093410147558f1e1d5426484848eab1e3c3c9838504a60cec10191d50b42474a3a9c75315d61dec57147538ea6560c57847538ea62b7c3ac86c315d11d4e577958315e21c4c38192750f6a2b8c2fa877f15ce2b6426a83eb07de2b7455d82590ea61f3457947538eb22ba43a987250c622b823a9c7550ea61d5c97c55858d7a1e52ac1c77715c51d663eb8aee8ea31d643a8875710d623141b185bb2b030e142e88792aaff1e8cabec3170ee555ee12c839eaaf3075411055778846495aabac31924c20d340b6812eaae705ccab8c0f5039552463598684a5830e3c96053638e2e524292ad2551ca10ddeab58169028a4d8c2e083770ee555be962955caadb0b04107556b821e04343b9556980fe039494680ab2a2a0314ab3c4dd0e7e54ea782c1691e0955962d2812981fa04a2ab1c6e10dda147aab0c6af0d8d149629286e70a39146628c85070df5557e1928271077555760b5812eaab71a7410855598a4e5452aabc839041e555615c80c4aaa700ac06e87e0aaa31ba437c85208143060c050554f869204c2aa6c8a31031216e2d2845d08e90bee3f7885b05f54d462669350aa9703dc2c155498a22160aaa3c0f10b0155162328582837701bc0dd55438612093caa0c2510f2d54fe26184a2aa7b1b843768520aa771c74a6755359102203aa93c17111e94ad6039806b0b011a2e07693de86f70c5c1bd450b8e72087c355447f8e361eea232c5010a261bea095c15b01fa16dc0a04003894e11fc8c4850b01ee46bc25584b1235a46ac22f847d025646c40018653094e04ac8d8847f2312142c07b91af096246ac25c91b5095646b422f868b01de14842e184648d171a2c240400388fe462428580f7235e12ac8d6812b2362000c25389e38b8617a2285c50b235612a425891ad235e4a9c28591ab096246bc09586592361142e23f9189000600e428591af095612e48d691b504a24a8a285c03908fe462400184a72a764ad41288075008e460c253812b2362006402290fb236611f428586590f6a1e341c0919706ba27440238045070a0d741c089d70c1a278a95ac12b2362000c25392b508be54d42539526aa7704ac8d884a70cbe14242c155398a1a03c400f80aaaa6f044404083af02fd11fe09591b10006129c23f91b5256a12e425a91af2356117c23e95358b8617a42b7849caa6704443b9553181fa049aa92c1d903fd4a9609280018002026a782c5c7028920d638a8692901b041409744fd86da1dca23fc12b2a4a46c20ebc28f024d04ae25b84ad235e46b409580eb206e075c29d847e83af12dc8d7812b01e23f3c075903701ee462403584b3235612b48d6845f097646d42538f031e0a13a427e850b0ae2127c34d86a50d4e1bec8c181d72a62073c8bf84998d1e12020ebc27504fe45fc34781d703f904ae09590fb096646ac25691ad08be012425b91af097646d400184a71e063c149898247049a094c128918322fe465c8c481cf06ba2034274850d09fa142c7e7827f106a40dc29e849f0d4a126437d4835809e015415e8079254a083a23fc4bb236a12cc8d584ad235a117c253847f0d1e45fc33d84b7235e015424f857d0d361a9c07880f723063f3c8c481cf057a20d2095c4a7096e46bc25691ad096646ac22f812a906b09fc108883503d954c60278055057a01e410892a5813e1fe441d412b8a76173424e40038256000c8d884ad235a12dc8d78069094e4a92a94c0810155203629d857c901702340bc412b800646c425991ab095a46b422f84b7235e12ec8da8055094e3c0c782847d090215bc33d868f093e45fc34d86a72306073c09590a302c605b496290fb232e0d74109883b106607bc19581328257000c8d884ad235a12ec8da84a7096646ac22f849f0d4e460c0e784b7235e13f47828f030a161a9437d8509236614347e78069022e06442d0812b065e465c0b390fb01fa54a481b84998112031a095c05300aa07bc406812a80070154253816902ea05bc87d91972146178c4058003235e12ac25884b9235a46ac8da93010932)) (q (ReplayFast.packedGroup 6 0xc40178f1a897312e425a8f78a69f073c9a755df8d3a3d7aaeecee1030a3aaaaebc7f10fda1fec952c8072549574601680311d6d56ee16a83089ddf3bbc74281831d653bbe0c28eeeab53004c02c80aaa6d70d24ad94eef831239ca2e9c4c12b75000600085d30e3637a632987b4820337a46c784731ba50006aeb83ef2ba2174c31f83ed0e361ed4361959f0f1e56a4000817b1d550006000817b1ddd00060ab86730cee120cad982752bba040478d8e7b0b4a4dac06c88cf03061fe4000937082030404aeec29f2bba54a4aef41018d6219cc33b8483020216940bd8ee8820317d4080496b920621ec1d24101ab66567c3398677090642ccaf08b5d164a25ac57e8b3916b20ccc0f3870902021a1422288e924c606b2080c4d502ae12cc9b5937111a6040498885f101b2038496b55e1830605ec73b47f389661fcc9b555df88b23b72aeec06d12211d2e7c3874b1e8d568603095a09d6b3ad42d28f70abb705ac09a55d98742065c411887cabaf174c38d86570f6957560828132aba7034498855d18ba61c6c3da86530f25573e25587ecab6719cc33c95b295d30bcc57455cda4c6217aae5c01b0155572633f8f069d9f010401e8eceab8f1db433a86770b9e397629d849e92af255c72e55c5874a56e636e85f0ab6b19cc33c824d03fd4ef69de85ac92b33c1c2d28f0c8fcb163c2f645d38fca0fb41f786730cf21c6c2e9806d00d60184ad0891103fe33644ac95492b7256fcae195b50c9e3de2ae1c64f1f1156d633995b4ab831f5c5c455bf8c9e3c7aadcc6731e223bd478395b58fae19fc5c455498ce619dc24049598382256266cc06100d603c407b926c92b30184ad095a88ba71c6c1f787e52b56256466c891126a2133c2e981c11cbb3c2c3248f0c8ba724441f785d2922319cc33a91bf1d4a56b22e9c6eb2b5e1f0c3eb95a30eda01cca1a87dd26a2133c1cc89110b9e53645b68b612a86174caa48f0c99b325643c7937919b206fc72e55af8fae5152aa4c4590c9e3d0a72ec78f0f221bac33a8f110fae1f3c5c78b972b5e1f0c72e8073048a56ecadc8ef699b31e3c3c886f30cea07047888ead0fae1f3c01695af1df6110c11e8f031cba01cc02e8065048a56d477b9549007e3c2c25c80e32b763c2434e8cd90d720474adec9010fdd56ee33a86770b86128272ecf110f221e3c0ba86f30ce619d433c81ff27b23bd4158836f00663bdc72e807500922a7cadcc69d1e11397633986750fba131c7848f070d3a19fc72e55af9e221e443c781750ce60a641278ef506124f64a6c8aad1cc62ac433f8075098e3c1aad4c17b1da92566ad495ae92af19343278f8492ab255c4ac807492a7254c4aa8074ab571c6c3da55a5806a5692ad4c06100c60732acfc16d02694fc61978f22960f19cc33a8b09160e1acc58253cf898a03c42868582a74719cc33a8e131c361acc70b52cb8ce619d402f805d0d8d1f963f2959e9e9f3d3c74881831d793d3e0c3818b1ce53cb6ad187948fcb0fbc38d95a927e24e8c3f2829f080a3cf422a84591e9e56ac7814e8781e255224ebcf890e9a3d223f2d5a927e21c6c1f787e51d0e50d23f2d3f12b520fbc3b786750e364b2cadc8f2d14f64f3c4d689d70f021ca410687e4ab734e8c339867500d649b475287911d0f4e8c74395b78f9a2e0a796d2cb2b524fc49d183ef0de61c6cad78f2d2b6a101478184571e9d56d60ba8075049e56f2796d3a30cea19e43c7879304a64f5411184051d0e3cb45c08ae9041a2c62743c4051d0d56bead593df0f254e8e0308063039a4e8a965d3f12b520fbc3b786730cea1c6c96582fd05fe3a943c793d9279e56bc9ef93a2a5971bac379867305624b2c17155af8ce619d417f93d51d4a1e429d1c977080a4e8a9f8c3ef0de619cc33a86790e3656dc9f895b92b5e07fc1588ea52b754fc63de83ed086a0a7c37586f327e256dc38d87bd07da0fbc0e384332b6a56b2ad7c6f30e3656bc17e95bd84960ac2addc79127b256d43e68a80ab731ef41f68434ab6f1ef41f683ef00be019c0388073286a1f749a889112b6e1e3c2f081350c761bac378876d0ede153c0bd8435022a030c97455b787de01cca1a89110fba1ef43b6878d0b9e18daadac6730cf20dbc1c881ff2b6a0bfc9ea87cd14fd56d637586f305620b9401980e527a956ce12581feab631df433f8334ab5f1e4c3c8806b04a24f7cad6d5ad1dfa115477d55ad88ae116479a4e87ab563c0c22c8f3d053e3a1c0c18ee5255a3ad2ad4c3ed2b5156aead0928aab531f346b9559f87da567c59581c72b39567e1f786eb0e36567c5818b870f861ed41fe85f516e606b443e92f70bda16245ad55a784a60e62ad2c10501024ba2ad1c6730cea01c403786c6ab4301ac07980ed24d9567e0e383ed2b3b05ec9dc559b91c24ccc1d05599899a565e07b85808bb30e641ab85d9028156563f985d6867f0cfc2b155938dc21ba417355918e2e497aac7c45f090156362eb8479112b2254469558b848a0892ac4c1d503f5561e077928cab071abc9d686a8a9331a64126925ea8cf1c7415a52f981de03dc28f51d581ea519a8e9c0f327bd40d62c785f291e711cc4794af38496080a576c3eb0f6d2baea098605293124b6336892c921324245774ae7834a40d2572c16502892b8e3a3853095bf0c3c3c5884295bb059c0a44ad99172) (q (ReplayFast.packedGroup 6 0x5bf2b7fc081015d5bf618c96fd020a4984a7f834eadfb0c64aba81fd00de092c097834eadf70d8416296f990ae21b2b7bc10302895bd639982ef04ae52c20eec21d03b95bce01b8065006a018c94b83548aef009423396d68aeb15dc2ba54b189ae52c4a41555fadba557a4b5c79f12d55bc638d8c06addf0f5417796ed84ae4fb2b75c3d707aa2b1ab74d5010dde5b3ab73c1e904b22172b72c2670ea95b8e0e4850b2dc3130c24e56898e6202ecb4487beadbf0c7c1dd56dd803a00840bc51c189aa18148e056db85e2095c3a982869fab02641f08fd4adb3213c49e568786225a1aabdc311079255ea926d24d044d58963369624aa8b03c4aa256d18dea5b4223ac4b308e9485e2549216868305b41a055eb8dc657aaa78c15f29e14fee3d293faa7fb01249fe49078e06241a93ec4d524f958be3d2962eacaf08ccb2b4f4d8dc63d32837c58920dd51163bd9444a4db1b8c93656d78e6a560a53bc04514ed0a2e06d828aac3b035cb0e54a7845a529a42dc4ad10b555960aa9564aab708ccaad552f899254baa63c7d3298d5b0e07796c2ad671504a0d567f849a5acab0fc4e12cfd586632c961eab431b8cad04cd98dc63362afbc6e32bed553e0b6954e86f70e3c1bd492d8e5624b205ec0d10179326e30d8c9aa94b0924a5254b982ce52e248dc2431235242e3cf890a91d7093c475557980fe5862120c2412af15b560b5880cab1f12f4ac756d3898e55224efc4bd13bd4b3625e92cca56f00dc95b56d1856e023c0c056cf88521d5218dc31d06355b363e68e0ead9721f497b85f0ad9354ec28282b0ad8f0fbc3db56c5a6720e922bfc57f0f7d4d061279340ad87092414d830aad8305b496248958c82225241ac47d106a1202b5fc4b701c61f82b5ec0f1016124761e0891cad7712fc29d84a2ad73497c0fe41ed839e07b2b5bc0eb0a8250aab5ac73f0a9d5ace34781fead6303bcb4156af88ae43e2b56c0f10a2254a2ab9c6652ae55aae16e86faaccb05bcb32812ead530944b53c0f706155a96b3c8b7316b218345bd40ad81e202b2938c25124e15a8e047808d0df55a8607a8582ac6f03c4b1b431b8636009a48ec311123a573419b569f8e1a135430284f494ef059453b48958962167c2758475912a11d29a2c7a526891a7e36e86d7116223ec29887470d3d5a7618d831d26115a6e074808aad33134c27a5697897e127a174c16b03850b8617486ef05c10b1e39382c6ad2b1af4285569399fe18c468d5691aaee20bc4a59272acf759ec28d568fa66e1b1aa18d4310a41147628e85210e2a563a9e2c31f27895a26b4481aaa9231bfca48568d80e21202b45c0e728555a264168948ad0f0f2c1d0568581da5a0e040928cacf359e42fb85fd0bf62d8ab40cb731bfe186c71d567f814a09a4048567d8c3a186c6cc567b8e3a4a34292523d891a1acc91e51cf83d2473ab3cd679170a18045ad56798c12180c7065531829e54c2b3bc16706e2050a056c50d015959d606381490c5a072ab39c4ef032259c603c9670acaf0b04b2b567181a20272b37c2950df5591e22e9646acdb01bcb35c06b038559a60e7820eaccf11940555665802a00340b784cb00e9598e2608074aab3556424856618cba0712988d31111a6176ab2fc8a300ad597631f81c6acb7195c0e355e381e2578ab2cc54101d6031ab2bc69d0429595632d81c6a80713040b985c3280554ce29e80c69e773ce479d914b056f044ca9942ad855a1ba415b565389da47c2aa6c1412a9a124ab28c01b2519563602a80512b19225644a85d6ac9f1324240559183f656440ff564d81da02aab25c89b092616cc0a4564988be12f423e56478956123ab22c25300e9590e31a86370e761f0ab20c245073158feab58144ac7b149c2b1563b89821272b1cc07f01ca02aab1bc50d015558d61b48772ac6709349515631820a582ab17c319257d58b6006801500e958ae005801300e94b16962812ea54b1fe4952562980d201ac1b4833d0731589eab59610ac4b247c47b86a282634b1409852178082117490b5623a476098c0dd434182620d043b94085868e4ab2041c083010a1beab10c5c52c35587e26581690b8a17a224cc4c9093156261209588ac3b01e4276809eac3705a4a8d561981ca4a32b0bc03301da01d229cc5390a861beab0ac4a908ba123c23a8891113924761e0840112394d9e1f7847e8907118c2414db9a6ca36e49b3860d0c22365a9b2d3651b714f269e482d92c2a186c30b8b3cac2b0b645ac861d1b2d0b6630486010c0a2ce2167c2cf05b21bea145c27f013d0a0e14186d10515584e32b81c4ac2305a42e28144ac1f20fc109410f8b96043c0a2560d8a8e4fd2b05c16f025d58262a5849ca4cf01b49335607803a0312b02c54b2855580e25e854b13bd49c607b9270ac0300c425993109247248c7cf40018e3600043db55ff9dc2062473b4f4d8de619cc33c95f7015601ac07781ff055d3cd679a8f3908a63d32050c0d901413cd6224844d1e6957f604392e8abef1bccafb55fb871e56caafccd1d07fe35daafbc2b52a0a0acaafac4b91efe12c47c454a78662529aaf9c15f02ae3aeaaf8c0e52bdf01fc06255ed806e00cc15a55eb8de61dbc339867905660abcad295eaaa0b19cc33c9504abd70d3c0ff55e982c6040c09755e782d60732af2c35d1929578e28880aaabc3) (ReplayFast.packedGroup 6 0x96c1cf5823b046306ac14c3c5078e2e62c13cad72d8e2c32c12cc1f2d8e333ac11d6c7199560861e283c115f9607e1e29474b03b0f141e08b0aa9cf494497a94e697e31c0c5f854e7a9ce17cabc4c70d2f11606e3768522b0331e7c12c8705120560363d0980cb02f04fc71154d18e7e5342c0ad333129621f497b98138b1e1efc36a85f2b023181ca08580f81c61fb2683c26305c90a76683887c851b0a3414e86faa187428c0c690c288f71c54979847b004d2aee1338aba88f711ec28d57078176530a3f5c25b079e0264178839f0fd65c1ac06c73f299d5d5e30d8b82866f048c1e58336ab730c4c3ce98092eae56e2997c39f265e1ec264dcc9b2fde24c2a57c31906a60414aba4497892e11aa1b0c20d10f221ac1b05359926e24c449088d7295d242eab5814a91f723ec463487592164d6443a580b8c360f4cbc255b9ab720e9a935c41506261e7c2c498090be61b6636e86d924d60e9ac04c41506265d4ac03d2b706fd4e5e37f82f129d24e5c9f6564d81025932c02c3f124e95736188825903d20e94ae68338a16307a41f090b0b0074bfc1bf5801ad4605da9f5c8dd0aaa4faabffc0b305d55ff693188e8aff71804922887d26664bdc49e97f4af0f135cbc357f98f865fde39d8634afeb1ec43679246afe71bbc15957f1a78a559c1fd57ef91ae52dabf6d26307495d8e1909762afd706dc5c355f9880a57e2b63c71b2d8d5fa659f847316fd5f9e1a18772af374944bcd9248aef7215cbbd56f7806e00d41a9416382c65bda885d1892216067c82557e3afc60f741ed8b84afcb0fac9bf927528e65c02a89c2ef2a254bee336872d041a4beabf1cc2507be2b32bbbc4032eed5f8643e92f710ed5f6ebe18c2305de320abebd7db19460f646ba54bfafae52fabefc67328015f761ef8b2aafb70f1c1e08cd2813f01e4068809eafb3090c18057d7878e0f0c612530d8f461cf498657d387825f4abeac06902695f4e1e28b02afa30f7c1ec8b02af3b5e741de57cf88060e8abe6d339296d5f2e062854eaf93419c891819f23655f1e26e851eaf8b135c2019294af870bd41798ba6af8306dc89b5747ad465d1abdfc18f1f715ef64338882af7706dc9f05405863e10a41f69404af7305ec8a1484f909e2382b67c2672d9d5ede2fb93e8af6b1cd435454cf8e360004a6757b3898e1212932d2652d315ec63898698af5f09641e184032d955eb601c80370d3111861318460af571ac4a7654458b125112bd4c059004d36063588ced0a163602bd3c66d0e56135c4814809901222dabd2c25705de5d02bd1c083015d5e860db8198af0b0c4c3bb9784af3f12ec988579d84ce0feabcdc6db0ec60e7abc2c5872f095e66af492c0af2f0e3c3ca51eb887a47aabcac601296d5e4e0db9256af23180430d8b7caf1f46cc1d691a69eeb048c4e54eb59d6a3dd2bc6c5ad0b5e5e2e2599310986330bc3598c30af13134c48157878e66240abc2c78b24dd5e0e93188d7078e180493d5781808e0124357577f98820bbc5dd577d8c02186c5bc577b881a520a21ec43d23ed22d645a8562aef306dc0cb443b8876114c8d946958e2a1a52464c7870cda135c24688c90fed5dde43b9775a67206b29d0c023004a4e82bb9c5552d315dc63c58920aedf1e7c189939d0f1649aa3a1c4730ef619ac26a85ff0e0623bc454890326d21d0c27a443d887a4642bb6c40104b60e8abb5c5a523955da61ff9474aecf04cc85a52bb8bfe4aeabb2c02508f65262bb1c323004d5d8697a92510be21b741d1575f8dba0e92baec08102fd5d6e10f837eab8b235c93195c4aeb320940cb56c5ad8a21da426c82310995d5e43c85f10db2248242ac2c510aa1a82baac7350d555d4e3cf88db11c2248499986db074d5b26263847c91b3236449653638b12180c9ee41f984c6118438e82630ce651240fc96c888c319cc38b944908c24d8aba8c4d725295c16b828180ae9f00dc01982acad9716242ff84d52d964912ba6c3c507862b52ba5c01f004605daba4c4632e914d8ea2493632e93132423e5747856e0602ba2c403081a316aba1d19120aa067c887574181321c44143573f80de01a4180573da1923fb40c191a6ae77042cb3b5739831e06448d3573782da2032b9ac26706320fa41dd4d1f87d2347a867c58909ae17ca28bc5a9219d141628285170df5078621581e0ae6706dc843573183765c62a07c8ef1152503aa96d52d01795cbe04180aa9087210c474446188c21beab96c0ef01615cae37086ed0a355ca62638480ae4f454c845818722655c9635e86aaae4741748d3819f22354f1621393c483f752640fd847ca5e3007c978571588c211f2836d06d076d4f863019142a7a7015c45d85628d2f1af4356845f8d261a5c25e845f0e2a11f28fac06d00e2070a85bd1f7216e16848fa4fa7a7c24f4c0c3818b1f4d2ebeb8a8baf1869473e1ea91ceae430914111571f81e25a0ab8ec6b31cd55c6e91d971981e6070ab8bc25106155c5617a82ef191d5c4e15b8178a65301b499457118c32180c6d954eba9d6337a5d7c2f3175d5c3e171932505d55c3600f80c6ae170c94b6e83bc83f7526403984c903f54bfe97f822283f707ec34957098812103462557078e0a0a1a351c72b091a23643515705803e165ab81c0e90615232646485bca9331a64a4c81fa91f723ec3515701adba))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc33a839107261e3c363806d099a070c4ab82c91cb159ae33986750f22568cb358792a71b4e343c886730cea568cc42966b899e1b1cb358910b10b1e4c9c6d38d31030e3c66f538db10a4e341768385310219cc731832b310e30d4afb80ef172e4aa4c44c1b71e0162169c682ed070a62041cd86731cc60e3c66f9885310f0c443be825903d24fb49df8334b1073c8c33f8f7ca71b4e341cd838f07e20e6cc415885986a620e00083f4a71b0e3c9c6588187860f1cc40538d8ce6398c37986e32b66337c15783c1271a30d2c40cc35000239b2c3fc793099e3a92c3ec527019557f608595fcb0f7133c363587980d61b1ac3bc7d3172d61d62658580ac9f19cc33b8f110f1a593c4ac4f759eea262aa75d4eb1c3561ce3eb8c26a72f095c9cb51cba396193c3269236a397472c32491c6afdf1f4c70d579d99c22e640918e1cad4b5fbc40d534389964d0aa7bd4f72cf25a943078e02af0f024c0cd4847908e214abc0ce630fae393ab19ce5b0fae39b21dbd79d076d4ef63e98aaca5c3183c9de512ba16a061c8c34a038e2e1af43494a0185de0bd44d949fd9036235c2f649f58bfa30024f8c347073127b6bb1877293cb27944fa87d713f927ae24684f893d31cd4bc049e593d2194c4f889eb0c0217fc500942d13c927a632d8653225627a431689ed140613e439b9780a2571964329912b0cb6012400a801300864b840c0902ca5c3067c8e18529238d44ae0248043008a44ac89685292035280e3c3801500260114318818113e2280c8a187290afe068487745b182ea17a22c6c0372c65162e09197871276208c0cd8095012e065c49b88bf127223bc3bb870d08e632942ea92ef0b6208e425d81e30b1616340af92e0b0e336143e48d8284831af41204ad995b24b8ab44c4252d1161be0a78151210d61b61ae8212a927040ca4956638092598a14ec3cf01320a74a1056f9a6465be41655421879e5082c35c1672a35484e90990c90b4a486ac34c60307ae048cbbc541da83a52da164c0ff0ccd0b0e16486d705855dee201927f09ae096cbe285f3089a5dec46e58678e5a0b12c0ac783302950661eb90a08a6b135cc1d94190a6961962c7981529ce0e9c4a186d70f7d618e25f84a0a5c71e1c971421d8e6a087435743618f120d829cdc781273550a61e59428b0c3096ca4193952489617e30194b6b0bb24e447794e8b0b7100cb4352dd8e121dd430287b0858b104c96e820d272a0b12c2cc24d03f9615e04180a8b0a71354c295855827e43e2686cd0d291d445e0db9188a0b341648cf819f222d4bee2c786090bd924fe12b82ef25f51d7646b893f0bde17b436a875d0f7d614e30385ef2a4648fa971c72b25c561362c285f2b0531dfc0918338a49f04ccaea924eaf0f187438692daa9932184a7c4ae3838e42823e3c3e92e6a0c64a6497370f8d24b604080268feb1cac246866d0fea492447c88ad15c624b2b7ad829166a0f7c6c35211806e00d41a842418e6a5ed412086aaa18f431c2d49210ad33183ca5b534f807e4d3a6bfc79f1afd56f620696f4a9ef1854b5254e18fa6354aa6bd4e10be535fe26b8d7f10f6237499dd4d70eca17ca93fc4d724fe209c97a92510be61d9499d54e191c220bc0d748c18e124da430588c0a7771f6c04b87e0a5cf215c9735075a07a196c83a5319836a025c0cc42858512036c142529391de4da2935c2051269230646096988ca3065c2d28650a3bf47cc82e82bd23bd09ee36e827aa4cb11cc9324d7f84b65e1a6bec473225135e69dd860113b935c630483d3250521ce439838c9acf1e2c93549478f064a4a481c58908e617fc2d7479b8f361cbc269890310f6251ca70839e91f723ec2de4d518d6648ba48cc91910ed34ce07b857c994b185c9b4937d0f61326e3008c9a92335064a3b457f8afe24625eec40d26312cbe038806f0d8e1e5a27cc4f91afe1f4c6be49f783d2614227ccd7d309a35c44fb8d211af2354437f86c31ace34cc3da879d10ee13542ff847330a21c6c46e8bdd11521d0c13dc27b09f127de4fb984d1ae127e643b88dd11521354239870929ee51124fbc5f51aa227e44fb861f165e34cc6b3858910ee135446e88db11de22a445f8ca51af21dec2398709288a61449b492bb0b5e13d411c84bb012e047c3a395bd0d7132966a8887711c2209493a83bf036e5de40cc8123013232941f78bdcb0a321dc13e85d4aa631304250428f851e54c2c27c087030159162669644a4fb181c388809924f95ede304983aa77b5edc0918589277961363eb8d7cb09722c429a534f845a4d3ac24c2992b11611e0748308b08b55ac0a158438b821dcac20c29f2d6104b60b5812cb07f0c9c1de583d81de0c2aa44c3d7291150561369414b077163c9ee58398bfa538ac1bc607274d5e9642c95890d555d961ed97a4ae73060cb9c570b8e2a5d92138c2712e155d361e3974cb06b19cc9a245d58ef61752a67c7a1299d4da63bd936883bb0c840ee54e98e1653a22ecc1550bb14d662aa926492430f2c1e78bbe86c30c4c1b092dc8d97162430093590f621b2c367892111b6491ac19c5890c0256e236dc8db11c2248499986db074960c61e48c36b05b2e643018e4888bf01c4c1642418482117ac17c7132f595a662399698a4cb134c93256998aa65a62c16c0690af941968d8819f20c956e620a95b8b057) (ReplayFast.packedGroup 6 0x19a43a386831e663c7c7c08f790d3a19fc73046838ce61b8c33a80f70cbe2a6c3da971c8cd307943c782c90ece093c9ec820b1e4a3dbc47583471d7e19647498f7f0f1e177c16486f10cd219cc371851f1f1213b467c8dcb1b7e367c6d58aed19b61a0c2ce976f1a711d9e0f2878f0ece07946f484590ce622e473188651c6239b432d94c69c631b8c9c687b491731b8c3a687d711720bd4c4687b50cbe309a6f4c6730dc63d24af08e632f021f4c3a3878f1cca3d0c32f87b48ecf079433980010f1e1d9c7a495e11bd2398a3b3c17500021bcc37182b103ca0e14339845911722ac47318e6d298e17942ef85b51c6a161c3b38cdf072a585c432d3f11e211d9e0008e6d0f3219cc73187750592349c33a8e690f1219a4187876710ca52245cb48b988b21f4c3a687492c663e243328f1084170794164876f077e082c1a9878f27b205d4035824f0386166622784511df5082e37183bf0f6e082c12782450b321bcc37582e5077e1bcc3b796f50776168e0828a6a8b331b8c1df87b705921bcc3b796f5086e0ed2105c2c9077e1dbc0b683990dc61edc37996f5295e0eea0f2c6f30ede1b8c0f287b704161664b9b98948b33094c3c692cb3102568c98986730cea46fc3ee82c903ca082c45c8f671eb6167c2d185991ebe1b8c3db876d0de61dbcb9b95e90776173c76585b71c6235846888e370f120c4c1ff926e91731b8c3db85b48abf62146e4420b8dc607943db82530592568c1cc832b0ce619d48df84cd094e4b2cc4093130f1a19e4358876f252e07f42da820b0abe1f4c1ef8b968abf3d9c7ad85a51d65082e0ef86e30f6e0b2433986751cda39947358d290dfe1dec3c4868711d2226445c891725da082c2af96c3311e1d3479a455f8cea39ac39086731cca1bfc55b82752ba21bc437986e30566147c1768dcb0e9e11ccc49855f1ef63adc744815b031e575a0f2c2530592568c1cc832b0ce619d48df84cd094e4b2cc4093130f1a19e411286b10de21b8c1df8347068a079418588eb04ea000428f85b5194a393c3e998971b9532967318e6d1b921dec6524e4f8ce61f4c7328dcb08e63dec7bc95d10ce639946e5855f08e63cbc75b815b269d16d6bf78e1c83cb4b2cc4082532b464c4c2da82c907320d1c1a286730cea46fc3ee84cd0f1a393c79a874d1e8a623cbf78e131c3a0794c51c0010d8602c279acf851ef23ae47a185a52fde3cd40008e1c9c9f4b2cc4082532b464c4c3c68e1b1c9e623ec478f449c9f386c35884591c9e593ec4092a89e4f147c3144e4fac9e3ab2545cf3f150f116478345b58ce619d48df84cd094e628c544988104a6568c9518a8d262639641648d1d1c9e39545458a870f1a19e411286690dc60e64c529859184e0c2c17a8f3f1e823c9c7a18f151e8a4a2c341820b0fa63becb19815f01c22bb49888d770b6a5dbac52d8a30002531c72d567782ce58b4b3b58a38f1a19d433998a33136255ac51c6730cea46fc036928ab143531cb19589f8ce619d48df589d8ce619d4c4dc4cd237d5ff6a7497fd2af56266b15928c9d573b540c18eaab12f3c7c73d84ed1e354db674484ef1ef10f469b683e307a232aac4ac3bb2de9624e7428f5b09da3d8a652c7071949624673c8efb04fe3bd2bd4c6790cee0184bd44ec182e25c6274acec11d2a067c76a588b848e088a76cced91dba09fc73b566b82e61e4aaf0cf150cfe3cfaae4c6750cee171c25055119e2619fc797491b8ede19d433c837d123654429f8d5c91de93d56b8e8e6499b33af49f88f548d431e1c3504c31899e55825c9c6730cea2e4c3598b8c85930b243e982c92cd619d43398c312b461e341299881071e46fc26684c919b21bc437181353122578470e8ce12f3a2e6475c8eb707ae1d342398eb31d5e372c475851eabc359ac33a867318620e3c164988b2b46094cc4091bf099a130c264813519b257ec00086c3061602c40e181e51e1611647a141e58e9a57847a08f151e7e3abc73f8cdb02b6169406e84ed03ca485ac48cf851d761d34bce8f4500020c2a9d1cf811eee13b474545d98b6e176266ccc312cd619cc33a91bf09920e3cc4082530f1a568c164867319b237a63e98e6499b319cc7098001185e0c2c17a8f451e7e04d42d28eae9863622cb3582c90ce61b8c1c8838f2bf61f4c3c78c311bd23992618c78f2da61bc43718c311e4a3dfc66c827505ea07a47a48cc306164be42398cb499b31e3cb698f7f0de21b8c66d8ab9156a387461b937308e63364c488dca99b700043618c0908e62fca618c6750d664e8c66d8e6b00021b0c6188dc524ee2e4ac48d2f913ad623e75785a51e7d62367c48f4305ea30c2c45c2c90fae59ac339988b2bf60e3cc4082530592393c66a87d32c660004c39830b05ea07a478a588bacd60b2433986753116393c72a86b30fa658cc000838f2bf661cc66a81e91e49622e3eb82c8b10f072c48858858fa6372ac40c6730cea61e60369878b0ff19d4339987f0f213cd617a8c08986319cc33a8c309dfb3cd47808efd088e3beaad0c6730cf20a6412481fc9193163c464474b8e963e32164d66b310219cc731832b2cd656cc164878d310a00047368b97036e56847888ef50cfe531c78385e52a915686ad092a8b10b0cac3398e63186a0f540f48f1907f61b8c3da8b97036e3bd49c6c661038d0b26b35938d1b0a)) (q (ReplayFast.packedGroup 6 0x19d433b84a7097220043c68f7f095e39747bb4801894e1dbc3b4867517263dea107cf2f01823b340a78cdb007e00b43b787690cea2004107807102ea05c47bd8f0701b21fb425c8b93895a571c9764801819e1fb425c80eb01ea60c225cd5e11ef1083e79780c11d9a053c66d803f005a083cac38f3e841f0304766820f2ede3a8a107c215041e20047b8420f9e5e0304766814f19b600fc41d802d06be083c0e78f1b1dd200dc25c96b72b921fb2400c24f05aa0e64a50842f28865cd2060c2151002059cad78f712806030479f8b9329123a2478e8ea305aa031400d8142a913030479f824f02ce085408b876f0ce619e4a5288eb252d3c7640095af1ee2500c0608f3f1e3a129c0b382151e5e00fc01680d1029217847bd815b2ba13c765c9824f2ced2e4e33a867700da03a407b80ef1d463de474480bd0a4e14a45c940c182ce0854797803f005a1bac37986750cee0bb41178f1d05ca050c00d95d7291201b406080e701d6127c7838f791eee055cae75489842a059cad78f710de61bac1768f1d05ca050c00d95d71e5e08bc01f802d2bea3c1c0ab94890fd957d60b382150de61bac1768f1d05ca050c00d9674abaf033c07180c70a823de278ecf1d019e036c06a95d71d113c76797822f2b5e3dc40b38215007e00b4afa94890fda055c0ad8f071ef63c740e55489894e52247bf82532ced57d67978167042a00b4c408f7f29125bcc0ad8f7b0b8a0522a01c167042a3cbc01f802d0572500c79f822f057a3a8c0a1801b018a033c07380eb1e0e3de40ab87ed2bc312dcafa878d1ef556bea01956d88863cfaa01c167042a3cbc01f88ff005a55b47bc94032b5e3dec0ad84b72ba3336c3f655af9ef2174c3c68f771efe57d434e82330e8e1ae2ab6c167049e62749a880f70f1e58b42e28146a807038406e8f0709134a3c74442159e5e0854244456781ba1fb210ac3711ee20d5c41d856700a2055c0ad8f071ef6500cb088f7700360854aaac78d1efd0856b2b869d1d46085407395548acf0dc47b88357107600b433986790ace336cae88f7f29125bccab681cf1e3600dcaf08ea301aa0344ad755e1808a57f4774556daada084c1078ea30d3a0ae4065854b1eed57462b383711ee2059c1ab803f1076094cafd8f1b039e55b41078ea305720aec0628f3f001601fcb158e89094e57443f655af9d12529479f4cdb8ce619e4116822f04663c6c79f8f7f2b425294c4e95e11d11159e339867500da159c1198cda8acf033c1b88f7106ae00fc41d87ed29123dfcafd878d1e363dec0e784b72ada3de40758ea289130d5c797803f1076204c016876f0ed219d47668383029e03f40a085b32fd63cfc117980f2b0e01b406795af27fa1fb47518f77057a12242b35587ab0e5fbcc18cea3033e3c1ac07c14f01fa05042d9876f0ed219d4038817527fa3dec0958f76ab5f1dbc3b4867500da033c07593fd2b5e1fb2ac3d7ef1e0e037c3f68ee92d6e3de4b029586afdf072c32d865d1ef63de425b980eafd75dbc75180e905aa510c7745781a5523c1abb7c19f2e3b3b04783549f849e19d433c8225293e4bf41b982d31ee23b340d28ea2ade700fc11987ecac6700fc01e8f2f06e63b32af0c1171eb65784127809308a23c1c079838f2bee0c2aaf0cf79049e233c7ad876f08a23c1c0b880f307324a5cb79858d09721e347bb8f7b0c92176c2d985b702923b3225cc673049619d425384b919b746fc7bf44b999b612e425780f72cc63dda9ebc0f327ae070c1c295df82e61e529ebc6730cea3a941c293d6abaf57bc75155d181ba03447bc8ea3008649c2ae4c0dd1ef156be7bc958789563ddaa44c4a719b612bcae48f76a7471dbcad0834f2a094e7e14f8302a69f01fcac340a980fe02a2727cee92c62393a976d3fd1eed102e2058c42a513010c02382eaa4df00047654f3586a20fea0f2c1e51e69496637886e325f2147cb1580a883cb0794c3f4f898cea19e412182249edf06fcbf542e981ce0ba279ac1e50f226204ad181c32b593cae01a86790cee021c08280269e4b1c043838e629e3b177c0a44ecbb1025c5a75fc173273d3a4e33a8679048e0892730ce6107ca0f2c6c34e6197320f3459a43d187a2361cc188ce09c9f19347bd420b80e201cc1cc41e58416552410581e524b138c67188f809bd337a47844e319f121a747994de99dee1a747884cdb896a12ec7bd49f182da27c2652c6750cf2562a5c9c49f1eed22e67bb867f1e390b267448e8f0b4a39ca105c1e505921dbc3b486730cea19e410592892b660d141a4824b03fa0004c50878f0bca177c2da93fd11723dfc75f85a90ca63e3245cc675172622e4aef8f2a972739a43e98e6a91732e4c45c83df1cd922e63e988b897272e4c5cb48b98ce619d47aa4767849e5a9a341c9591d5919a61a3959e8417079437886730dc6082c3b3824f0d062ab455888b919b61e3c33493730f4e5fbc97c8ca499b719cc7318ab1155a19d473482c90cf20894378876f0ed21b8ca88869d0f1e4dcc2f285df01ee03bc97c93fd2746372245cc6831cb219cc731876703ca1e3c0ba92c72b5e070443246838ece093c0f286f10ce61b8c33a86830fa61f5cbc096331caa00043db86b3061661cc47592f91d262e1c04c8dba8d071dbc3b381e50f1e17943b486750bbe4ff40ba82c90cf2093c11286730fa6) (q (ReplayFast.packedGroup 6 0x13c42cf8d94894b0b2406880dd0cea19dc24484a50a963a9a164c2c91d1622540de8e79019e197474680d71ce2581473b44bf897e571a44ac2c91d1619d433b8e73091222542524e7385923a2c2e981bd1cf219d433b930b093e571c44ac54b1d1a035c73842c9912a001c22e8e75037a39e4025846d1e7e39c47a88e8d01c639fc0958e7d1ce63d6c31f86570cb63a441648e8f09d616dc23a4e739ce639d4003846d0ede05c40b993a31d02246c1648e7b06a20cbcaf24f5b837a3cc473c4f51837a39e432e81c69e7f06f473c80cf01ae03547468e7f0cba073476681712bbd225673a81bd1cf222542db8e8f0cb606f473c816b1e63033c0e54895800e11747988e8d037a39e40b5804b019e001c79f8e91112a4edc7474f3f82d6584a798c1bd1cf205ac06796609e5f013c02689010d6d22e629e8f2e8d3b001c23688b90d3a54423c2c78506266192797c6750cee5a5a766c4cd1d99123e22e848e9d9f3a340c18eb89d7703a406041cf839e32947674ce984a64c4a649c6eb0de619d433c824504460894958836f01ee33a25bbcb9116be18045bb48319f16061c75d48059de2063477043b58b6e56520e7c041007e3cc2092cf031dea04ac77b81cf01f601fc0728ead0eda1bcc3b78ec3022a0e0c1af98412aae3c041a983b5100a20c419894a7024a0f3c6494f2b8ce619e40fe824b0f213c6e12992b89e0f1d1c4eb4ee9846a0af4b344ecd8ce619d47524ca586e6329275bc0ed1d113a8e3e481e49d13196c9ef4e5d9cba36443048d8c9cbb181c30e8de09c9f05ac9474c17808a042c1074a879d5a3c3c0c88e788c4f016cb8c4007800e5b4c003954909921e3a054c5290b6e362a003c0071d6e57a47668a870152189c32e8f06972723542ed4a87950e1b8c378851b1efa2a2e3da93c8950f02a454386571e0d2a1e054865329823d440038eb708a219a47ad489d808652b2400c5110c55189e0038eb7033e3ba425c8ea28153189c0038eb70dc6305c78380a9150e1eda054c6251c9e02a2313ca8b0152001c75b86eb0dc622743c7879304a620045c9862700021edc1a389f12a020fc2400c89d0f26001c75b86f10dc6146c40086249c9f59e47be489d9c9e00040038eb70de21b8c3da960b0c46006c28f928d31022272727c0a90de21b8c3128f7d0a364d9260bc16b2ae12e4e3718f7d0f6a59e2545c1e5000e3adc3e487cd0f9e395c000889d3102568c76581cd151522763c886e3100319a43db40a990023df431286e31726305c78387b7000222740038eb7068e02a260bc00117262b2c0038eb702d6397474481cd0ce619e403580f303fa3cfc13f8f1a972720047be8b93182e3c1c31180071e563ada66dc5112d79305e0038e4f1d6d2e4e00080071d6e305c66d8e89013236b47958f0703122e4a795c6f10dc605ac78ed1d503993976076928d0036557266dca63000e3adcad28ee897273d6c0038eb7150f19a4054480190022a1cb404b7596f6184459e4b078c2618546d84a87900253da496c6e30f692276565867316ea19e4580820103d23c6a400c6e30bea1ed225cc0431e55122633a867730c50b4e07681cc841f19e433b8033125904ae12182d325f9001e003812b1e0d001e0038f5127ae3cfc00384551ea104ae00380a988ae3d42050c2b107e1001e0038f3f150e028407a865d2515001e003971d1dd202840c181871d125ab47be4007814262747bf8ee9022e1dbc3398679000e3a24a5298411e363d6c1a98331160d001e05080f7000e0364bc0400781423ba400387f90152026c03c96b71d45030616a94428153028413a87668143028479f8a8701824aa40768e89038e064405440c182e2028479f800710660304797812b0ff2083c244449581da4aa2107c20f013601e4751821581ce4aa2107c6730cf209d413f94ff1e350286050971c8153195c7be40a181423a8c0d18f712fd63b34b9d8ee88143001c41980c11e5e04ac4038043041e3c6c7608f0702ae0284019807f25d203ec0548f5b0662061409240a1800e3b0478387f90de21b8c744851f042a09d400080a126da18a47be421581d2093c185420f8086093c00386730cf200dcad981fd294a0d1419582751d123d6c0c792a5029e3ba4afe8ecc82573de4339867901c6035c06e8f3f1d463a2405494a5269e3d6c78d8275294d0306652836f1ee2527cab64007805a1bac3798813000e3294122837306de527c1ab963325fa3b3425c8f711e7e0b9c0a781a11e0e3ba407396b72c0a3de47bb80e302561fb47bd823d2aa9001e08b802d1e5e00fc10a80c11d9a053c66d84b90fda001c7bc80dd17263a22003c0071e5e0304766814f19b600b401f84b90fda033c40082b9019e227426584bf099a3dec7bb8f7f0b6e1a7405a849530fa3a8a003cf2f01823b340a78cdb005a00fc25c87ed019e085408b820f1d122e4c0038f7897271dbc339867901c6035c0708f3f1d463c1c12794a5015205c494b4007818212e47668f2f1076227440084cb097e13347bd8f771efe16dcaad869d000e124a400cf2f01823b340a78cdb005a00fc40984b90fda1dbc3b4867510023decae393fd1eee04ac1af8f712fd63cfc06f978090033cbc0608ecd029e336c016803f102612e43f68175100216cc32c85e8900305d407e814f02820d7c7b897eb1e7e037c9c78f068973) (ReplayFast.packedGroup 6 0x127494e958306ea1aba506c589142e1b0cc17806500ce1b1c3c793850ba2511450d8a0d247a2862520d6350ee628b619e93d8942f1b0cc1782770a5a018c030806500ce2a6c4d78a41142e29943188a2d152624662aa891893df00cc01c8d50923b18c4317849c84ef27bc73a8e2b305e1f342968061006a00e403289b31526260418482770efa266c523947308e6048c4fd90b908aa2472479c70b11e539d673a8e2b0f9a266cb6389c29ceb09dc4f7ce2b0f9a286c36189ee84ef14b413a93891c561f344c08277148d38ae3e687c9154d298627791fa8d2b00dc01c869494a714b40308033006e019438e8267147b0c24158496f861e25ba4f3c6010eee1c344ee887692372a4c45c8a1a914f1c5434c452d8a5a1f243e68aa70a5a1f343e788a70d8629fa453d82f0a5a1f344f38035001a002c01c8a93143611cc453899b12365b1c4c089c3024605fc84948a793ce14b43e68a1b00c2019413a830b130209dec178a9308e600cc01c927707b6026445389c31fd63f741f5844304ee27ecb658a6c93cf279c52349ef8f9e29fa4f3c7cd0a59274e01e9432939f0c5418f92d1043e24d24cbd5b1249525be335935e92d307a47ea48e588125e4a3a8c70d238100a601a8033005244f480e8fb921ba61bc06892168df3533c1f846a7878e6072328c1bf036e25da296c52d0d4d14beacd85ec8a5b14b42978a3d0fae291a297c06300c214b44b481b703861cf4006800b0f8618bc2168179146e05144e7813f21b914b639e806300c20034005852d0a5e073437c860302f25eec31186250e321edca6c93030f860efc1fe94b711c2235c412882f2666239432889d5303e27ca328c7a300c600d403381b9274a3b540d58a910ca217a431985c3257e44f418685290742279a37cc52d0a5e25dc3eb89808a5f1cf40318061001a002c3e1862f0c620ff4215842d02f2070c297896f12ca257c4ad90cf1ace04fc376c75111b514be30181b70a5d1a066b3813f0ea114be01a93a52286194c548452d8e7a018c030800d001625cc29687c30c5e10b40a28a5302f2070c4e9813f036e4372296c97300c6018401a8a61039a0704296930327561bb2296c97314c20704307806300c20734006800b00ce17a40bc852d0c4a450a296d3a50e7a018c030800b006e60bca6c93030f8618cc53289d313de170c1fe80c7145219ac189879f078a1be480e83a1225e44f44cb93330d0214b429782590dbd272e8de976b21591bb654893a48d4f293c71586a71eea272c4d086ed155a0fb454cd82f153200d4006800b007205fc849847314461f5c3618a889397293c7ba898b305e2a644e5806300c200d401b81e924ee288c3618a89039a070484d4e7387c25732738c71d056138ae5278061006600e403286a7305e5b1c54c89a113162ab418587d705ea2a243618a231aa311cc04c8fdc992b0fac9da4b6b8ef6359a548d1410b4a421a547c3172421246e1f686ec91e719ac482884527d922e638a97ac916b15546a8489d8fa62ad23cad7832ff624c4a6946f9806a1bb41f78973038626fc0db8123210d1bb6131871b2bd91a9e9de8ab4897f011c02186f90dda0baa25cc45b270e06b2252d6710a5222d2164c24709861a9c36341bd805600ecae941258822100c62e404d8fa62cc2025c70911e5001602580050cba0132060d4f72cf25a02002c04b000a0304003846d0de21b8c28d91a12c7200049e48f8701ae3aa2060c04b0cae01360e3804b837a3b5400281bd000e11b433986750cf2012c785804d041e0b2402380491d2e035477d94a51d9a21946f48a90809b06f40258f0b000a19cc33c810501823a5c06a8efb294a0132060c1bd00965adc785404d800e5ab47878ead0b5211b433998411d9a3c04432819316b9012e00281bd0096013406786730cf2035c0718e971df60b2425c94a501820492244c78d2b590b2601986790cee2272002c2c901b6129445c891b097e12240028f411d8e036c7a285b7037a3bec06795e701b6034474d80cf000e11b4c478b57012e3b74b0a85272855001648d88b9097e122425282c901a206f4067800708da19cc33a8ecd0f2a00141ab8f8925163b0c74b8f0d1e223bdc6f48f0906be16dc7818e2b05aa4fc4a21936b1d562daa002c795094a0b2406881bd019e0014095928b1d2d00163ca891b1d9a22e425f8489094a06f4025804f009a033c0038a8f25163c3477b8de91e1211742db84932a9a2284002960e951f1e5425281bd019e4a2c761479592363b3445c8794897f1db425f85ce923722e425282c901b6034406e81bd019e001c3b78f0b1da23a9c7a18f8502563ccc9458f5312360d740e5816b1d724e8c1a885a51e3e0cbc64a48b991720b2406e81bd1e16129454748b9819e12949ef88b8951f05cc79848b989960b2406d80d1037a033c003846d0ce619d474b8efb008622e4766812b1bd21e449a0803710ca2a3a252c2c9094a196406e81bd0cb63c2a252c76d0cea19dc25285cf0c5a1f7424f44a5859206f42528e711cea39ec739865d1d8539ee32e8f0c9ceb001c23686f10dc619542914e738c7e036c06881bd0096013c00386730cea197474b8efb1e123b34095845d0b6e37a42498da51c56226c23988cd0bad39c625282c901ba06f4003846d0de21b8c28f8f0b1da23e047c285b70cae3e140038f87112b)))) (q (q (ReplayFast.packedGroup 6 0x14b406283e927120194033895312b6259420380bb20960eb480f4033801e4ecc064806100c600d401b9261038614b41f49389001a002c014c1b702f244ca007c029058a287c064800f006a00dc93083e9133e261c04c852d136e0bbc01c806300c200cc0e181b71f9500467d6819f1f21003e01489ff007200cc01b800f077e0f0c156899e801f194401489ff0a6a2784032852d001e08844db8277156a028455097550d7a0042328c0290a5a1c344db4535a726032201cc029019200e429a852d271114d6a248010858b00a445c8011954e00a429689b705e614b40308065061200a4064939304ee2ad454b852d001e019403382c50d8e1cd40089582866704fc86f4011805209dc55a80110c621faa008c02904ee2ad40088067093a18bc3f542c580522784032852d001e08844db8277156a5d5455086b3041a4762064c0290a5a0184005803700ca0b1432880c906660c2429a86b1123626dc5538a33143e1a543f182f3152e267c0f480bb2081246e199891b0fa6286a48dc7e312361f4c4cd491b8fa61f8c29a86b10d2a14b4030806506120b140148037152628041fd91ce8a6b0ccc162853512ee286c3f1899b2732246a4bbc53506660b1401487d3143e1f8c4cf939911722a5a3f1c52d00c20194184802914a60fd4ba743338ca20ccc51780290fa628ca199c3330a6b14b4279c9b3005214b43e989b6866714d4199895f058a00a42aa8553154e266c53f877907c618bc52b8aeb14d90cce05d80610a5a019429a83050e66134c033865109d215f400580c9058a00a401a8033006e00e48348f9b208640244bb90510a6613cc13f8331066622b4a62899e8a6b1ccc269806100ce1944274857d001614b406482c5005200d401980370072019429a80bb20d23e6c821900912ee13cc19883330a6622b43f187b106124144386c2f3154d072e37081ca8a6b02ec29a80290aaa2a9c38682c50ef21e64399800b00c214b432880c9007226044fd8311079a096ca6f932f10f613ac75097888a6b15542a98a7f00522a9c399895f07fa02ec99b8a9d0c5e295c536848d0c0a14d24c0c00b00c214b432880c900ca2654184800b00c214b432880c900c65d3c4c083ad038606dc80e4995806600e482f84ed1f2d25de019803920d213c47cd497385e25bb24afc2771139194613b8651113b2ab4014889c916b068c0d290f48ca319443188029154e1fae3eb8a828ca31f4c31887d514fd0b164e180290fa6271a0e6c55520a105fe2149382805314b40308065061200a445a852d00c200cc01b803900ce05fc50082c5239e19440e68c950f6e27ec38c83c30b06286c7ec965323dd194601b802902fe14b450082c5239e268445a87d713561edc37087190f8628541fe89c12dee325418689f30fd625da162c8b5305e018c030806500ce29d43eb8a92839b27043eb89c282ff00a40198037055a266c45a8029006600dc15687d7133100a616288b500c6018401481cd0a5a0fbc9c483eb001a002c4d289f3132a257c0e082ef02fe44ca162c2c5272600a2162c02907d6268429682c5094310bc99b42c5858a60bc03280670d8d0b16014852d077e268425093930f220e1416289db13662a741b0c3ff06c10b1601489a10a5a0fbc9c484a1116a018c03081cd305e01940338651058a26bc4d589b112a61acc0e09192858b00a44d084a1116a0b143eb8a78858b00a41f789a7077e4e4c3938651116a0b143eb89d48ca314b450082f313211286296800f00ca4cdcbaa822106de2a3a0e5c52d00c200cc01b80650dde28f20a2c7b50e360fc2050c25b30cd00a64d088b50f4214b4031800f00ca019c01480a10cea1cd499b950107520e64ac18793255617a2050c029134260bc0328067014210a436393d88143003c032852d04462684c1787a100ce1f0c36386eb0f1e4f64b13831f070500a64d08029266e19d40318061116a072c00589b9077e00341f881770e361ed42fa8651116a14b405089ab0a5a02843eb89b2814314b40308065061244cc3d082f3138627ec0a28a6c805326e41df80a107e2000438d87b50bea002c0068177001e01942968223116a00a425089f30fae27ea250c3fd00c6018445a81cb001614b406287a1006a00dc328814512e626a4b43901d24c644bc898908711060af49c5414586220ff401a8037225e0e84843832f10fa44d497b96350b0a17b2014c00b001a05dc1fe800f00ca14b4111806300c222d40e580c51342004401b8067134627044dd89bf12aa06e4bb6927f274a21f48979131137a4bdc1168633296e4e9c250814500510286032852d00c2268401980370f860c2437086ef014127be3be94cc93732684c17852d00ca019c9ec842f2d1d269e296825b04b226424d0c277116a2a243eb8aac9317194c43b878f11ba1ac494948b5942e1b0cc17827700c200440328067116a293c5038a470c622864513857d1486127c36385550d664e1491a848d146d22d650b86c304ee14b40308065116a26e45118aad1316269c4d0830505e227ba4d3c277116a2ab4b6394731eea2a6245aca170d8660bc296806500ce18c450c86c70f1e174450288b5134e51144d44a05940a511451448b580ca60bc0338a190d8e018436186310afa285c01c8733141a28445368a6708e622d250cc6310a5a0034007801100ce1cd499b862f0b2e) (ReplayFast.packedGroup 6 0x48c4de4a838efe4b821bdc37b256e4e4253fc6a3185e1f346154907838e44e2351ca7f181e30643518ba9120e30843188a98920f241c5e48409037e2a0a351cc190d4630a43de8a9715111a8e4838bc90f12083453f8c0f0d462fdc3188a888d471a8c60c4a7f8c6618bc5fb8c2114fe3062550c0cd0196007403582209537163cbbd4907920e30a454d8a899512308254dca9b1831241e61594d917522a842148bdb0f3e096c4834aa7871e1e42483c7d30fae30b461086c30c6218bc5f68bf7120e303a550d4d917521f0c39d8bf70fa61f5c6168c210d8630145f6891918312a5e6178631266e2fdc31783fd09ae303c2c78a9b179204fc54b8ba9153b02eca6b4a9b8c5e303c2c7863117ee4cdca6c842917525dec5ed4a9997ee2a5e39e858f09ae1f0c98194d907fa2f6c5e48313027e1e2c2f986ed2ea52a4e3bb97f4951f0c441e0839e95131f5c6154a7f94fe2b3a541c13f035220a44629479180929fec1c88dd11c222c49998a7f28ee2ea498194d917b625945e44a7f8ab230aa3aec603082261a43ae881a94f701a41cc49a18d6653a2175c221048a091c3c8426d8e7209b4213821f062a2684b87808705d529e6038945094ef0934129835094eb143423e4a738106599a536c155095a16dc2ed456b8e9a038c2b549078cda12344834a6784b2606443d83a294cb0bd41778c6294c719cc3b94a6184fa53d4a2246938e2e1a4a52bc6bd0f21294e2658175006d293e3b283a0866f22f442f877f02460cdcac085ac949713342c14a47a602153a057c0af0162006ca7942738e2a1e9437d92b304e65c2c0134a4384960e623bac7070eea27524d6c789135928fe1c28796915f00bc018877d0d111dd69be802f00621dd4344406582ce0192298c787091a1cac26b858f115e14c251ed365134a38ea51dd23309da3fda51bc15502b64212005c00b192528ce0059342945f002cb3149ed801627b223dc00b08f528a600597628aeb002c2ba4a27801629da511c00b2d390c6e005831a943f002c9384a1b80164fe250cc00b27f5285e005926c942b002c8f24a1380164f8a508c00b27a928360059372940f002c9aa4a0580164d5a500c00b261127fe00592f293f7002c97449f980164a8a013c00b004d01d60058074876b05541da47318e6215fa4f9c9f313f2481427691fe93f313c453049f39fca3f842758fdc93c32b1456888d91595276e95481c72072070a047c08f09cd27563ba933c939f4b8c975915a938f089ca2e82470f2d242e3b6876b1215270e00584cb266927061f28d0c8d971e6436548c98e5623224ccc727133126fe20f94b4937b1df473949bb8f0661924dcc41930c126de20c927e84f71b4413d457f8f0615fa4d9c5f713f126c63bb8d78935f5e44c1649ad8eee60ca4d5c76b057d26a63d29414934f154478349a58bfa2c1a481c77b1205268e1e2976c866f1dfc19b49878792261a272c0eb2a65123e254848e80c7139403149a1884e273a24bc593092d267e0b6816f0f2d266e3ce94b093331c14b6d49958f3a56f24c8c7992f110cde1888336930f1df4ae6485d878a5e823a1c70510b910f63ce8742887710ec21e49818de25b424bbc61b25dd25961ff981e92bf1c0cbb9495b8016133c128935692a70d2cc24492985365ac21f3c3e707c62c32328c3df0ca1246e1e99768921f163c2de94c31162231a45cc3eb278922763e78a808fd7227445c87eb142628ec305890f12e91fae44e88b90fd617e42fb8a088fd7006445c805f08fa2274487805b00b207149e595a912c61fac8b984ed1f91243e02d8059037207149e59142913b18e444e8a810086012443187c5121d22e645c86390092010c26e854f0e6e5ad444e892914e226d492a891b149124a63e58a63135a29ec51f891b884a1624494894325ea17b245cc6390092010c43188b914c628fc300890f8f6a2a1245cc8b9121e17ec2fb8a4a921f28ec3068a72913b2ac4546889d1173010c024863910c61ed244ec7d11571218e37086e70a9d211e0d181a521fd1fae0218045237a41ac0cf912884fb21dc13e93688a9b15342a386fa8fc71714a3844fd82ce043c27e98448e1b1c347fc84ad1fe51c3625584b71fe91a5e990854d2d351a5600596448ca30f641ee8abc8a6b13b4145452d805603743f744f3ad7a02ac151808285e3095c178890f108e5d02250d22320ce14a491242c5805a00ac7d042bf82de4b1215dc38f063e54341a883e9256d09de15f82bd23c509be82a90470576419a0e5ce13062209641e481cb29d25fb447441cb8792384c0f4870b0d62072c431884b2dce386a0e5c3111c261df4064d3c30669019e0b3984480cb0dc4c22406384de030c048406191ae498c93d4039801601d49a082510f2100de00580f724e24d043c840358e725a54b9295890d2d00cec0f9339302100a6005804526f5003e9128fef09da4882006c7770c022774923400b8a5a13cc0649393001e1f4c4af852d001610bc006899b03961f0a006c95f0016003c064852d07ba0bbc3e9800d2726276c05084a11539003600787d313f6002e13b889d01924e4c0648035006e49841f4800b0a5a00345008990801b002c0648035006e49841f482f305de266a005c0330c6203240308063006a00dc93081c30a5a0fa49c4800d001600a403180c900c200d401b92610016)) (q (ReplayFast.packedGroup 6 0xd42056c4c501592ae63e987cd15712a163eb87d315092e9617a82f3174921be43788e092d7134c4b540ad81e202b27adc6e50dea14827a9c2f3173d3d4622791949e7f1f34c504dbd82ae36f2799d001210e067c83c4f31809212f403a4f1fa056067c8754f07846a4d2a781c58f0ad13b4601d90169d7303f40a04dbd82b6053c8804d7d82a2057c8414d0d833e068c83f4cef833e068c892499385ea0bcc4c940adac5602b25f2c1a1200d2dae0788582811b02341724abd8b9a052a51dc74d1ff5276e3a690d8929b1b8c378851e80cb4a7c032490b8b96242a491c6550a1e29e244ac31f14311c369e0818912451a8e01294988ad3135494a449d8e9243c2241c749205d0ed6a518af707862af21cfc1b708aa44d2199d0e52272067c81242c9837e06dc581421580f24072054c0a90d86071a054c1c70cae59543c982152caa1e4c95487b50dc21f0c0e383b52caa18bc38d86e30f7234843c9878f04a605c42ee8eb901521e84b14839f0ee60e3c1f5834709060b243a6807d093a0ccc7cc84eb1f390cce27784ed20d50b2682a8f95200a3bdc82640a9acaa1e843c9965b0f6a34843dc86e10dc61f0c05484830ee658a476040a9acb61ed437081c70c5e18fc3748d210f1e177475c83b501ae02cc3de87a701521d343ec894d113e1a8c98194d905ca01f4164849d066612ac2948568893b36f46cd8da71b5e2dac69a43338aa20ccc51d922c866713bc2758ff08153596c3da86e10f861ee43c9878f04a605c419982750152127475c91fd240e17747f187b90f261e3c12994d913e23bdc85e40a9876a15442ee965b1d7227cc3da86e1038e18bc31887a10f261b8c3c782530f86019437487b91a4202cc35194d905ca27c4164870d015247e490188951fbd1a8eb2d87b50dc21f0c3dc87930f1e094c0b8833304ea12761cf8467871e5102199c1c70cae071c32d87930f1e094c0b885dd1d72127409b83b50aa21ed469087b913b6119cc3c871b0c5e4cdc351839f0eb20e3c1f5817b17ca27cc5f38333178112764ed83b50f4201b407680f3093a596c3da8d210dc61c6c53f848519de35f46118bef1a1a182c32484732c4e48c26bec5510e9a1f5c4f98bea9a1b308c5f7860b1af933be3da86e10f8601b469084850e3629fc37187b901e603b4034806b076a1e84317865b2ade34343c9839f07d605ec3868be58e9a2b4c9e68bee8e1b443c8868fb11dee41f224ed65b08cf0ed43da871b038e18c45f28c070aaa2fd2147c28f01350ed6b2a87a10f261e3c0b88253076a130c4fc989f2cb634843dc91bf266e58a43b992ab08ce127431881c6876b17743c78793076a596c3da8d210f721c6c1a287568bbb03b476043b5acb61e3c75c8cef1d8203d43c9806d313e039c067825302e21e843da8d210f721b843e184fd2c520dbc3b995a713e2120c19583eb2166071c317863f02f63b448b583b5246e12cc2ee43b58b523bdc7f08f9b1f6a3f5c7f98ff90e1a00ec11a83b49def16a4278819116713b4686a90d721a63ea4840889589e22252760d2a90f253ae6760879299df33bc0e34ea7ae921dca677c7930f1e094c32b87b51a421b84ab0880780da4aa22eec15b0b4a177446788072aca43aa44ac59f112a04fc677439f873210a41f8404dad8e013456d8317061a3a9c3618eb9157e2c4458a825907860e7cbf08b169d733a9c02686c315a62d845a1939d10fa4bdc43b8b789d4f3a9c5c14eaba6d22d92753c04d061a2b4c12c83c316c22de4602c5f718093a862fc94ba809b0c640268b2b0a631f5c598404d86323a8459a83190c622c8c0268b330d862c845988555165214c45968a61164914c618c804d166649d419e879314ae17442ef84f90a622c9a750c3190f9a2cc2026c319009938b6106848d1c592b6e18b8ea115b6107420a8b1e95b70c5c7508adb07fa515a56dc419082a2b6a750c3fd062e0c64587841f08462424a2b8b349d37163ca0f983a9d17235c9319453248938963bf8e249d0319d4abe4e7d93fe4aca73dc17101ea1a5273ac2630ce61c5c37d4e738c025e5496989829c5b02ec39993232df221b436e984a9467010c5194e2b8de21bac2a74d79810e02341734d5181ce58242a5970c8fff12a422e85292c3a124445187fe9a1b55ac5724cd782e617a264ac4032eea4cb20ecc6730d32526401081d929dd27864f08ac89927407c899819f21bd31a62aa927c988f5a1c9298e2c985f161c3c59494960b1dec3bf8b048feb424489c81831f851a7e34f87f4981f00746074c2da286067c8164c2b9b9231945f98cb5272e36fa614d1711843193c8a04c1989ba1cdc2a74c0f80360ca254cc73515313016be683a4848f011c1238074837306e4b4c975911c12ffea309828866f0c442c495c5066d2fde189852e97db545c3dc4bdb8e4e1c943908c689793163c2c48bfe97531dec3bf8cd6932f0f244cb4b078aba154c5a84aeb97062cfc2aa8b4e95a31dec3434281850219fc53f442188421d343a49174884345443a391548397330c60481cb1aad106e37486e12511104e20d8d771a3a104c643441b883631542108ce48837106c20b8c46959f581c1104ab58b1e14ba556c70b25912a6635e97a4932f0c44bfe957b0d6221ec43c879711de21841c28996952f008c012832880e701cc03785e8951332841878ce2937b) (q (ReplayFast.packedGroup 6 0x436616a9320a1af5c9c3a69046a1ab3edc8a150d38fa64f1a865c0ef00713de6a8a908094773de43a48a3a9f8b26948034d0d9f8a471a4edcd0d0e92276a545c7d32e1128f651e90cb15161e8c860816f0f460afcc3f8347049e0e644bf83f4a19705bc3298669212750d42f44a8b947a1e8c5458659212643063da86e3057d424e3d19092a17f0a4c9f25093a17a0afc6dc98811e8f3d1c3a48f8c951728f40b787a3212618c432d90bf258a1b8c5458f86a17f058c3d1816f026a04bc96290af00366204063909aa12728f43d19092a15f0d1c3c850a98e9a27ca849c07321660afa841cdb91fa33f448414fc58e9a4642740cf470e9a3e1a51eca3d0c62196c32c86530bca179c7408d210f6a1d6437086e30e361f0c7d5909306060b548549069185a3ccc7d88ef7215e3f127d8cfb1227542be2d484eb167142a607795a90071424e690875920e94206649909b210142167ba918d0f1a424a83ad05720ea454484095152151420678f9080a0eb0ca484d95150e9a27cc8458b390b52453a823d047227d3a0651e85e70bca194c32d90850f464f2483c8c2d2c2251c4087810d12fe298c1fa8aa71d023a92069c0d30c7e3f4c83a91c3237a46dc27684a4a0f3010c83c5091853e5cb2842ca3d0ca619649e49057a2a641063a69172947b01cc93397f9147a56ec18593df06120a84a6c9471284618846dc8c2c947b188c51e45478e761e8c2a3808b29b23dea7e8c74d210928f69729267217a18d4bfc873b00e642443da8d21215e1c6c3ac80b1147a3f4482390570a96108461882df208203141f8801d12fe088282bd0bd22a20bd482b4a3d8f6a1c6c05890bd065228f483b5091a5ca499c85e8db920ee424285ec4cb0b0542ee185830921731cf4a674a2d8ee628b43c850b38cea19ccc3d89a6a15f58440b48fab2c5a133c4d35047a08e45ca854c4591fa3471c8548fd11dee46e284dc74d1925424e22a9198a123471c22c9204a10b1d1c9045083a40a1d2491c50818e9a44fa83ec0e727bd41e60748038a0ef1d348a9506b9222269a51ec74d0c8a28f2834cc2d1e6606440c38fb8a0830fac2339040a0af2b2c5668ac30bf230b2826c30326060fda13bc3fb07ee60d49a283190cea09da803d0072285411e0c3909496eb1dccb1a837514521e4402e9560947b27cc59f49d796ea30b2194c74d2e4d09de4d38a770d8d005e03a962d0d8e005c1948a6284df09dc1378a3d23ed269e4eb89a70e923d0a822c44508ae479a7bad1c91ee940560d081a3202938ae4d28fa71c564062821c187031a423a1a1c34327c938ae7d389a5034238aa80cd103034a40f2172c3031fbe06fcbe1419585ca06540c69018832b3f2c0ca919085cb47cc8c3818b1fb1023621782e5011a1bcc15b5041885e4e4418b9806a0735b4c81744e18a4a007c27094309fff13840484fb79f6e3ffc8b04feb832a3ee207cc24705be03e27dbc18d1f6d2f861ef83db17c13e8e7f590390316061c7d1503f82f61c3281dc1831f893fce7f9900aa0733f940c190bea05f1b8c378851aa04f1b8c3788522a04b194456a83d5161540660c48fe4a02f0eb41fb4b75a6ca2dd45b94a3d8582475a4d2c9a52cfa28f2809c7a32e2511ee15b847a93f71dbc3b689faa01f017c02d85e89da300f4768500d808200f487e4c2d985a43ba804c44124193dfe15093ae8d7f1afc7bf5007924a42627d5c1691f551c3638693c12f7e421a802cfbf030642327ffc18b1f813fee3e98b849f6f06247e44e2b9f6e060c842427784ee09ba224c5d31c55111e22484469fd746447f5909c9ff30294053967a856b1b8c37982b49fef0a4415186fa9f571e8cb1f4fa5acf602aa7d0cfa11f4a06140c690da9f4b48740c390ca9f4346a4857819323993a5e373947c960f1b84bf94aeb9d2e2bac5838fa1032a42b274bce97031206140c68faa9d2f5cf40c3818b1f492c1e0c997391fa52bae7e697392141128e5758b070ab22cda153c4c109450a4e14982a68fff001c6f48e971e163c243ff8e789feb1c742904ff38306061c7ce4ff181f258aa7f5c1911f953f9e39e82e49fc710a4a324fd585ea0bcc5cd42a9855259ba5f8c7010e0a2fc27cdc041007e00ec822436bab2254947cd40e386d61dcc3798fd481c303840714fe18342067c8314ed180823b427efd14d0342437a677ccef20ed3f7601f803d21e5038606f80e081c7038407180db1fa13d261d887729e2b001c1568e7f1e723d241408f149faf40fc88281a523693f5617392fc9f87170c3574fa9a0f6428c0d2900286bf0d6c1af91da86670ccc7d449fb822a27ea7dac67727413ec6813819f21cd1126224920b089a47a2223d18d2332111c8d14fada032211c88f4fa9a27240740d290dc9f3719e43b944498892114c8f84f89807a3e227ccc047048601d27cad0570342404a7c5c58f2b7106068a681a521bd0236217808d03013e2601d900e88730b5c3e084389f0b43b40d091669f0312c423c4f7f8a8a5ed2199c333034606848064f7d8f8618da7bdd2af2d5610ba7bccfe70e8e3f82070cf7901b203847f04f799f9603748c640d381a63dec7bc4f779eee40ea7bdc0dd01ae3e4a7bccfd101a240ea069c0d901c2034c7cd4f77908e46ba072c04301ca01d27bad18d0e8e464a686d0c10e8e42ea5f2cd0d17ca3ffa7b8c249049e) (ReplayFast.packedGroup 6 0x52a2250c6991d4903360e38fc51ff5023e0479631019911ee981830285ab067c88c428d86360d4a112c22529b2088a069c4a3244a211c839408f819a05ec066808f01020b5432986590f46034c81c971281a7034c3c6828c81a7033416a86590ca6023c06980812072404a069c08f019a034c3d1944f01025bfc0bc8f4d056d0a3606682d50cb2194c04780d30f7254a49e480ef1fa1034e04087a3075a54dc0bc87c302261bac3b9408f819a05ec16a85e50ca6196406687a32dba4bc49e5808f0a4a40e4270847b2e51023e250878d26060b54066865b0ca6165cb6e96e905d618c4978963b0f7250dc2f386592c421e8c2e8808f27925b247e89723049e034c3e083b106064a5c13a828d08a21ffa069d72315d611440694597819a1e8c1d683af0f861baca7e44a1819a12840bd40d381a63dda250c0cd2c423f8c16a865b0cb218c42cb873d286e1cd415386530dc21ed4a9e87c127921afc484840d0fa612845a946bf95163e9a2cbc2d50f86196c06687a302f6165cc3f95ac8b2f0adc35f4447a15242144f942d5888e132c2d880cd05aa111c26595470e761f0c5b58513279e1e8c2cb87910d32229c33a80730d8d165e26595470e761f0c07896c30f2209342cb48a796d6144caa283b32e8d165ea268081251a4f2caf5901285ab111c93398750e7642f42658cd7019a05ec3e183ad282e189416a401793d2005a2bbc5770b2d111ebfc8447019a1e8c26785e92b460adc0bd86bf876252ac3b94621864a009a290c41f1c59111e93380730a42517c31080cd0c6a5fe439d87a30f22111c0ba9303145e57c42a74621838e033429097f9289a505c31094170c491886933807328be3fd418590d31ee91486290926700e65fe43e080cd0f4618d435f86210f6e1e4422386e702ea4c0c51794430a9d1afe841817b26060c2234bcf4f1ff51a3e52087908a435fe4a2680cc888f1e444c08175145e153c75d984f134e0ada16acaeb1ff5033622382d50cb2194c06687a320720afa194c193208644da066c2d50bce179422386310ca619643d180cd2c2251c4087802300360434b1d8a6309025cac8178b750f85033622382d50cb6196432980cd0652179c2f286c30c62545484087d31312432a194c5e70bca1b0c3d1904721ae1d1c07796c31f321a5c39e87c3059a0ca41aa8fa104a227e44538c3086ab0a7c8264329ada614120fcc5250e32348429084df0901033622382d50cb2194c292846d000e3eac16a84470cb2194ca9e87c30d86149426386310cb613844ef9551065207e435f90d9019a031c210930305be01ac3c68c310e2a1a3c8ca82b306aa0ed235fc44705aa18c432d86590ca61b0ca9e87c303f2149426384e10652277c78f8c2d21361afc18182d10d5e25024fdd74d15820f7459946bf85aa196c3298c2d0cb23c7c22386c30c621494aa88ff528ce137c24c86bf12832ddc3e98747128107e629284c709c2277ca9e87a313f6436406680c708424c0c16f806b07ee0fd40fc8c3093f7149426384e106523c7c616909b209a0a647fa84df0902280c3498b770d621f4c4a0cb7b16a623645b74329a08e0ca4992906885ab111c93382d509965864c3a8cd70a82250428885130f6a1444859494185aa132c2f4817524ce01cc2238941223e06ea4a0c7a3201e0b5426585e902de499cc3a85412c323e7cbfc8175088e137439d8cd7254e01cc894879115d24c0ca6c956707ee0fc438c87b50df617d4284825505b630c434c97e70b0a324c4fd82f515962b044a08abea253505c31290b295d3132c2f4817519ae2ba2859c0c118592ba664989fb0fae2ba24fdc39f1925151e38e82970df50b564fd873d0f86499c03984470a8e05d451790b305aa18d4892c4dd2d6942ce2a381750bd2131c22385250c4a1c64be386348a8f27ec39e87c329b251c493393df00e6111c88f854705aa42022a3c073088e499c4fd911f21661cf43e19303224a1c643c886350a8e1374b5a952f0a3d447e3d1987f0616559c31a49fba4ce01cc18489fb0f1a10824fdc07324ce0c2485984470f46447c89494170e321ed431a85070e76020c4fd86faa253499c0398309224b18940609056a23f01cc93383092166111c3d1911f0e321e4431a873b09ba022c28f952f0a9d447e03992670612111c933863521fa189439d84dd099e147427097caa1fb189487e46cb8eee1b2a882c5252aa21c747fa82b10f6a137c24c90fd81823f427cfc76f0eda285216ac7a32ad257c416a90b293f70a5c9464925924a401c0c58f9e80ff010cab4807f13f543ceaf884489f8306440c98fc0a1e31c7415950ed8dc2606a873c3b50d4e2ec6a5183db17613fee3eb8ffa9e3f3c7c89f50e584624782815d0eb205606948b250838f72420a842c459210941de3c8963527b128f600b93d893af114422591848d2f03bc96f803980ba00e2223ca3d13ae194c3dc90e513ae18c432c86532792111c2f387a320ae43646169611021e52e4086987f0ee5111e4eb86530cb2439451e87c30dc21bac39e86971fa241dc22346978f461a5c7d58c2c93af188c4eb44478f1a111a4ebca3d0f72499c85e807321ca5fe49e490e720ae0c24add94d928e2275a873c6350e7628f43dc93c924ce42f487287a321aa58e405580b108920afc0419047054641da872c65b25c9436e5a2855516a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x587c1848059066610863e0842f1efe137c51443438f661e84181834326061cf41f887c3067a0b3418e87910a0612821a1c24906850dd6a1680d2859f4fd4167436d981e139a069d04301a50d5639e836c81a7189404491d3022a171431c835506ea1f0c39e953d2642034a1bac0c10c4a4364a268c2c86db4e7ca9e431d85ae0b4435740d38c561e8c15f8db91c56034a08ac0890996565caa584dd022a1e8429f8f7f2d4e017418e42cd859a0b5c37d431d8bc600da08ac0890996410cacb408981120c744d387eb2ae6171408a86eb06da51343e141158eda1dbc08a93b906ea18cc048437589961bcc2c0868f2f510db63e681e4863b0224ad184cf3102621a044c1c7011106060c0901e85d71b9437a851e84d7116482241db88ba12a424940e58e9a165a048c7d70f9a2e1a044c0890c460242044c421099e178c18e80e501121b1c135809109fe143c26786c70c4a1e840ed426ba60e15c412340898f0a024418e8509256a0db4210863300d6017417584cf1d0e18943d085c501120ccc2df826a83b7170c95f8639266e1cd461886fb03b60dd416d96d688c744f4814819f21d10c762e28785012217d431287a109390bae809862481cb17143c287150842024407285090d321b142f18a3309fe120c3d083330b7e4afc17597e70a7e42fa072c4210d8a178c26784830f420394840831d0102118a072c4210bc6133c04885f501ca118c24ed2bf093a229c899449d861a0efc22c8fdf22a24ec41fe83a90c9e2d6c595894116e5120e312809085d716fc31c87c10f460bac94d4463863a021c7f8431d82fa5c4a175d7e7217d09ae23182ea8113150c284836d0a1e137431287a10a72022c0449567135209ac50d802707e20c7408a4421838e17143c284211eea45143a487fc884310843fe849d033e1dd424147fd8eea324a3f5d0af26f11e162df80be8eeb15047e246e78216098234bc9db0a491a3e7e295471ffe15e2172c4ab05c9162e3ce88c8882f105c3c245838f3a5e9a032c37100c9138e11687fc89730f5ca4d4129829e04a2252c0ed13f1126e0a78eb8892f055c6be4447898a29d20f6c22d03d907de36281f686db138c24b43258eea162a01bc4cb006d0c6e399899a85cb037425242c9878212e213bc407127d030e88588b52022068481840bf9f5605ea048c0910f1a030c05f90fc818702fc2f0849b017e030c80390468187178cab882770c663f1495a80910f46030c3c682c905ca16fc34742e59dc60b943a488b520a90b966778fd6859302fc0604277817e3cfa061c5e330860db4c2240bf812250b449687a10592030c75b9639017e13f484040c381221e3416482771476211c16480910f6a24b43d0878d0b7e170c43180c308410b26048942d125a1e843c685e10b0601ac2df8773145a0cf4a0081448123071cad6809105921e8c15f42c981223cfc13bc7a1218102fead4817d010254dcb6e8a1b0ee502462df80bf1d6e024413b80812a6e5b740be8fe314c607f406083511a1a1dcc66c82c884ef024405f85c30b8a3adc13b86331ef109de79f8eb7285a1ed469096390eb2218c83a40cd80025bfa05fc277012202fc6dc85bf019a071c0bd8d0d0d2e3eaa05fc9810f6a24b43d080910b7e170c43180bf01870adc7d5984e817f1ed44c080910b86218c83e87a1125a4afc2e285bf0c661fac4ed86e7092e1c6c86b831b07520c9c1928027017e030c22382e51a190c6e83e86330fd60bac0a2831b15b602fc223843b241926063da86e10122276c49687a104ee171431c92bf01521f0c1d4817b20e9118e50a83a906650bae21a843300c627b213bd42d012214947ad90390bc2441413b83fb0ee2118c1a8409181221784175849ba086551a175c091208615e42f195710122401c17589810b7e3eaa175c17b130102462f087a11a4224b4a1687b50f225ecc5b585830af21b8437386e930f2125c02c80eb09361abc95f809103b60ea418f82e705d502460a2817b01220c6a092c40d02493f46a1685ff167d211e3c68fd121fa276ca168846a08f15e4821c6331e7d40ee020803b20e1404e3d082bea00f5b4c81349818d263fea423c9810946211a3e5cbaf0f965f0a7f1c7a10f6a1b8c3b94fc581d661d27d7c5fd0c26183c6cb4fab8f4a521a7c9cfaf032241ea7a8cf930322400a7a6cfcf00064a8277bcfcf04fe45fa1acc35b06b24422223c0c11a421ed438c871b2f6602c42238b39167e17dc59e4ee3a4521d248fb4a3b9dc63f424edcd21098e07e4bd9498193b63bdc51d47ff8ffe260430d86091b9d3b8e4ed8191147538b63e68b469833103c2028c4c83fb0a9494c806b03f92e8ea8a95f12c7255e426e980c96ef055c0934b758c2a17f46404ae9adbe10da523c2f305ea2e8a520c2ff05fa01d2194c3292132410c843432994820ca40c2914294832904850904321912906194916094073b8c0c68ef2924b30645014693a00e24947dc8191210d07de0fb869294071374a9e8a470a4927e6ae5955c93af041413041f183e21a624c0c7ff1baa180c6f047ff96922d4c3008b4c8d173d443ff46618cc21a2a24ec49d21bd211e423874923f5211e900874d245d05160a283f488c75f9c23188469283162429748a78e9a4212008c1830021211e24c87908fff275c8ca46bf8b2e1d349d84597a12a40ec89f44e1a72a) (ReplayFast.packedGroup 6 0x211e03880690b0120d641a913e807300e470c4375a2d20dd481646a39f0a45020ecc6a303b11936326884681b7036c06a80d11f79036e80f80db1f211d9e3b38792914f068c8a1486393a204fc51c485981ee292a423c649227d20d68b281a121d51fae3f59212822b045454440f981f24064be441f18e2e07c2211d5f91aee108c672451d8a3a24923fec06f2a351fae863859f0b42431228bc517243d1e560aa87948d8b03c436296bc8f2b058487b478582ba054488946c59a2a119227dc5410a8513c627d84f0884b242421287848d771aec3624785883e2c7a3bacb9907ce2b5a0f9c68d03e6600a38ace6119560f4c67046f5a8c62c245ca83cd16611b9607895288d8b522c03e46bb884601f20a9c15322011ab63e68b608d535bac57e46978f9a37e2347c40319d91856a6a84328a87150c8e54611afa22e141eb8cd28bf70f1cbee4483872e120a2f1c9fb2e9a2f822f0c23d0d75009e13280268b3b191c32191b08a8719143238643238914e608298008a3306eca1e43379e7e0cda27dc6430c8e4692278d21b0c9a469a250c4a10c1a18446cd44a19b8e182c70c42eb85d6558cba3449f9fe640f223dc6150bfa391221dcdbb0c0e38f221ccdbb0132309a1aac43b06aa4672210c00709e213ac74643a981d616021bac1a521dd0d5621d900923d50bf68709021033e44d207cc0f90342067c83340f9a246068c80d408d81f2023449685e3011a1b8c37885e12a9203e43118f1d000219cc00b82fd1c962444a5e8f2b10c90bf62f1808d0dc61bc42f0954901f2188c78e8001000e00c433a8677002e06fc3e781e50c66127c2e28f09201a001476184a912221fac7958f111d5a219477a814f04721aea150ce4b08e636da122cf870c9e3c3a07cc08d002e03e41228e5709f63a8a07cc08d002e0efc1228e0b1cae35cc71c80f91d45091604686250182071c0df8f0e811b0914046801705420bf41f583ed1c1638e45c18cd106061d749818e5886874f2c19942fd8542091400b950b09f63962150c5bf048a02342f185e1002e0efc6b98e0b1c720a8472b87a10ee60c342018b830c062502150ca810c0239cc9408c232a0629046414245848a0a841f6808d06064c0c00b87cf06e90a8612287a5011a178c2f08017077e0a8414f82bf037e189406091d306aa0bf434993cb2f1e18cc5209321207a06942e2910285fb1f545ca42a1848a023423d8354848b09142a18017011a17142f185e120f202a43d1817b06860a841f787b50bea188c19983a9085a10e416885bf0b860bfc17e86af14790ea6b0f87a306661f0495f8f7f084213444f289c5192a29c21a1c7a3011a178418183f10e7a1f0c2e192bf05a20cf43c88251186234841a18622848b091400b84a106e9091600b824486ab1f3cc504245a98e1f3c736408d875202341aa8017048a13ee00b8e0b1c72395c30083bf2606320c2068625038e2e0ca5e978f27c10ea60468355002e35cc70586331bc638e41df85892ef6433c64188e129b24ccc16dd76900f903e62c486331bc626c436897c4811b0d5404680f9002e091612287c30dc203fc3da42458f460ea495f40f9802e14e40468355002e1744319962f01f21f546f78cdd15062e5207cc7d51c89023604683550a86005c3198dd31aa602a43d183bf1c02135c0df948d18e6536403e92bf2ed2091443e8cc125ee325475085f5285a366a046c3550a8602a43d182bf0c66178c2f080170ba217142df85c3257e0c34347879f0bf6377c0df869718fe1cf4a6c87c300fa03e4721866d0f120234122c33d009a05ec1cf9132811b01f46ef83bf1996303c7da877f070e0b6c3c893d92c5223d495a8245018e20d442c90a7011a3ec471f91450b3a19fc27d42db99961e3484f812316f103e635486ad0d5e1ac471f82db118236bc38c942d0df6146427f80f88d2f06fc1df948c8bf70efc20185fa8d1f35a46a281bf02f62cc45418ca722660cf41cf4543802e150c29c45fb8bee25022a1c3550faa0efc00b87a31b06391420185f712820c3495f45398faa386228dcef72311143e293863889cf1ddc30084030f291276200982a89070e5403a435589060d5400b84a107d61272250c017077e1f3c5c18d731c1638e4301941c893b54743e78b831c721d74668448386aa005c72c83759c8e386c5cb860f077e06e4b4c94eb11c20facb6393331b0a30d4201942086ab005c19bd4c72a3104561898311192d034e3069756811317dc72240398bf6380200bc0d3002e1b8c04485e10bc60454a11800708da1bc437192f90072496208ac0170ce6022433a85e11d4a474c069800708da568408a90910c5636e47c68f871d223c3cc4184ed1b6a07045a04115800e11b437886e30c4a146a069c0890996565c3198089002e3b3479f80010ece1e4200bc0170c66045404491d301a61e8415f8337212216fc05f869301210cde1ba811581a617d40448017022a0efc2f085e320f2170c311912506060fbc1f680910fae1f3471e8e0f1aee0cdc66a401781120d5484880d323a61e8415f80170b8a16fc08a85e10bc641e405f869309463c7a1aac08901a618e400b87a1022a1c641aa98570d2d005e04480d30c72188c3d092bf0b7e02fc75f85c30b8a17842f1907906860fbc1f680170f22093c83b8332802f41e4128848305fe536400b8a408907)) (q (ReplayFast.packedGroup 6 0x1e3c33a91bf0f25038e1758a8701c6001c23680810de23e94c40878e81c7038c5438005000e3bc48048fd50b3e000475f8eb71dba0bd44fa8c0285d719cc33a82eb200a1e3a1c1c8010002336a175c005000e11b43b686e30f1e4ee431280010f6e3eecc40968283fb001431241cf942e0fea071c8311e1903363b786730cf2616479a4005929e001406686531fe63192066c0e31fe21e4c06680e28203620418440e38f1e00147ff894f0c7e001c236876d0dc6279454393b90caa0bac31480011d961b8c54393b9000e11b44f2876d05d618a4576878f0cf219cc00098590f26094c33a80e12b4646fcad384a70fba073c071986b194a042c2d9817900ee040473c8f0b1df66244276874d2a41040676795f302023abc0c18e7e8203001c0188f130fe25e2c3fd8e8f0a6a3c82071c1cf01c21bac3718a872772001c23689e50eda0bac3148aed075a00c43b78769092e0e0c0718a6b01f604040db8ead1e1a3bd44ac8f068203001c2368ec71e8a3d04c4785d8800b3ffc003846d000a0404329865926f258c4817900c820300147f88793000a03367ff86f30ede19a41dd4005800e11b433986e3000a194c2e985e70bca19643da902f2b5258e4865844927923e1c7c18ea91d0214a40804005929e00143798fff0ede0eec3c988eb1dba116476a4005800a1b0c0664005929e401c3c9878f1ffe18a400281fd1252498412986730cea46fc96f93c5041507f64a79007000e18a400284e90102305c3c7892f3102568cada858d065607f47568f091e1a216c76141fd88b23ce40c28eae800b13a44a790070102578c60b8497000a1e4c3c78fff0c7e001c01886eb0eda19cc33a8679075a61040fe87c3237e129c3ee81cf0b9e18f42938f43036e3c2c8098ef49e8700147638f451e823d0c2db88d0a02708d49e9500dae6a02ba497c6f3310224ba804d5dd1da93c4e11a822f1e25401e33986750f1e199c802d89b0f253ffe4a7959c9ff357fc76a4c6598ca3b527f9ca871fe358c47c9d7370f25253e32d878f2c9e1e4a1e7c3cf129d3b5e00a805b025d280e5018ed69ea305ec40592c29cef147c3154c659de2062c73b4c19983231942008d3890b75594a9a885a9e9f172c9a24e9ba8de01f237bc4b71d3514e637786f70dd214e2672cce522953bbea2f862293cb3bbc73c8f01031e3ab21bec9e506f92a1e7a78a869853517c2a74a73893e3e9c0d181a51f2603e224fc49f14e63d42326c64d18513fae00d81329fc7438c0cf90229f8314442bc47959f82423a3c2d14b2266061484541538f2a1e140a9919a9fbf08ec11a91d09faf0414bae4017802e023a0c0c1810e9a40aa7eac0c11de10b7616e854c9f8f18248b04a1994320ef27e2c4b7268e38fa7dfd18f231a40c48c5852911a13ef68c7864923193eee3d982eb0c453ede1f8870c9f231edc04687929f1f45648ab8193211934561338d1488f711ec72b86091c713a8e75191409f0b1dac3b6931c9843165c3248c209ef308fc8724613a636483a21dc61308750d7e09a813300d259421acc35f06b24452539c18b030e3e3a306c0f114e50bae0448fab05d5125e24b860c9eeb45ec8c0822d22f924b61eb892c9d433a848984f2d852e0aac37d4f2b8a4a27fc7fc4f1da2b23efc0c8908c9def082c53d857c9dc7312c3048c449d7f0a7c475954130793ae686a8fb71fd644da75bceb70c1e17f47004eb79c16180c71c4ea58e361c64b7f4dbd9eb64f22306cdbd0c1a055483d4ea3a12e060c7e34ea1a112060c7dd479582be1e5274dc4ad096648aa468c4b70ac6234471f4e9785de306a5dec6bd24bd19463288bbc9d1b567c09a93791e5a4c726ddc0011b75102e202840a84cb099450d4bff87ae2ffa743c4b72b2939ce0408aea9c7f12dc2ed4e2b9faa5dfa5d8c3c5176136ee133871b160e3a5c37d4a7b80d629ea6dacdb50fe9154e6d785531bbd36d622193b0995311544c04bff878a0f7c65444078f121cb4203484d909a48fa38bc71727dd184e30985fd1b652a265ff8c1e87cf2a241f383e5177d35f63e68da69a1b1f346d74cfd8f9a3802677c58f280d339689981891f7933665328bee99470bbc6084c95974a31fa618c693075a3e9a3a9c7110cda095c3968752981f026426a899897ff02646d94407841a101c18783872df525be3c5896e8d3f123434f4be18f9a371a53ac77f07c229d25b5d79927212b6e3e98e46909f213cc084ad187ae3382544cce107c230da4a7c2592e82211446b9263129d213e427976495071f3470247538ea65d92525c61914965d0253ac66b03d22ffa525d24309ed28f665e96c7180128ee335926494731f3470c4a338376287a360cc910f9a32321ffc7cd1a4900ce1ff80328433086436086aa8907120c3c94367862651d49a683668817103c2054a2d8582530a514ccfd13f2374a50ac99110f527eea6a82bf2a1927e61ff980a84371ce410d86ae93db1f3472246db8db617ca4f2d7210705276e3e68e0a93a30c444dd46db8f3e1b6a1b0c1450f7102861b08455014127160ef8ad0933704dc2de4981a00a44d24a6c1051f4d2506a408964927f035c9e9492dafa6328a492c3d30e0223d63bb87b088ff0fb423f4731881e1cc2464caa70f220e5451648c1891a3a6a306c4971b7a42aa044c00708da253201cc0390c1a022245ac1132e09) (q (ReplayFast.packedGroup 6 0x11c4be869d12f5033603f80cd099607f404684250b621e42066c2450dc61094000800708da40bc0fe87b5134e0332122c42503fa00043a580011f1a001c23686730f2209141b598831c95033625080cd1c151096244807e86a31f245f042a1800e19cc5248a1d08e62a520fec07f0cb207f2107c12b27923d1a0fec00100fe1794002800708da40bc835812b800e19cc071cb61171211cc5a1400180fe0234000816f0cd205b4849408d8bbe0232000c0e3000218ec095400181c600043c840cd800e19cc150400180fe0334000812b02da1092066c6730cea0932000c07f02da0234095825101c61dbc1a880cd0c4a00041f8930324ce0c02066c07f02da023409580e30ede0d44066800107e2000412886f30ede0ef4a5084490c790336003846d0de21b8c066829f1ced04aead680e380fe04ac0fe865f01c507f603f878d06d60014339816d03fa0bac1078b8885d7001c23688652b7e19fcae1412b80fe04ac32f808d099616c20fec00505d504ae0b686750cee01fc04695310f1a0dac00281fd11d604ac17585d90fae2e3a175cb83041f005c04841fd80fe1e34002800708da19cc4d38b83171206fc432416d8ca601fe3c9820f02da203403f4101965a0f1c5c5407f841e01fc9b586830cd23b8437187b7056a1bcc3b7810080ff083cb9b807e839f0ad4003867303f901fe002807f05d6255c0e786f30ede0eec37187b7041e4dac15a800708da1bc4371851f167e52fcc4941cf92ae001c23686f10dc60bac28f820f26d601fc0028673068e2c0c59f8b7f312e07a45668001039d0bae107807f12ae00141758b83000a3fea1b5c00708da1db43b4867304960d141b5420f8b32255c1074425800e11b437886e30c4a188c000808925f25a0a107c6eb00fe200422680050ede25e441880891252083cb58835301f600043088424889b01fc002800708da2d6c4bc88310c9e623c044844d041e03ec21248018dd601fc002800708da2d6c418864f0112610422c988e8dd7255c375807f000a001c23686f10de61dbc33986e30cf220041dd87b71dc25f5c1a994a50a3e20c2400c6eb00fe00144008831800e19ccbf48b5a90033afc04447dd800e11b4371867904965ae2375c95700fe0014003846d16b62e0cc47874d1dd51a0e3c780f102da3b5c34a407f80fe1e4a2e9c97b12da11cc4b1407f80fe1666339867531361e3a03fc07f0f25102e003846d31263d8c7428e9f05ca3d7a03fc07f0ccd04061dd85e280ff1b8c03f87b70202102a218c2b5000e11b437886e30a3e19ccc498f1916822be40f48ac28817001c23686f10dc63c9a080c10102da203408086e300fe1edc00295e90a6a079431895151d29040608086e300fe1edc333800708da1bc479341018f1e01fc31f840b020224a4965820f01f61664212c005000e3d9c9b88eb28203102c03f8081125e00143b783530201102e03f876f0ce619e420594a506a60014080440b8de601fc3b783bb0dd61094afd8e93081618c43e1842f2a2a3f9a212c07f0ede1bacad18253252e10940f2862f0f8610b4af885d2884b1b8c03f87b7000a14d2205c6eb0de64d740f2843108163b92095c769008e04ac6528f9e80ff01fc3c7926f0849193e003846d0d051096371879300fe001c23686670de223ac793410184a6568c7658101287a0004a6c83838a6a0792171ce031baa385446c8dfa80ff00143c986750f1e1b8c03f8347068a5354749800708da620435886670de21bcc327851f056218a41f5817b05c618bc3188ed913c10b8e37586f308660e0c17184248c9f001437598a30a6a079431786310f862b74a8a944d1d2914d63e687c9172901fe03f86668707001c2368eb51ee63cf43a68b6080ff1e3c3c995a32b4e1bac1c1800100fe0fc21c1c6eb07ea01fea8081e500db1f3407f400580da00140e3406d80da1f7429a864f0a6a1f7403f806d000a0e0cb188800900b001c23686730cea3c3c7808de910ca1ebc72f4801900a3b523eec07f0a6a279400290092d5a1b8c3dd80c11ed63c3c0c28ebc8c773b343c84535a77201b400280e3811a1bac29a407f80da0014003846d0dc601fc31d808d2c62038c81787bb0fb9038e03680050c76023403f96311ff2038c3c882eb0c491f766dc8ef08c7701b4071879100fe18ec9bc83470c9f58c47fc463b80fe038c3c8806d02de0014003846d0de20bac0979267003618947d245d99c62193c6f4407f80da0014003846d0de21b8c03f808d13ca40243db80810c4a3e940778599311101fe00286eb00fe279429a93b880ff038c3c8806d000a01fc036800502f618d431b930321e501fe80488eb00fe11242ec407f8dd61bcc3b495f100fe3294a5c82e28bb31bac31d95150f86174ea5c8e9481c7038c036816f099e1e34002876f0ce619d42e985e9011a0d34126c24d30f5174e9bc806c81c701b400286eb01c627949dc808d0a6b51347be40e380da1e3400286e301c63e4429a8625207114d60369639310254a4055801b2c223a52071c06d000a19cc33a807330f501b63c9806d01c507f677a8f011cf20a0478840e38f26038cb9b879301c607f43348ff8839f1e3c12989f1068e073c9a48315020107f6071800505d63f5407181fd05d71b8c000835f068e1eda071c79301c601b6175806d313e1e3a175c0052515038e07193510ce6) (ReplayFast.packedGroup 6 0x10a431794d912fe4cdc49a837d0ffa088a212c5f50c5e1094a6a855f02f6148a2afd4d92a0225fc214831f0e6a5b7449a97210bf9109600086310bb2238441788250c5e1e8c31f859926061cf40bd87c307fa06dc212855f227e45040d581a90a5202cc09b913d13be3ec41c185a52d825de422582fc8b3306dc2af8bdd18f60acc625455f9bb60accb4944259bf60acc6844353a9ca109208fc1390c5217d4244817b0abe05ec317863109d218fc1a9933707fa1664a7188e1104a047ca7188e1105e1f4cbc9807c8b33166467d949d1a790d4e0bd862f09d21844a7188e1104a18bc31f8353023f0f7c0db87d32ef2066489f91411bf2047c06e8fc486a7538c470933311b623142c786150e7a1f0c1fe835300fa04fc3c5891b13d616f21a9d4e311ba135c38083531ae213e230ac36529c6236c46287d318e631246178c8a8c2318c42cc8dd719f637344d68d3c8b331f4c5148d4486a71c0426b879d06a50b6e24697068273166409c82db0c2235ac20283c5036e05ec89b91390c2a0fd216dc59902720b6c31485f50c2216cc274863f0c5a05ec2ec88e1105e10443e681b7035206ac8a0913f02aa035c7e2461180da04e22fed88b0f2d1766a7194b71ba9174ebc397c68b630c6450c45998f9204e220bc3192e0241b209cc001082e2adc55986291c3a392416d85b30c7e17d43168df3036e4fa44708825105e4ccc445986917ba338464894d50f2634a41c2840912ca06ac0d48d87016602dc09c87a506324d149558595257a4f442d8859901fd16c600081b709d23efc22d82d7077e0f6caaf8e7d186d16663a682f72622471228fc45d092513f60308d56882f2b6c2fa85b5296e2384412841707be1f4ca759778882f17d42da94b711c24ccca6a87d301fe01f44b28d8485b717d428f817b05b613f44f684170abf5354291cbff0abd13f6724852329aa13f216dc5f50f922b6cb7a817b05b653542afc3f52f810b6e94084a125ee24ec2af870105b636122afc8f50b69147e2fa851f091203fc3e685228a6b00043d297f08a47392471b8ce12f3a532c1eb89fd2ef1147e2fa94d5091203fc28f87cd1c91147e3e684fd9c6e34a40db87e528d20aca250d7950fca37f220bc4a10e4638cc6c1841700f9133e39187291ccd12869ad857f1bf6357c687858911bd06e649d81b889131f4c07f44498eca0222218c1a32221109600087a31e911086386963920450c1e4c183072a25102e18b837e876b06dcc294395836e44e21c1cf330b4a3ec21b5d13b227e13b47dc43538f0e1a7a1a8cc97041a33221a6c2df06fd0c963e990da85d74c0c48442cfa642000407482ce856b0c0cb9a85188567102492b42a19e3e436441a428180025b02126c53530ee2e62122d8211649086684080fe841f1f2451c41fd800213f20f2c3510abd073e99f8f908373186c492416d97620ed2095c7390431033630e832481131e1c47d407f8c022a4a01bc41d188d001e2fe81b8800b2b341e18b2a8003001400081c70cb60002002c78f0f26593c000c08930fe0224000807f000a1b8c0ba87b7000e00dc0b6807f0cb2001e003807f0f1a1b8c095936b00021edc0028ffb05d5002e55587d51501001e03f878d0dc60334003846d205e04ac9b580010f6e05d404480050cea19e433b863f0bbe1794a98907900160e3cac58805039e112486541cf88a2102a066c12b00fe022412780cd01ee5992066c00100fe04ac9b586e30f6e0224127878d000a001c23686f1019a4be476b8383141a3fea095c0010dc61edc0448005000e11b4378876f0ce619e40058353294a073c291812b1ff6000437187b700fe00142ef8244839f0224339867900021dbc0058353294a1b8c03f8175000a001c23686f1019a147c01b800708da1bc4371851f0cbe1b8c3db816d92f21f544c4400b80021b8c03f87b70112093c3c68175000a001c23686f12a0a05b40e792f9205e28bc265800b006e201432c897903fa191c7c641cf82da0224a8280010dc601fc3db878d02ea00140e7972d06d600dc218820f0f5e10845a241cf811201fc0e784cb0cb2552a0e7c0890002541415a807f0dc6022407780010f6e093c0ba943d25be536419b86e30112093c0b680010f6e284c55c82a082db0334044807f02ea50f400086e30f6e093c003846d0de24be40b6851f2bee197c01b830129b207949b7935282db0224371807f02ea50f400087b7049e4b7ca6c816d066d033600086e300fe1edc329862a811301fc37180cd000e11b4044902f0996409c00087bb000a073caa383370c66023c14041cf80fe0334003846d01121964817408980023bf400086f30dc603340448511056601fc339878d0fba073c22c8f148113000403f876f084a02241a686730cea09343c84089884a0334044807f000a19d433c81750f1a0e3c1ca89a72b160e0c3ee80a7171e28bc32985d9170510960008efd2b6601fc3c689a7070700140b682eb8ce62e241758b82850352145ca420f800e19cc7c68f2305023a42066c0010dc61edc0028425041e01fc06686e300021edc32f862a819b03344d380050255033603f84cf12210006066800100fe001c23683832072409c76688eb0f211136039830a870700041c1807e88930a840478ab887071b8c3da808d000a09121b5c0070ce6174a122c12b011e0e0a0fec6730cea)))) (q (q (ReplayFast.packedGroup 6 0x12e4537947e84332ce457e8b1516ae163ca3f886f2821032e9819473050e08645bc8ba50195086630f8223050e09dc98182f104f20bbc065c61f28e60c0c11181df0c621e4c3c78a7b0416569c065857d02ce18bc10c835301850bc6a398ad315860bc4981827885e318c448c8ac484ef51cc0ef8b6116722d6438184d50f3a4c0c3548ac705ea2c5457e82790e4e095c13b88f316be09045ae42878c3e51cc0ef885b09ee088c2fa8865036e0a1c17883511b5e33cc17a840909720e1c430888708b50d46091947303be0a1c93c8821103e212c430976509724c0c62242f1850e06dc3d08ccb1962325c17a8099081220143d99303060630f47e582f10dd61cd41a8486598362edc5e281b7050e102425c838710c2221c22d9303174913de2fa8e011802365c0db82870132066441088a909ee18c46e7485b8c3e51cc0ef85f510b606dc464985310ca237eb52986890cb32cc38282f50c624c0c656830310ca30ea464d47303be23245d998691036235c3f2862f17cd2326a3981df10ee23844129869177618c49818bb512322e6a42dc61f28e617d40db885b30a6366c38282f50c624c0c6c4830318be219677c899490b718c49818bf506ca2e823fec3bf0f6d07ee59c8ac709aa5204a1340af836e02ba0ced2f12dba07ea036c2dd00da06743fe82dd0c3e08043e68b6116862cc4bbb97af16125b1c5694831836e0f1489b47fd833a187c2fa817b08221ff467e87cd100306dc6d78d69078a0a7435698228ffb06dc20887a1228244e43e6843329aa3a343c9878f2e6618ec2c297490bda44ec47085a52666354cc2d8cc0833b187c0ce8b35168e2df45b297772f5e609a0cec61f02f617d40ce8d391b66367c1e2840300c206dc89c881b086661a4a6a8cb4833b17d40db819d1c0a35b41e28403053a6094356c311024657620cec1b702f61e842fa9141033a5b1ca7d83bf0d5a21dc4708825266661a4bbc8cab0b4a100c89d83a1061a1a7c3c746ad836e355c661840330b644e443e843325ee60443c985850c7506760db819d0b1221dc4708825247e20045f194d500662f3a0cec1b71aae3024057c403053901b603682dd0c3e02bc0ce87cd168506760ce82018f9a2de20cec411033a4bdc4a4939b0f9a2d845c78a6126ea1e3a0cec8770d5902be16e806d0c3e51cc0ef8b4716ca02bc3d98b9715ae0bd45b28b7d0c3e2d1c3d0887711ba236c476886b04022dc40ce898b17190806381862d270a2d5435881d98aaa1c943a7419d961a16cca3f8b1f063e1e3c34f81d8815f2c3456b8b7d24ea27dc5c6406d85ba067430f806d015e36ca0efc3eb2abe077a057c5f51b3e37242c481b7015e1ecc1f583ed196a2fcc091986905ea207c40d886111ae12e49f485f119f2364c26885fd0d063e14181909c815f37246cf955f24ea51cc6df8bf303be0bd465a8201015e496a3ddc123283102beaea924f015e04d4b118ce4850f0f5c1ed8bb6833b01b40ce41dfa4ea1ff20cec2dd0c3e17d43dd8e051c8e06dca3987031512307c1ed82f5100a0fac667812324ee067472088211152212c143828303be09ec23697b0900b3f34b969186900361a45df47fdadfa4dfa3ddd4730f761ff41f587dc8ffb51cc3dd92750ffa1f7643b88e1104a61a43ee47fda9aa105a3eec3b5177d1eee1da8c0885bb1954080400180020b723bdc0011e9d1836000860c8a73000429c477380023cb23b7c00111911db600089fa8ed300047fb46c580021b123a5c0012af90b3600082cc817f000405f472380023eaa37dc0012c7d1bce000972e8a8f00042a346f180023dfa375c0012f450aa600082a88527000414946e3800239f234fc0011d4d1a760008f7a80cb00040324273800209ca033c00100cd1416000850489e70004279454d80021532341c001135119e600089aa857f000415f467780024c1233ac0012d4519ce000930c8c9f0004ab3464780024d12041c001010504c60008130856f000415b463b800258d21a0c001068118ae00092c48c530004ab5461d800255a230ac0012add1846000957e86ef00041bb45fd80025002232c00108c9022e000808a8bb30004959459980024aaa244c001257d109600086fa823f00043b94101823e04045bd87d316f10406000811f0c5217d421287a309122d8c2c486310c5e2d4c5b793e911b6238443588c52666166459984032ef606b4a138af116162b54a6c873d2a762c742818d672ed251243bd81008b3300043178b6f0c622d4c5b1858904462c74617813f0f1651fc5ca8b910b7a2c2c39a93372606121c9a282eb0d5e1e4c1a9890b05e62a8415a8c928913109408f85f50c6218bc24485d90b3216242fe94d90fa62cc4bbd8aee8bfb1ddc3e98b6d1662359c58d45998eee2c8c2cc83c729b24a04bb68ae08bb32d245ab8b250806135c2c783c72f8a1b44941459996462d2c6b38b12884b047c126413995ae523c586411f884a047c09c86310c5e05ec2cc8d6b1bc206dc1e2948d1902536468b8793302e2b7486e4599884a05ec2cc94d507ea0f7cbe045998b321f4c03e45998272047c212862f0a4616643e98e208b3327e43e98d688a471f4c7004425823e04e424486310c5e37840008e231c06157c9818d17190224cc415882910ae2184a8984b9183a3334b9a94e52689047e09c811f0849088e2148271063e) (ReplayFast.packedGroup 6 0xe1c203885b1c122a6470348658606461a42dc3d52dde4efc4f748058742353ca3986eb8dd638323f9cb5b0fd231c40e3840d222d1fa670596cd07424c0c6a743a190b6201468284150626382c3f48cbf074237dc047878b027e1e4c1c2836310d249449ce88648743201468284150626221c1d0887d25ee21bc3d187e9197e18cc3f987931ba20cf46ff88b9823e135cc2648878fd232fc1e383c31c1a5b1c601486f9c16005c3f9c8051a0a10541898e0b0c6637446ff83a110fa4bdca7185f50f721fca432cc032d8e1fca402c80510b7276c70748059c161fa465f861129aa16fe2df808e90031b840e7455d8f0e15723f4ce0b13b6383c3f487f38fa638323f4c40307820c443f4887d25ee1fcc6e886331bee37fc2c785f30a5e13542fa942d1b311fce3f4887d25ee0cac1cd8dff29c617d41b047e9b0b62d6a3a0d2630806293c74546eb8fa6382a36fc585023d1b363e68e3888a70bd422987cd17e618bc36f445385ea1b345e082f3173e1f345f9873d05962fa42298bd108561f0a229c58f0f1604fc204831329ce209c43482b308a60d8a36fc7d717d51b3617a82f3173e1f34a6c8bf287732ba41dc4417a8e622e457683eb0e26105a165c2cb1afa36aa165c2cb0d9a1d02165c6eb1b520b2c3668d2d0b221bac6d48da10f3a5014214950129b218c45f38da7266e1c7c6308d8b2a261c146d2825709ae1fa433686de8d9b16446d08a0b0fe60d5ca6c863118c2362c36681ae8fe716446d08cf11676259443e92f70c62362c8678d948b37052c086859a8e834c0c69642cb9b4e023c50780a90e8201b416547419b4e023c3c7879304a602a463082f30f6a1ee4370871b13e21f0c181842f075a5c9c59d46eb8fa6369a366c3c1195e0f0c1e38be72d8e36a22c8cda705971f5c6d141af89ae1ccc05d950304b610644dc89b710f621f494a80df10ae22c4416859105965c1ca3b81af045e12ac0a889d28d83096418883c918091576246866d0f3e163c26b891f2c4a1d044568a2d0d99018632b80608ab3100c0df89068aa7154c2ae85591b1909ae13586c1087e110c8c246c184d6547a1e9c6c10f921f4c64742bb87a63f1a013c269004d07ce3d2838f063e2a9c15d93910df6295c0f946cb8f4e0932354c65300d90aee18f838f05761bec1bf45a7a9ca02fa2cdd49315ba0d3a27bc30f07b21b2a25cd4b328fd0da61ee89b086a302ec42b88b128ee1d3416342f18eee0c441e687b1001a24c436e97ec854307f43c942879436191a100c20116f909e65d28e97192907ee93a83452f6107663e68b88822b29947a98cd881970c44aec406d85ba01b40658060812f50ec0d4406180c2025c5948b790806045431894d9169a09e412d82f32906214c9288a8f29aa2c0208ac061012e2de430f8b3d02f61e843178b1716ce04fc3188793169a07f432a8555054243fc22c9150812f01840bd861f0f42025c6978d97036e20c43c982811522421c89d812306a232c204bc06102f6187c3d085f5036e07643cf83c508063b4c14e80970c62536408a88010e06535474690871522048c61e8cb704b61c9c9ac41159c0231bc51e8dcf0e06096c393831112d5025e0bd81b722823b4c20183c50f3e01843d085f50c5e07ec04b96c7022a0e84aec88790246169c2cd8c972ee2331204bc62f02f62f1404b8c0a83f718bc0db817b1a06025c6fa41d9836e01843d08d691a9a076431894d91a7e314c17980bb03f62f5cb638ca102461e4c1408391213a611c80141fb85e60f6c12b8a4a83b301840db817b0f42338c3178d59012f04fc3c981fd21b9018630f85f500c2025c5908b390b12076431894d9166e5dec13c41d99642100c3178b11167604fc6b386ed0fc9025e030861f0bea07ec2c480972eee21dcbd788db11c221ac417933303b218c4a6c82792ef62b14b638afa83b3100c31782872d8e2bd40ec8afe850f100c55f8ac903b30c4cbb4813f0f164ddc159409796621c0c04b8b0f0c5e2c9c43b88dd11b623b4435947f15ee5b1c318878f15822c8c35882f503b107ee5b08b250e0607ec31894d9169209e410cd77b0ec235fa0fdcb25080618bc10c96c703f5025e31894d91646246413c406182f6025c30f87a10bea06dc8a0828705e220c41e2840300c244e440d97790b4a44ec25c878f0f261a7c2648369152e11f225cc61f0f420d463c78793067a1a7a178c1b70f421e3c3c982812e662a44091913b193a1a7c3ac833d24e90a1e0db861f0bea34ac6cd83c5080601844418793070a116c3a68655227d025e0bd861f0f4217d40db809710ee237447088a9104a4cccc3482f106a21e8465386311d1a0a1c64f42f190ee238499988dd115206dc2fa98530c3e1e84b6382f106a320c41e284030f665f3c89c83a104aa0c34318862f0f82047c234842485e32f7c318879317a60a04143ca9112bd025e0bd81b7228217d4c29861f0f4218fc178828710620f1420183f100c244e440d888310ba5de40158093012e056c1a88353a27245043c78793070a0dc41b4836f08b61a7c8988fdd227608bc3f94351885e4abca67861f0f26082c32a971506d50a1e3d085f517aa354c3188793050e34eca6c873d299e15540338a7b2c1a195478f42f1ad8e2f54a6a862f17862f24019428789aa354c6288d3b0e4e02ec9f594e281970b74065806c84ef)) (q (ReplayFast.packedGroup 6 0x164021804500ba242418082ef192515b61a185331312011c02283eb0ada10cc205c38f081515b6299898907d625841f7895104b20efc2b4c56912f21f5c4c2456986860ff429989890d8618bc4b189751e0625c22aec7cd13090d0e021804510d20d0a2a7c38f06fd14ce299885a88c70124021804508c514ce02d8059009200540098043008a27a44be85330c5e25c40e1863112ce05e424684628a671f544bc450f81521e4c3e187e9011e005c314868a822304443108176898300cc93e8b9c89170bbc5694467994631e2134c2f31211099638e842504d20992228c6a708a22ffc5994451878e0f645ff8af6843b1c9426985550a65086e10d821d085d0a9e153953f0f1d108612d855c880f1f5c66543a38b1e0c4c20a88050f5614ba1b1c6570d510d4e20884031a7109067bb8fe11f5908968918fb3032241fa0d6c6c30e262ef424586bd0d925f7c9f7417584b2135420183c30ad21d8453340bd8df210ba031c08300c5025ea2c87b480030e6c0bd8097038e00143d081b7106244e4000808d0f264504a6a833d068e119c033811f210e43741d085c90b422a4489e9143227612b453687b30c46140c28488d309d21a741668f1f113e15ac9d84001800a025cb638001181a387ca10887d25ee02f4a168929074102f670f98370b21025e04b839b06c217d4002892d038e05ec0db883122720fc4957842f299e134405e8cc71282326205ec6ad0741025e0ba839b06c21e847468357000a24b40e3800102f6025c05e96871346502c1124175873600140e383f102f620c205ec39b06c21e8474681c7000200140bd839b125a025cc2d8cc6812f06dc843913929f609d41ab85f5073621f49318823105a220c42e81ab03520344059813730de126c40b8813102a24343fc8803013e13a404b84350572143c05e4097a10e00b489c87a70f421ef43ec80170f261e3c8a083530c765d241c14001800a0e6c3d085b302f618dc3de97f90152123c0d6838502ea0d8c38d96c70f6a3a342fa800106ae53641b7863b0b0a025c6638c7d2d0e06dc43e82c90fce44c204bc39b125a14bc3f2831111c2089499989a280030e6c00285b30c6e5b1c496871b2ff21f04054863502f61e84217820b14f60904c06864f00021bcc2c797610a8a3ccc0088827012d0d8e0ba81ad000a16cc1cd86370f42123c054817b06c653541208385036e0f14418804d0e820d145e3881b110644bc22d827f1a0a180c42e4241809a344a0bac1ad000a16cc1cd86370f42123c05497f90c6a05ec0ba824106c60e3c21783a30e3250b4a2f80010bd213042b696b4874700142d9839b0c6e06b40bd80a90f42123c1208363071e1e3404786230f721dbc68c8db71c72161401943638f4205b41f88e8d21c6505c89b819f084109060ba86372ff21f0431a87a10e365b1ca7d87b504825364311891b0bd21304a2f808b0ada153a120c42f2c8250f40008d06835b00142d9839b0c6e5fe43e080a902f606b438d87b50c4653ec3d0945f0de20e7c9d841ad8b660e6c31b8793011e5fe43e087a1035a1c64a16945f0ffa0e842fa842504aa0e8c43e92f7296e38e20d6c0050f261e84054817b17da188c48d82bf0359089664c8cd529b230fa0d6c0b10d2501361e281b72ed24a14159400584822cac0028b0306225f4c0d6840316d20d842fa8b2b156a2dca002c1ad0f425b1c002838f062e5354553848f057e0dfc9c88a77256e075452b8b83044a0242002c2412d8e001456681ad1656100c0e38b69163204fc189878b273a21e443588c506c60e14203892f0f421e4c2e880170b76013436f44078b365aba120c1ad129e2e1c4928b19035a2da409f8241167e51cc566871116e613544a78b870b1e1e740e387a12606123c175825705de2e0c181808f0e4e3b1487a878f0fee241422886b125ee244c4cc874f09de5042120c94f170e06b45b4871915da2fb458197f928e64c0c1df82eb08522b3412b82ef1632101ca3f830f1702219c556824116fd253e0d687bd0c6d06b60d6892fab6e2e1a0d6c633169e0e845b98bed0b12135c49785f111ba238442b9333035a51cc1759513159906b65958403035924be2fa8fd0835b06b4a138b0307de2b32494c5f5296d02262468088924b10a4bfc49238216512a260c4c10ca6278a1a0c4cd00d214dc42389230a7e10920a3c1030682051a48fc4b702c21fba2a4c54913bd246e046926692230d24ac446a58d4a1524a9f48fb811a17a21a0c5c1068120262668246824f13bc0c885631012049a0ebc19103ae59ca47ac499004a59fa387c20d05de095cb7d43698e1e0da230bc617197513de3c584f691e730b41d6972289731e2c25c48c989fa3812443c3d9136121be0b8879290ab1e2442a486980b601640e141018202199a313c627140d216e3e4898e8c530234a7d92750f220c0c128987b05a218a242ac72d041a2152402c78b1f151fce26b933a8fd3177c04746eb922a1d3a314c7351f85138699080e9018a152c00e9582891f4f6c37d433f895613b419f848e85bb195c32982dc893b18a40a544018802138424e43a18742353c37587e918e2201460182ef16b6071c1ed81b710ca1fcc1f58cbe8fe71fcc682880510b51fce4ed8e0f0742353c3f48c71100a300c177842906061fca42dc32b13b6383c37587e918e2300c1778257061e) (q (ReplayFast.packedGroup 6 0x17bc6a58d3b1aa62f542c78c69164917be3d1849d09d217fc5308d5b19ce35ec6a18a7f027e1fa42aa82f5225a1e3c88785bb899a34ca2b4c4e90b76358c1d085ef1aea50942b445ef9ac617ec4f345bb8b621f5c27494251af635a44d98d528b631f5c3ea8d828ad335bc53083a08983238441788e48097012c62e87cd18b1012e0258c4f18b218c42b4404b98a2314c2c48c59009630e42dd85b118aa1fa4a6a8c4318a61b0cb638c4d12121554260404b8b62315462c87e918a6135c3bf87d318b61b0c054878f189a01b435885ff0aaa34840258c568b771f4c62d45b18fae31622b4c7d718a90a5e14b8464814b13a405286c30c7102962b487cd0d861e8432781c70fae2e1c6438f6f081a166c1f68267063e0eecaaf83a10bfa539402d80a51b7606ec315950d0f7633522cdc4352a1d15d68b4931f227115b615b975c8ad31f34065cb470e365b1c65a853728e61ed41eb81231a720d4c2fa81b70195151ea5b85ef09aa14de6cd85230f9a367a291c5231b2a366c04785371b3a1e3c05486b10fae0e84318806d1b1210043da86670e4a135c37e871b0aa2114c3a785911229148e291862f074114de3e98d9a8a471f5c6cd44019c02151c1f7ce0115060fbc361853687df0fbca6c8d030ad23534200862f1bea01345ac4401815215a41d081bf16b205ec3118faf22850fbe63785370152148c1df85691a9a1b0c3188d971b9e100460083ef0a0e0d82200c4d301761ccc12d879f05de1c44a89840110a61d8c92445238a46380c3dc83630a6d15a65ac85690ada5b1c2b681df0ad115b62918e028ad333f42b68e03036e38142cd85690f4a505ca3980a90f6e365c1818e8d180209e43c28ea5248115b667e8e05197a166c2b48c6f07ca10340db85751a0610a42b681c7233d15d667e8e05197a1f541d086310c5e373c2ba8df48b37166c67e8e048b37166c29bc5370741166e5ac859b0c5e37d22cdc56d1a0618c46e7856918de15d465e83e9180224cca89858190ae20aa2bac56918de24cca3f886b105115b63178e01011e157a2b4ccfd260638122aec7d70741151e3e98e028a6f1f5c700430582d20c12299d7992a1914a61b18d2082232004287400b80160442132c00b04c90d8e00583628203002c08042dd80160b72013c00b004d0a1e005828680db002c036450780161aa2281c00b14a512fe00585b08907002c2414463801639ea20dc00b1e55102e0058a3286d7002c520428d80160a321a1c00b0dc50c260058ce884e7002c13943058016270a180c00b12b507160058694825f002c78d40bd80162252055c00b0ae901d60058a2280c3002cb0b405f8016287a02ec00b2625016e0058a1a80b3002c509404980162842023c00b141901160058a048087002c5004019801627fa00ac00b00e9004e68a9550802315bc31e400ba796004c00a841b00ba0164005830500b600440e28043008a166c649400b80260044a39800a802b004400a40138022004c00ac55d113a2ac2009c0110016004400c8623002218ec76b805b00b207140218045002a004c0bb83330f821e8c00c805d09d2505c86e901d30de01847dc80d1008e0fc4185840b00be403c0248863228214241c1405f802a004c0bb805b00b200440e28043008a017c2d98633011a16048a0864d1e3e42047e24047802a004c0bb80110c76016c02c81c500321e8c021804506661f04a0b80611f724074274846300be09d404f87fb111a011c29b945f0a063c7c2d98fb10a52591a023c015002605dc008863b00b601640e280190f46010c02283330f82505c0308fb909d2407413a809f0ff620f4b63804700ba42ec14980bd192644bc1ab8ee880c3016c02c805d00be626428385468033016c18080590022071400a801302ee3b5c34995a9002250b4005401180c2004418484bf002304bc0218869008a4f2c61686530caa0c0402c80130032017c30f80ab08fa3b5c7518f33070600441b58a08825f04bc1a184bf80c22ae21a1c3011556182453843098ada2ac2097c5f527961b0c434830100b6016400a8013015604bc349406190d200540098043008a05e403085331859018631789e90c6221a4009801502f2118c25f808f0686010c022805900ba1954030908108360c22299c62f13d218c44348013002a05e423184bf011e0d0c02c805f0bea199c361857c868727a4317863110d2004c180801502f2118c2b48043008a0d0c32a8c2d0c1216ea25fca590a6628c21a1c013002a05e4021804513d23c7c0098301002a05e42318043097e06dc1a1901d0fa614a4518463b836e0c02023c047226118a604686348c430fb41dd45bb8686297a2cdc993133a0bbc4da4591a5ea40d21a1c343146915b63e687c91555106e215841a8ad315a452a400b950a002a2b4ca69091a28aa2aec7d70f9a2a3225fca590fa6297a20dc4bf083619ca205c047008a102a024c049008630a431a4533891a2a7a1a1c48d15450c06434853313120c04a7d83430aba263a1a1c9e9060214cc4c4805900ba017c4c2830b0d1649d48df87d70f1e1fa44bc4301868600540099291077e0d0c2b68591060225842cd842d1212096c2b4459b92c20efc1a18049131e10d40e4897d0f021ca443f897486030d0c299898907da109c180459180b2017c02d805d12aa010c022895d07320e1c17e430192a2) (ReplayFast.packedGroup 6 0x1d0c68886dd04f9078ea7c8d2683972684a368d26837318041f986fd0f4a193c2c4879d186a2f3c08e893712de305431687d1184d047696d8138823314d403d40cb99be01ec3eb8cd50d86072a04ec09b00f6046404e8b0d15ae1c2c360811d0d862e1a04ec119013a0e6c1f8941700f5027608c89210136180c1cd817b01960fe404e836322c104661cd817b013601ec0dc860302321c5406583f5013a45840e8812306da423a0e8ccdf03971f4c6704119873605ec08c8cdf014a06dc20186c30866241a08cc3110796046440d986883730e6c0bd809b00f62c345cb86ff023a029421986c30ab22e1a08ecb99135e0bc208cc8d724c65d7c12e40cb87361c54b4c800725ee53ac0dc979c813b335472c8e5b0dfe0bc204dc07b0cf6026c0e5809d1c3a05ec70d80a51aae10cc3618559074102765b2809b1aae330c1e687070c124b6c4648930813706742da407b813614dc03d8d57033a38741d281d08137032c2ff84730b1201ec0e8809b166a389445588bc8137032c2ff847309aa162404e81d10efa099c08e88dd11b64bdc47788bf1276175404d85af06624b7408c8b98823b21dc065411987da1c6ca0740cb81961ac40e88119168e04849f487e51b2636aca76811c824323844129868823b37143598dc88233180c5a340c989b2136c3ed407b81960744064867f023222f403d8d9f168e026e2c486031c4901ee08c88bd114a032c064867f03a2079c33e802f0622027413a877d09aa04742c485ff2576389448181eb0b5613d406e8331097626343f687f9013601ecb62411d96ca078cc2d41198242074408e8118824307444558119a4c6235c6cf8b4728521b7412e40c981921b7408c88d70242367c5a3825d8b12180c2f8412182320744c28811d87362d9430383cb11910466064825d04be1b440e8831101961df4474881b10be048434488af0baa11c42378b6514a2181c1e58339066a047408c823f0fb64c643f040c983a203242c4853716ca50a40f1c87d25ee60da064c0c903a223a409085d516ca604499c94288243217c1888d9f168e0f2cc1440c983a2498ca148b4703a2498ca14985116c9027606581d10cf6078c0e5827b144a28845f98d390e1607a41e48259067603249f68285047a0274090898681930f2418881e90d621df442488610191027612c83c9062207a438587f10ff6027414497ed108902764de82ef01390cee35a8dc885df0f2426d82ee84f719ec0f181cb03a227dc0f1867b03961f7456b41e383a2078c5b28b4713ee2b5a0f1c0cb0d6207440f186070fba30240ce80991c3a06dc4e041e38efa367c5f985890c06048c1f081e930d2207c45f88610b5a0cec2e88a3e819707440f18d9f168e032c5f994e9076a23c2065c1e3168e367c301827b0dfe074406594731b960fbe96d893b076b208cc3440cb968e367c3018d3905e2032c6e5427d8bee17aa0f1c27d03a22d941d28e1d033a078a1d2cb650efa0f943a8427b83a21df413d85370e120e9470e860507b21ec449888d7306e2d921d2c27b0a6e07440ce8b6503c7355c1e5860706221c245268a510efa13f40db840311d2206caec86850d0e066408e811908e211bc0f181e7012a4eea13dc27d1b9108e6c2e948e83a332d40e883a483d716242ff84731206056c2d541d18c7e1c2466185ff08e613544e489cd10ee09f4a22985111ba236c11c84bb115222fc27a92bb120603740ad87ed00ae20cc47181d1087a4e042c186b883a3074413d81ea874b335466189b319690bbe2c482590622261c1d2887b10fa23bc97b924b0b5217c2141c7d7000906760ce82831c360fbc3e7947313b6301c3618b61076a14da141c19d07de4c0ca3982830d8618bc2918b61180e31cca3d884e850751cc98180a9033a0e845b08eb7180e31cc18181c105de03fc8c841dfae7e5c620ced473033906b616b8436833b077c0ce84610ab9067614184690f9a15a40d6855d0e261b0c0ce41ad981215a466183d505ea0fbc3ce87d707421b0c69081ad1b3e2d942fa8e1709aa1d4c63a81b7062a48fc6858823070e1024444845a8ad30fac93a828308d31f34709428387de19ac3e687d7074211a4604828307d649746cf879d082e2d9463a83db181d0a0e17a8cc307aa07a4361853716ca181c04c8283036e2132234c7d70742077c230c6c30c6202a431787e900da157c3c9878f054f082c15343f389ba1a0a1b6d3792bb601b201ad4d90ad218bc2dd803529c23552153ca7b2b4e15f40b88666806b1cf42b494d90c5e16ec2f785fb0c621e8c274887711b6231401a82a713ce11842f142a79abe351c6758d83185e1fa467a84f8806b1cf42b494d90c5e16ec2f785fb0bfe0d8c31887a309d20db473a83f3006a439c27c82a713ce48546af848d1a8d0db62348a631f6a0db22fdcd690fa635aa2f7c56906c615a42f7865b0f26201c2f785690cb61e4c0b8878f04a61974a6c862f0b7613a4313806102f61d644f993c9208217ea2f7c5690c5e17bc04785fb9af635a45308d528bdf13a4a6c85690c5e16ec3d1849d0cce1e3c3c986b10bde1e3c266817b2792051424180eb185917be140817b06522ca4592827d165916ee31880a90a0e1ed438d8d210f46127427487590bde338c6ac8d3f080235946b48bd7027e11cc3f4855505ea449c88685bb0f1d17be3da871b1a42))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0858ede80a70d5c02980511cde19c4337866d15ca3c142d985c11eba1d2c24988a1107e084c79483731e9649a40ac8eb083eb430c0c38193233d07ae7b8830a83d307a40f140e5846e03948bf41e9820a58c40f48f51255a1e4a0f4d631010a1e4a0f1c1c7072a0012072c23b046246244a99182806b00d415c800503c618cc05481e901ca05ec0f597db2d8e0d842fa836505e6378a0f5c0a90c660ae40db913306064c84b63871b203a073c05d83851972350420682c881cb00d40f180a905720014a3997db06064ec40548633286e07ac07294da83d751345f641e98572001471c8ddd017606dc179840d0002358ca398303226650dc81841e7824642720f1c1e31c7600d4002863301820d946f241e38fa600d40028e3908f60d943198de2806b071c00281b7006a078c3d380c10c4a4c0cbdc4035806a320a0f1c0351906395c981945707fa00046b940358fa6078c00281c7006a321402594730c6606dc5d397db06060f6c8999187286e0eb4072c7230b96030a01ac1c70fa6078c0029303006a06dc6b1817b1aea34c43199417285a0444a2b8d4107420efc00b83850cd20ff49b18a9111c244ec44585150a12039422d41e38fa6078c64284030001078e0f1945707fa00020f1c00508064f1c0e3839b02f638ec418913907ea005c2168d1b12ca21f497b87a30c661e4c6f2833d117100165c180051ff5027ea96809e83730dac131871d21e20abc05381f50029066eb4f92d52825048608c8121049904e6290813f091a1122090c7d302322d8c09081390c5e2dba09cc13902322dec43b891911b6242417594d928ae00d458e83fd0d0104867fd811982321ed41b180910f4e04820bac0a9033504663d381e30242078c09c81750bea1c6c0dc81e70f3a1c4c38d87250e061f345c68b65023228ec12c8257166a105c48441e38506078c32c828303c613a422f81e90e261c6c09c872502ea1c0c0f387cd05ea2e343c786b10e9e245c44c8eaa83d31ee438d86e10f4202a43e1850f0fd21e3c3b381fd038a51340758c2d19260bd456385ff1595078e14181e301521fa433341e38e36078c17a81e78f9a2b5a0f1c71b0e260a0c0f184e923425c6c4f987130eb1078e33385d103721f345c6944516c906e63e68b7c827313a43e98b530f9a2d5405481b9012e1ed43dc86e10e36143c09c8579169e005c2a14139958a0bd43d081fd015204e43f4944d08be1d9c3c781c5039703ac64941b98fa62d4c3e68b55024302a43eb812103371fa403641758fa6155427484a30aa22d4c09c87cd16a904e605487e9025701b43334121800a2e12006cb8d001a2df2065cb6d016b02d40658b71164e04845b487d716d904865b68b670d860b2c3188b4b0152023c392806d0f6a1c6c0ba8ac881971f345b640b58fa62dba052c66300d902761ef8ad08137557c0ff400d8136032c04e81210fa6026c04e89af01960484052863f001a162433d8ba915662adc6488b992f3a0bcc1eb81b72ef21034410881f1036208c42b88bf11ae22243f285f108b61b741c4838b058e02d4bc6411d8fa6361a052c337013b01ec3618119013a032c08e800d0136024436180a50f42048c0e38f6f086e51cc7468125214504766c28e59172e53ac13383ed03820f5c9278ae28233003408e83370f422ebc18180cb01363a3408c8123038e3dbc84e411d80f61b0c095800d0196026c4d7811d02460f9c1818baf07f63cecbb3411d92122e5c5cc8775023a04e2095c07b186a04ac36187d3186d04ae61380cb01362b5c09183d7000d04864d78e6d172e1c1c1f7411dadb225ca08cc091172d003603d800d02321b0c38c83f30c71046604e8d8500f6003438c87a10196026c33d8ba902322f8c08e8d4909ba1cfc212825503d20f543a18849113221844d094e929f2360208ec09d00f6026c065800d1b0a04645f1811d11ba4d8c59a411d91de2684a7484f90d62142c09593d882331e84052864f166a33b46a4860303710036065809d0136162403d81191b0a361c37f8601023a1c7459a8e6102464b6c4bb800d000e24ec23684d71aee208c6a4856f0ba504766c386010dfe16243ce8be307a2523c11c800d126e1ac435984d709f2352428594ed19da25bc6b041198196026c33d8ba900f604640908707023a18042c4888716aa048c96d83e512ee001c49b893b001a11b46f388bf104613442d6819b032e17642e88093036201b4876411d82421c1c08c80cb0136072c08e8bfc8397180438381e907c6523c11c800d127224dc35884d711de21846f889a11bda142c680830f30522d5208ec60127d24bdc49d811c82430464065809b1be626bc5cc812127d106e69f4943911b504663d280cb0136162433d8ba900f619ac3ce864f023206e47368c371a520c3c0e58e6b13424d8442141cb8f4a193c61b85890cd61e740e588db03c61ac4a7488e915be38dc3168e5b2d322e620f1c30f0f4a193c61b85890f3a53b471b878b14ea2e620e5c89912de53a4bd58e3683730464065809b00f618040dc948f1262235c0e5862d0941072e3ce867b01362ea42c480cb023201ec0dc8601291e24dc49c88ef039608e435881e31caa3474a76896f1c51078e3ce867b01362ea42c480cb023201ec0dc8601291e24dc49c88ef039624c446b8861109608e435883e303d2078ca648d2329da) (ReplayFast.packedGroup 6 0x3f7c79b402f80ee3bfc0158e8301da00bc78b816b0ba200c47ac80291d9216dc7ae8f310b1a092c3cb40779ec212dc32580771d6200a4764802d015a067c74e805f00a22e4a03bc0291d92067c76f85a31d39017e0188f5900523b242d985b72c063d72022c66f0cda16dc249403180523b24337866b008a00c47b284b303fe11dc75884e900be3d842768e832c72129474e819f1dfd017e02280311eca07fc758805f02d619ac33784b308f2167c7b4847709d201b4311405f80623d94335866f008a12cc23c859f1ed2017c02a8efe80bf198cab84031808a19bc33580771ec2132c0188eff0cca017c23b84e92d41017e03b8f61099600c477f817301ea005411581591d6212d4254805f1eda3d7441d84630b1a20cc7a581611e2d015601480551d9100c603b8f61006200a4764803d00a219ac22b8f4b0a063cdc3c680df1eda1d2425a85e080ef19bc3358045096211dc2768e8302b23ac47c085a91ed201dc3308efe80ef19bc3358045096211dc2768e8309d200a4764963900a501560cf8edf2d6e3a72022c03100523b2444b888f107e011477f80cf094e015425984b1096a12a47b28f611eda3d7403b8eb101aa03ac029407780523b2401e86710cde03f43ed819f00ee139474e40d580523b24338866d02de04bc1238f4b30da3ca2067c0451dfe220401880ad80523b2401e8051033e068476f8e9d1eae3aec79b80df00ae08ec117823d046a3d2c7948f6d1e2e07541b782df2759014e0cf8e9c808b225c41f805f008a014c7b285a500bb01047584053912e20fc02f88930ff62204447803100523b2401e80510ce219bc02e8f611d12033c07980e701da015c79b8e9d1d06014c11d82352c3a01e47948f4b1e2e09d43ed891101fa3ac202ec173112e20fc02f888f113624040148ec90cda19ac07a84cb0cca005466b822b0b661adc0ed8f6d1eba118c123805c80bf00a4764866d096612c425a84a91eca3d847b68f5d02e603d4404846300bb16347948f4b09c63c5a022c88f113600c40148ec9007a19c4337866d00823ac407e87db1dbe011474180791d3a5a2c0738527092258147ae40458082220440780291d923ac4018803d02523b7c0288e6f0c3a5a1474e928f02e23d2c1978f1705363cdc11d80d500ad0106aae81051dbd00a60208eff00ba011402f805d29263ac40148f5900a212cc2d2815d1122233c2eb85b310a23b7a02fc05d29263ac40148f590cda017c7b080ad02ae3d9425985a502ba223c440889b101e2ddc76f80fb10a22af42d9851f1eb9017e02e864b008b1f8c7b2404180ba0102014c05d00520106a25810d0fbe39bc2ca811e805300a479b84591dfd00fe22c8f368053017401f84c500523d2c0228eff02ca289c02f822b04923db478b80411eca057c47f883302c203a2020c05d008251c2022c03f005201147a5404182d20c1402f822b04923db40208f168053093c014410380a2176a022c1b1008902b60c181871d063b7cb568f68807f02b47a5803f008b115c77f403f815a3d2c02e803f1eca131c1808045028e3db47bc82491e2e51c4020c02f0cda19ac08580411e5e228201fc0f302ca02b47a58f6100a219c433684b702063e6400a8f2904560944124803f1eda3c5c0af802f11fa238c4808057107214b406b82111d063a7415c95ee820712dc0b2805d0cde19b426484bd1eda3d740af964b11f903a6a498eb0815b39bc0fe405d82a23ca40f7816706e23d5c11c8f59015a08ac119822f1eda3cdc02e80f301d23bfc0d18e9c815b040c758802d04723d640f7816702a23ca401f81571eca0d5c02886710cde19b41098841107220fc45180ad049607b479b80291ec212dcaa987ef1d06033c06b8f311d3a55647ae4029898a03dc01441ed83de02b412583570ce219b40a88f29042620e40818eb1005a08e47ac83711eae00fc0ab8f6500a25afc7b084c5144e110477f40ad86ae19c433681511e52084c41d883304723d640f7816702ae3d943358f1703da09d411684b709763d847b6805f04a63cdc056827f1d0508b61ab86710cda054479482130cd607bc081884111c620fc758802d04723d640b3803f00a21fbc06783090d6e3db2081c1ef02a23ca41ab86710cda19ac08192692a9e0cac78b822d2a5508e611c95e91d6108e60ab8f65096607bc1b88f5702a23ca41ab86710cda057444b883f0426085c11782b905823cdc74e80e928863b7a0f7c1511e52055c7b283570ce219b47a58231042620ec44895e91d6207bc7ac81ff896605720f7c3571e96054479482310ce219b4109883b02ae3d9442088e302be3db4af48eb129ba20cc0b088f51e2d0586338866b065e07ba0afc66d0cd608fc25d86b682bb19bc33585a508f1055e2e2961b1dbd05461b983791e9610fc7ab414784860112020c5c71eba0104028810b095e597a085c66f0cda16cc2e38f5d095e124a029c22f04663cdc1808f6c80a319c4336805100a63bfc0ab815d02a23ac47a58ec9028e0d5c1b992691e5220dc085414780a63bfc0a88ec902ae3ac40ae8f4b02be3d940a68e6f028d014e0298edf12463b240a796d51d61042e338866b0215014e02886710cda19ac1ab80531eca056c0aa81611d623b247a583731e52084c41d883324d2042e19583490215014e0298ec9029e3ac40acce6f057d042e0f78f1680a7)) (q (ReplayFast.packedGroup 6 0x5ebc5b2409180661ed437087b907d650b49b387a10fd218c4054850f0f1e199c08c839703fa1d9c0e2817b08a6072a019c033000a1f5c019942d1a422e245a1800516c226cc5bc406b81220012019c06b0f720fac690803301f503f63e6843a81f71e842198435062e0e3c55394d5057e50d41bb8a772eb61b1a019c7b5006601ac1fe86e10f720faca1693670f4202a401a848f01f6023c3c9833d068e047c45a86930c3a1b14848908081f7308c6db8d73036e0a7430c83a0806701ac3dc83eb285a4d9c69087a101f610cc0198317071e535415f9391091e601a07dc1c7285a4d9c3dc80fb0f26150c1a385792d7a18cc2d3869281f701ac3dc942d26ce1e8415f944d038e1a4c48d80b08067023400e94d5067a047c2c287d727521f3c019406ba6ce34843d080d700d5037e4848269091501ae3da86e10f8601ac04887b900d60fac06f87d70d75037e06f9367285a5bfc0e380fb2c623e9a035c7b907d650b49b3806a81f71ee41f5942d26ce03ec035c92f038e037c21196ff00d50246048945481f71ed437486e10f720faca169367038e037c2a196b726560b9c09281bf0b3a46ca06fc7b50dc21f0c06f87b907d603ec07481c7285a4d9c9958543011a18da07dd3671a421e8406b40dfa6ce34843d080d701bd03ae15f94d481bf071c3dc83eb285a03a406f86bb037e46cc2ce8645011a46bc53c84cb0bd1037e3dc83eb01be1f5c074c42303c5037e3eb87b50e3650b4b7f80910f720fac37080df1af2071c0bb84231299037eb7f809108261f2c7ed87cd087100ce6e48d85172e00cc69340dd8f421e8c19b40d99c8a5df420040d7a9aa0afc1bd40d5a3ba47c415e905a80af05c402b40cf948e119a066c6550681031e10785b4817307d430940ad98622baa028c0ef00a1018e33a8062814b1dac132409586c6189203cc65f014901de26e851c80e30f94066406b83d23e9a02fc6f70bb501767228d83136e37ba02bc173165d01161ac8044809f1e548b0401b80363bcc30e401b80360ba400d8eb9009e0d1c8ac84572285013e00d8feb003604cc00d8ef300460424083804f22da04c4531968c809f59648b99143009e45dc325801b1f920364af490ef00ae5f5406340578a4e152c8b785b7067d013e9bc801a808b478c1ac912306ba483200ec08d0f25006e34980e703861a4c0e3814d0d26059487790991f9200c407e804f0282206446a817322ee05c478e818f22c20074022801a809f1a4c0b9917702ca43bc03885b30b6e35448b7404580de08ec11b915300ae451a00ec63f009e176a00dc14d0d26059487790991f9200c407e8141102a011401e817322ee063c8b0802b13a6580425b84ad22da45cc8b793f70a7a1394966958f2c920514a0d801d00361ce413940458d2605c478e90991f92063c8b0806f008a451c02b845522a50116195869302ca43bc01e817322ee05c478e814d21323f24018802b046e01148b980dd10e6247a02bc2992e0500c602b902d01a200c202bc11701261a4c07383572cda070c95481651e3a43bc1ae835b229245a416f8ace8063045c049869300be00c432d91768063045c049835700be18fc816807900761a4c02e806b006243bc32e917300ae01548a94031822e024c349966d23ea056c016816500ca050c51397191e3a008c8b9915304765e7c0188e8722f21fe42d2916d08fa1264274828b228d01ae204916880bf071c349405d8b660d5c09f87df21dd015e08b8093205a00ec06e818f22c21a4c01680f32e324aa40e3814d02ca05cc78e863f21de0dd48bb84b700ba4c4409f805680bb08c411b9149228e0b4414c97d880af00ec01681bd269621c4091838c80ab024c08b902d026e0dd425b80dd00aa452402b805d06de115478e405d8e9a01f202bc093022e1a4c0c79161038e18fc0a7802d007a0d5c09f93110d2608ec11a8f1d2a4e451a02ac093022e0344349814f08aa3c7415e822f005a00f40e392a90c7e03d432d917322ee1d3425b805705f622ec04c856a80a74aa4073806b02e20e643da83610dc21c6c9f98e2a80a31b14279829108c901162a0865d26160ea2020d5170c4900fe20596a910b2193cacc403182b600b425b8566805f13342b88014805354e42234009801200a402a81c71dfd00a600480550cba3bfa004c02f1dbe002477f80291d9206847ab8ebb007d00be0048eff0052014c76440099dbe00c47ac80091eca131c01785b30cb6335a017c0091eca4e347b08f690c8a00c47ac80091eca5b547588173098e3d84337866d0cb6335c16985c31d063d7406e819109de12ac17284931d3a226cb4588b32c7900260148ec900ee3bfc00480fd00b9002603b8eff00be3d8425b80291d9200f4338866f005e3b7c0048e9d01ae192408188cd11a61f6c44f80b900f2158c74184e92c99002603b8eff2cba3d8403b8eff005e3b7c02880411d6239bc30e8e832d16149c0568f6901ba017c0148ec9007a19c433780450012234404a86570009011625b80311eb200a476488bb1146158c02284e92c923d72056c0dd096e19042d0812680bf00b402e402f80ee3bfc7b080311eb200a476485b30b6e017c7ae8e9d097a277c2a485450a4e3b7cb2d8f69015a00b40178eb0815b190406b84b700523b2401e80511cde5b5475885a103ae3a0cb269685092a13a4154876927a6) (q (ReplayFast.packedGroup 6 0x8940e387a51d1a42b475b942d01f908b60918033080e331a115c19d0456183c3018619024636b46638719285d08ae00285f70c1650b459e419f833e272c8dd85a1214908960db81bf000908860df839b0782100c04885f504261ab420042138fae2de2101c20304231f343e98e488407391c3e48e44823b1f3408e41cd839a1f4c6f041cd8fa632046d880bb039907fe3c388c083f32d4c0fac7d316a107be59887d3166507b60de807c834306940d0915320aa46442a6968a83c7107c3908313137e21d410681e310d907a620e89d083c71d2497341dba86e006a07dc60913ba1f92037c149029601bc0118021044203ea0ebc419091a02ec83041d586c600ca0e5c8c70b7906f63c5879907461ea40c741a7834e21ec46e87f2834f096c1a8419f9396167c2d490aa831f0c4c20a858f0db240d42c798088307546c037924c82ef068c80f41739f2a067c21840df860603e406f80c282c318248a140df82c2037a0b3ce5d02a22d4c3028b3682bf17043a5415d867a047a04dc4e90135056605d8d4482a32cf40908b7880c71cfc031413586c60262096c60929c504a633c8f9281eb539408f40e787ae0f7c66940078246001a007c171001d026e311809880cb1e9438c94172ff20eac212405f82ba47ca02ac00f038e196c3c9400f838e0d8c00781c301ea039c8fa966d00c20544b8c813500aa07e402f83f517fe013a02fc3630a4a55447ad81f9063e25fc1dd83bd07f604a47fa8e710c7a137c24c938480ab071c32d836300aa02a43dc8361033a348404c878f077e0c54a3986b1022a30ac8a986031a1901560e3865b06c64f248bb917322a6110c8b480651f92426402a90ee801f5c640e3966d038603d40a8835701ce47d4030809b02f64bc4b6e815f038e0d8c292812d02b205ec1d683af077e05f40d881fd0f1e169c35885b30c5e166402f83fb033a34843da800f2b2630ac08a8411216d017e292863f28e64f240b38a3700be23344088173044a126c868417382e6110c88741738936069480541678a4a48dc7fe923109da07920afc36302fa11f40fc953d07f60adc1a1407780ee11f20acc08d0b4d055e0ab8def0f9a37ca0abc7d30f9237c206acddb0fa6376204dc17b02a25c64b3691f500c2070c07380f502ae0dbc09681c7278a10a404d80d502be056493a816707a505be61a87c918650566101816f186a1f240ac8c3282df05bc6448c4107a642c44b486c3024614da0b7c15902cf0d8c8ef815d02c34ffc304827882bf056432840d581aa05661b187b881ab194406a409b855a2aec04d40d587a603543a68fd9216a06440ac415d9fb2064485a415986c6477a0abc17d056e05ec405875482a359b41cc414f82e2290a04dd66d013501ee03d8dbe828f053c2cf8146829f447482f819f2355051e8329120828b3e5c7d9819f1f9d04a626e864f1fea10dc0538048824f2c2408b87cd161904663e78004822f049c584811702422be4a168118824f2c2408b812115f2043430f81198fa62c2a08bcb090c6204363eb800482171f540024109a36243ec2db91ac820f51ac81a410391b2364207dc6af2dc21aaa057c2cd06050266ad581b7001f042400740538f9a5bc43da400f89d23484029809914fe02bc00791f5090a4f3460387cd01523022007c0af00a6024427480931a42071c8fa84850f720eb432e800f2e36110c4f940af80a6026404880af012600cc69095d5015a03ec206840908222e845e194d9181103ee53f84e908e61d648de40af8066014c049801b0d2649a4616409180660d82029c4e900a63f4cb7f914280a700cc8d0971b1fca014c1eb84431f923fb4a268fee80a73f9402984551fd100ce3dc9367285a0fac048810300662f7c69a8099036e35a40bd86071f9246848a14033820e02440198405015e1ef408187b907d650b49b38d2102f6042c07d8d9b0c0645a2057c033080a1ef4048810702061ee41f5942d26ce34845f7860702f603ec8b44033820e02449b3942d020600cc5f78607186a1ee41f5817b036e02a48a14033820e040c04880330f720efc1f5942d26ce05ec057810b021a53643188a6518c626e46c7410d80fa18bc02682ca8217026430383cf1f9202c40768459228502be6e48607015d041e081832b3046040c048942d1b5e06dc201829d0c321002081c7b907d605ec08181070122042630c86070801040e048801b0f720fac9b38d21205a04248a9810324765c6407d88a722d104263a4874d08aa11648bc917322b2118c8a14103812200cc3da86e1285a4d9c0814107820e50b49b3845301221ee41f58d2102120b2c0bd80fb003a0d4c0db914d072e5c6489c41098212041ca16936701221ed437486e10f720efc1f58d210f4203ec06b87cd1a722fcc67c8353036e4e7409f878b10fa0d9c41682052ffe069a084c107285a4d9c22987b907d60c0c60c843502f64532083c033285a4d9c22980910f6a1b84081c7b90c5e023c054850f0cce0d1cb5e87671f4502460488b7901221ee41f5936715a6040c58d942d16862cc49ce887d25ee21dc5b041038f720fac3da809116624d9c56982591a422e24335942d16861bf41df810316a2041c5cb861116f21614be24107877e10143cd41038f7200cc1f593671a421e8431880fb01ad02463e6809116fa1ee4a168091168e0cacc1383eb166a) (ReplayFast.packedGroup 6 0x188c3c7803d14f661e405185fd017a077402d403f802a00341f8819d038e075438987190f661d640cf403d801a00f400e8bec807b00f400692670f2500f600a800d0f4202c494687190106073cbfb8636805f0054b9680ef2e2e1c64a0b88eb0f2e073c021402786e2019a00cc027003200545694019803200fc0178015001a1e845ab8401033a2c945b2863301222fb45a485f507e200741c7815d162a161401e939c80d70234a6a403f807e0034002807b0fae1f3c0178b6d00d61c6457681270f6e02343c786b1172e003400280e327320baa03dc06b001a08942c487190f6e0efc0e380050f6a00bc00a87a107e2032c0bd808d039e53541a280670fae026c03d84ff0c99026e0bd800d038e00543d0833302ea55e416786390a36515c74d407b805e032c3d08433255e18cc2128b5116620954be2406b80f62de403d806b0fae00bc00687a11c3e36b46b18e390e221e7c12c83c30f9a0bd471e86330222100c6ee8579070a134c392855504565e6c3588885115a1e3c22d81fd011a0b5410e406b80f600bc006806b000a0054981800d060609e405487d71c4218cc2a98579037e4632035c07b00d60034366807b0f9e01ae006806b1c7901ee03d800d013d01ee03d87cf024e009c03d809b13ee038c5cb409f8c4600ca04dc00d000a1f5c5a14099ab0a4bfa045c3c304b24c9a035c7d71c8d00be2d9802f07fa0034b214049802a4ca2021c015001a08d2017c02f001a01aa017c02f001a16ccbfc402f805e00fe0068213000900f699c93dc805f00bc00680050bee06742fa8090805f00bc2c785ed11c24ccc0068005002a1f5c369402f8b1e17b4470882f004e00bc214800d044a0acc58d402f801a16cc31b4015805e00540068636805f005400696c728e60d840178eef217100be00a800d0c6a51cc00a800d2d8e00fcbfc842f046205ec0ea87a106c23a34a7d80a90a4e1cec04d862328be1dcc14986f1058a437401e80430f261e3c24b8ea307260e441b7802f1eea165c07086bf096e1592021c03f28e65b1c0bd87a106c23a34a7d873b001a0054311945f0ee602a437893b10136149cbfc842f03aa1c6c13a9267011640747dc8455013e260415e836f1d4100fe013800d2d8e049c00a9473000a0d842fa809916f22cc4a3d8220804f00340864019801a046200ad473002a009c0068005003200fc3e78b34807f05ec0068559008618e2013c275001a071cb6381d5002a0014a39817b00321dc4100863329f602341b0878f0f420a8431185cf098600343d090870c9a450486e85110a1200fc1d48fb901b608541c1828e802b08e4a7d96c7003208040ea800d038e1c6c0138035009218cc00687a1011a073c3c7864d04a6211c01f84cd002a58a46da404980325b1c0ea8201004e1c6c3da8633001a00d40e38fc1011a1932013c3ed001a009c14f8639004e2e8c00681c70086534411d4027801a071c11b80430fea06940138124808710d42198027b01a0c84191804280330034b63823d047e51cc1b085950c4617240138735266e029410d8018804f5b1c11e800d006a090ca3986330f423a3438d81cf29f6023411f81c7048a16542c980270f1e0d84311817b0092569c0668c21054a1454a2391be8093536402480a71842506c284961f237e07c402d42458f1e05ec00681c7099a1932121c23d001a00d4b63823f0b0a51cc1b085f50132049c298822186220884201852e847f1e8408f423d8e360034a118239047a075400681c70f4208dc327823a847b099c310423b824a166a11cc71b25b205ea11bc00d0c7108d6933844c84670cf43c942318f42123a117c00d17d908ae3cf872509a65e6c37542018f423a320ecc40900f907560068224834b1024208868e82d305a437d41758d460ccc3248541106905b6a84860c81fb1f3cbed40e384ea0cac07180fd0fae60146bd40fd82da03f20b9c0a9001a21943148fbc81fb0034311819d1a4203f4ae0416da85a0cac13a941707e204d63eb80fe81c71f5c1cd827501520cac3d08e8d07e249d45c481b70f76384205fc17b075a02fc2e580f881330efca7d816c80f70034002405382e643dc81981a5232d00361b1800d01521b0c00680530cb218bc3188033001a02443c9855f1ded014e36180331a42014c00686670ba218bc318808f02a22d845a180e3160a41ba029c07b00a61b0c09a8dae80f701ec029c00d00a600cc230809080f70d8c36180990a6e180c019809911be32ca029c175001b003403d86c31c5a2d0a006c07b03aa14a4006805300f6080443b87cd04562374477807b0d860754294812701c62b4c92581d8845708043e681d528e6049cbbb8b3080a708040ea852900f62d940ce824508221b0c117940b045660542fa87cd00a61a5c6608e110bbe265a117c07b033a2c9203dc6c303aa0804294813500f614dc3ae822e8457502c99c854684030d8c200809104560802117c7cd196508b657987570f2108ae019822b001e59ac02a422b81fa00cc3d28e8d01321b0c11586031b5e11843e69710845706dc01980991a421b0c8568123196232cc23087cd00f503f607e822b024608b423f8033038e08941178bb919a24f841ed82f52f1e4644208830326063352117c0fd0066048c04c942d0fae32ca07ec03308fe071c07e93030f72025c04c942d06060454a2693b081fb)))) (q (q (ReplayFast.packedGroup 6 0x5d12115c00127fd088600093c8843b00049e3421b8002393210ac0011549084e0008e64842300041fb420f8002345a101c0011a1d08060008c8083f7000463d41f1800229720f5c00114b507760008d4683ab000472b41cf800238ea0dac00116f506ce0008b1c836300045b741a580022d4a0d0c001172906760008624832f00047114189800233720c3c0011a3505d60008cd282e70004729416f8002312a0b2c00119fd05760008d2882b7000471341418002321209ac0011bd504b60008c6c8253000471b4121800239aa08ec0011c65046e0008d24823300046f7411180023232080c0011cd903f60008d8281d3000472240e38002399a070c0011551036e00083fa819b00041fc40c78002338205ec0011b8d02de0008cf6815f000469b40ad8002370a054c001175902960008c12814700045fd409f8002309204dc0011865025e0008e18812b47dc0d0910e812700041fa40918122024c91085a12199024e2d2859f21a1024628b922681070ca42b68aea80f7000404a407580020474c38404991e603e2021c00118ce1824636402fa07a40b40bd802f01f223cc0c281892016275c7ce402fabd200ba020d001030e4072016d41b065a199a00cc001008218bc31682dd005a0064024860904050066000802d0cb6197402080190c5e18b416e85b30c7e01d4021815704061e94096860922ee40b4877917325ee031c30a8a370a5638fc4a48c9b21322334033812302362044b9a81d124e6050203ac001005a196c32e80410c5e18b416e863f000205ec0d88157040604b430480c711c2326c412806700ea0efc1f489b1032e1c043e494ea80eb000409692f71276238441280c70c1216cc1ef87d32ef2417490c921b0c2e056c05b8fc480cf00043e9816e80935a2c00d402d8002010400c862f05ba080c2ef8609008604040168c2d01f25b74a2680490c8e0a1c0948e7280cb006c616406391ba2384458882f28ee06ac2a881b10ccd010600080190c5e18b416e81570406177c02180c730be237447092f711de222c4a4804129aa1e4c9c28063070a1ac47368d29036e10240328c370f8e5cd41f48e65295e1bfc4e2406587b60bd422d40418002031cc2f92f71292238441281570082018cc348ce080c70004397927307fd012600082dd0c5a0124aea87a5003203e41fe80ad056e0982024d6b72d16199a020c001018e180c16e8049084e5194007804102010126000860302ae0d941e940438002080c0bd804929aa0fd45ff804322c101260008433034a45a4021c603018d010601680f8803357a400c403f8002080a01ec001042100be373849e805b5adc00d4019803200043178202803300b401e8018805b000416e862d003254542e6802f20761b9c04985c50b6618fc0808551228645dc8b79099036606d4256802d005245b42d2845d2b2a11d4ac684d5306e1c2496b403d82ca4a3a017c0010c061824317820f1c39006600082dd00321a4c978817b015a17140808aeb075e05f42e5862f005e00f422289cb006500f62628a63090100ce00080c6805f1824301802e8033000416e865d003200cc0fe8dbd1de500ce2e287928033059400c817a805f00042088e1c80331dec02a401580022f2c3e98bcc801b2cdc0908b50800f0cdc000c0012fca001a000c001001a071a000c17b0002003402080908003001c01980010032012400a800d0606001c3d087b3005e00d4a2b8635015e00fca2f854500ea1e4c3c784830d3e0c740fd9878805f012400a800d247623ec00394d5001a10cc0744019807a00540068001009248ec47d802f000e006400a8c21046603dc0f5403f80920054006923b11f500f600383470f42007615f8792800300049d880188003000400380150066336c00e874d08b244fa00ec015000e00cc66d8093000e00cc2fa8019001a1e84227845908aa110c89b9135033200f419e881b11ae498ca108d691ae61f9432684891ab9000600c81b70032001c7dc801d000209fc897834b068a32a2000c01d002a003401e87d717b2110c000403d800e00cc2fa83bf002a00643d08c1b17be110c1cf838f02ba01f42c28bf6803b113c89b4007800e00f40068019038e005401f82010e1a0fc4981801d000e00f40068019038e005434993b1026a5f6a01fc00d17da080400c8015001a0fc400e8007007a071c11b869327621ecc01f83f30c4500fe00a800d00850076003803d001a00640e380150f4248ec01f943d00c618dc746801d0e19018e00a800d060600f400c81c70f424c0c1f88e8d207d00fe00a800d24760c0c003803d0032071c3d0831502623eda003c03f00325b740bd81d5002a00343d0930306060adc405822f077e0eb41d787232ff24cdc04b84890f2618cc01a85cb0f1e06741be95a7019a05cc13c80071c5500fe00687a10c6e0adc53581790c7205ec0e3801517da0eb400e808d255a07f401f87b500c60c0c07f87cb0185010e07e8bae807b003400c81c703aa005401e8bb107e205ec89b403d801a010c31b86350e765fe401e8015085229ec058945f00c9010e3d0802f007a07f400a835f2af2003411783f1011a00fc3da8cdb0c46145402194992dba019a021c22f011a00bc00a83f106be00fc3da8cdb0f4200f40fe957900865a0c033c0ff001a071c8404043802a08b4117800d07e20d7c046803f0f6a) (q (ReplayFast.packedGroup 6 0x1f543e48cd4803f0f7c126801f07be0f640938647005e01140139734808b0f7c1ee87d315a500be1ef810a804f18bca72401f87be000200dc19d038e006c18c87a5004e007c244802f09f618e2017c1e12d66150a00fc7a50c6e18d40f08541023e150c48d80c5003e15ea013c1c70182067418c97350f4a30b43bd81fd0c6e078424e86fb08525cfc1aa401b818206743d280050036019413c802f114e15d4013877b02d21e4a000c04500020932036c793072e098c24182ff014e06e41a28e70800300240d08001001a18c431783fd034a032c03681b329b224240d381b480db1e2c31881a5001a0ff43cf81b5027e135c030c18f0dda40d2004c24d00121f54002862f0fa6032c3ea800500020f1c0448b6080131f54002800900c20004a6a94d90c221fa4484858500d9022600683fd00022c6cbbe97848013024c00083c70faa00143e981270ef20184126862f019600242c78b7880130024188879f09722c6ca6c890900db5dec5bc406183ea1f54002863104990116002810d0faa0682014c42b001b515c99b862f0c6200a40068119023a044407180e909ae0b6c2c888ac801b00340228061266e09c418f806d06f901160bd800d80c20d8c4bf800d014645a2006c6310c5e4cdc01480610f860d8c006897f008a1b8438f80890cba02443d6860916621824484860904322d42048c6e11ad231fc6ef8091083202ec2a4892b20ce418c82f84eb1b5d02260449169114e40b2044c7a90f5e1eb4044892b0122025402584f902b235146ae8333091a1e1c09b890e812b0ccc09b8095191631ac63c848d09ae1e1c2c7858b22c60e7436d409582ee106422c9138812335a47108c7f1bbe075c7214089866604dc04487650ec61d7c0488d691c4231fc6ef8e431b5e096c2468991039502463028c63015e08646c74089811235a463f8ddf1c8636bc12d8419305619b450a40898c0a318c0578d8f1b821084165400d86c61f0c01493370c5e18c43d19515283650dc196802d2a7a174415f869316f22e3c5b6800d050607fa030c029266e18bc318807d04fa1f0c1b1820f01125454a0d953d00c20b640ed40898f861c7c318862f266e00a403e820f06c609f4022809103b2025404487af089e47da044c27d00fa022471780a11ab902262c781bd027e13e46a2820d0111025602581bd18f10246318862f266e00a403e820f06c609f4022827100c208a4304826f18d631e426097b6808b5cc401486312642024403e8095066600a4022817a81471034201804a812b01140bd862f02c60d8c02282ed0c6206ec0878611048e024c1948b5112122de44dc8b30812300a402293370c5e18c41ab8e9b0a0e024442881630aea0182048d32102f60cca022d3370c5e18c41b1827103760c0c68f809100fa01140304091a66e18bc18f897f2a360df2022c1bb06ae09f494381490a320114304820e80c32d445c78b6d02722422014c62f011e0d8c01497310cce015e07b9542805318bc04780a30abe1f0c37783630c6200b402b826b04fe037c0518d1f0c5e023c2af87c30dde4cdc138822900ae09ac13f8631005a0d8c33396bb1f3629ec105878f0afa13a413a86b1038a04bc0a687d3047a095485b809108b20be417b802914e63d3202bc62f011e028c2af87c30dde1b8402b80611a3e0ac40a7879280c318bc04780610f264cdc8fa91bf0f1d0186318862f011e00b4051855f0fbe19743e1836300ae54f411d86ef0dc24cdc3d1878f0f261ac415392c30c8e0d142c2869908da01843a6822b022a033c0cd8ba480c32f6c04a81cd02ce135c2f988dd11da1d3c12e85550c120b2c08180ac80af18bc047855f0fbe19743e186e10c6200b402b96850301015e076933700ae1a440fb879302e2018202bc0570385028e317808f0f2618bc1b1808f0146199c0bd8631005a1e8c05294d507260e44049813101560ca448480b503f205442068062814b2b7419940a38c6218bc047802d2e62028c3e1862f011e0294a6a80930bba2c1a052c65d02f618bc3ef818080db18bcc359337030605fa016c02d065a01b2051c62f011e4cdc3188363005a0a143e980a50152077409a812d014610640f183c323da03340b240a9832e012c054822d04b20f0c100858f2ea1065e05d822d2095029606a80a5032d0336a6a80cc850b1f4c115428396f206843028b4284ff50fcc1f92ce82ef45340bb9132841f388463f8ddf0272390a031c0bb0b1e135c2f9836300c502960fd811d05e602ec18180a51d321c144ca401582ca05bc107801501761c1412b8e99063509f608e807d022204640718139841a1cb409c40af9a6a1f4c05740f381e6550a13dc347001d00ee01d893e84f357a461641efa6a2120a000c00103dd07e600081f8839b00040e640df8002037a0b3c00102cd09ce000902482af00040ab41e58002079206ac00101a9036600080d88207000408140e78002039a02ec00100b9074600081d084d300042d8426580021142130c00107a5097e00084ce813b000404e425d80020c92126c0010499095600082e284a70004328424f80023b8a01cc0010071092e0008f5484930004bf1424780021bd2122c00116e9090e00087fe847f00042f1423d80022a2a11dc00117e108e60009016846f00044d2423580023cfa118c001076d030600080c0845f00044d7422d8002) (ReplayFast.packedGroup 6 0x1f1c6c2404d8cb6535201dc021007600dc00c8b96807718bc01bc03b000a00dc0038e39033a071c00f81b702c202540bd8d1f19a2048c85695d524d2019201dc007000a308c64d8e388073007c183403781a6001a010c7c9000f00e4003803b260600840d080391d6e03a40888365006d00ee0d0803903aa070475b81c702f606748a14039804200640d040378c660462010c02102f600e2010c0e9006e008408d803b13b2040201dc1a101221044010811b023a1cc42bf811104da097a01bc11d023200ec0808783006e008408d81a1036e1044b44915b022225244a5826d084e4f14416888b01c60efc0d581a9139e02cc09b820507020b841c282ed08b500ee01b8021023610a4024403781fa046401c80210236047420181a102fa5d2c02d811101525b8c02680e302021e1c395915b139e00dc4a282050312231405640398042046c01d810100720754111800d01fa10b431881110232068402dc1b7078a523201cc0e900760404010811b29b225fc08880fd012e00e4a5b88e12666018201dc7cf01d202ac03a805b023a1e0c010811b014200ec24381c9015e0444102949700ba33ba01dc0ab00ea04742c7805b0f0616e42e880a512864bd481a84d500ba081401d80ae80bb135405e84d10dba016c39b811d00ce60543de808b086a01742ec822a8117008408d8315043e03f476d808b0c9e026a052c11d0f06008408d949702220c54a6a80fd03d2062201dc205015604742c787830b7217442de813b027a04dc34d8067302a075402d85270042046c10a80e1017a15bc05f8561116e22cc41e803b014a40d497b8949292e1efc08882170dae0c540e983a701f9029610a80e10dba032410381d302220e9c052403b896e1e0c01d94f1016a041c41786d5281902fe02d811d0f06008408d8eed0a963c7c0568793001e068205ac03b29e206aa050c0e9023a019c071939b12864bd42c780a0815f1cdc35740ab80ce04743c188c3118a4bd44a2981280eb019c08e878300ea04dc0b1930f0ba202ac07e81e9302a3b9c4dd818928160c341df81fd069d02ae033802102360c7c18a83bd04ce0c0c11580ff216e025a03ac0670042046c03a80fd063e0c541de8267060608ac8a640758042046c08e81e92582062202dc05b0231019e3de8021080a019a02dc02102360474208805b00ea04440558205043e273c07140ab823a1cbc3c184110f7e250c97a805b01fa2514462925100ea044405480ab206a03a2056c3170e960e3c2c2899b06fd02ae010811b023a1b745478189062e025c2c385bd026e153a054c02102360474243848d0392038a03ac0fd0e5e04743c184110f7e250c92880619346068202dc72f023a1e0c20887bf129220b4010811b062a044405d93170341013601094d9023500861ab80750202018431a835700ea040403081d5023a013498181bf0222107c09f878b01fe03a402d80210152174498788cb105e541a054c1d5038e440c321910080431f8c0a587df0042150c29d96d680b701d40808357023a01840ea804d01d24c0c07f873b037e04443d1813f01c6083402d848f03aa02a488486770bf202f202dc05b138d02a6181822b21ea441ca2d8226814303a40d080910bd901d60d0811d036e03a4abb9691104e1b542c840618c62046408e807d01d200341fe813f0b1e135c030842b153a0442030c79d027e1e2c03080fc809b047403e80fd009a0682039c1b1027e06ca02ec111128e047202dc073044d0126024800d2ff1012603a804904d202a402485b30f861ceca2b9337001a02ac02d80a10faa06fc02e40a183aa39446f18a7d003e02840d740aba81203a2054c7d700e9029e3e98140811b05cc998818680eb003401a40498092172c2fe80490b8a1f0c377827f0f2501263e1873b28ae003403a81c70092003403a81c7011a00d43e186ef12fe12fc1de87710f26173c53d92a7033a150a024c3bf001a50dc060819d009101d63e1873b28ae00344939437018206740e380f8807f00fc003945700ea1f543e9840d190501d620680a2807f0034204840d0822100c1308075014e00fc18a40a780fa01163e9815c807f00342018445088601d42068261082200fc006822f006500fe18f87a5007e01145314071a58253540af848e808b0034126801929c900fe006803f1cc61f4c109403f863e003412680a7003224d4102826d00e207940228157007e1f4c4ea8e6915b238d201fc101024204a412588d9007d029e3d28d1f01ad01c618f800d03a21df403881010242092c39080a70152006409440a98b6649ac35040a78e421c2447b88f911ce207448b94910e8a0662038c7d3155e01c401940678236019c052c31501f9028e02d87d70281024606c86030c12025a033c101081e044202dc05b0221018e047823480b71f5464140458f4a4f1432780da805f3f8c89b400980ce0114004802f003e2b1c3188ac513621c045694009803e06dc033802f00b61f4c04880a30c5e02946088009005218c432d8bab00c62fe2052c02f00b60d8c04840a3801a141c04ac60902c251348d340918c1206dc00f81c7033a469c8d9823902c1016e033802f0c1206dc00f83fd001a071c0ce91a702c20224b6e94e500b6021c05f40898422191c06d40458faa0112004c02f042200240bd87d305762f7a022c7d3184500be3e98c1a804f))) (q (ReplayFast.packedGroup 6 0x99c1dc4043801e00a400484350a6500fe3d287a3024a10d47734029801e0c54004802901ba0d8c0268a028053003c18a876d0011003e01f800f00520024a6a8063000d00a6007803f2c8610a431b400f8052196ca6a800f0f2500a6021831f07d200fc014823129ca17f2014c04306c6088c1f487a5075a109c0298693053e001c349861d0052098486b80bb002a14fc0ab4053a4d20194019800700a3180c01e4043807e002418b838f29aa194c0bd80110bca179c32c804306d6001c86b834b02c62dac1a69080808710d409292c102c615d201fc01900d600ee0048007000a08d201cc19d140500de00090810c3a1afa010c233023d0046317808f000d002e001800180860002001c003289a000c32e800b0022267c40640118cb213340bd80050022007c2b9848280231974001800b249e0ecc29c4003ad6e196432e83630006004400680b915d61b94286802080231974b5b80032bd200b4b9b844b00a5000e00c96b70cb219741b1863f002257a40428053006e10fc001403782fa5c7c7eb8d1f1d1900460068019006e00443724037877e19741b1803f1f4d0086019819f0fd606340d1803a801705f432c836300165134575805105ae0082005d44d2d6e19641b1800700163e843cb87492e7600e2005c36315d65c7c01b86e50a0205f4289842500320204a7296370d4a11ac005811e80cf00640be94e5023e0ec40bd405dac62199a02dc00907621e9400c80f480af59b48fa86268097084411f804e80870014126402b97ca3ea2001c33314e60214029815301f20514021802b031614ec4ef903700063e248d880e5028e03449a5404380a6054c76880f9028a00ac539818b01ca40dc00191b102120344988403980725d0a020d3150c7900ee0c2900a807344ac0c68193213900de0408267052a3f5c004974b051900d63e987cd018d009e0138174805b416480a802c801305ec004402d95ce43e2014c04120590026049807b001209940008eb90652280c934861d005d002604981c7005200041b1800f00aa05ac0048f8e8053071c132800100aa05ac1b1865b006645848af85a1211d00968a5874d22b9007e31c80190c7900561948693052e0aac0b640098c5e001c1c2808f0f2500169818009000a007c3188014803f007c0028201002a00140968909044605bc0db94e311c220bc159862f03f5002698180090c62001400ac0070fa6028a004c005001200a4317822305d6093c0218007002a1f4c10040158c12135c0fd84c1206900260029303001210a44848245049e00d40a08c7700ce31f2004c0050f86001c3eb873d001a029a002c00705e60ae400287e900421f4c3188049005a18bc2148009017600548188457036e412403994b92021005600286310572012400387e9005a002405d82f30042414c3e9862f08520ff48fa87df0cba4044828855500e600dc09f85b7016e413c1b1891d13be00540118025083500de00286310572012400387e9005a002405d82f30042414c317863f08520ff40db87d3040607c40f590310fbe40440aa865d20a2156c2ab931104120b0c2c08bdc804303ccaa180f70255002600286310c5e035400382f3000a18c4024842905720084004813f0fa60592010c6310c5e05243ef8add03760d8c12193e68013001c3f48631001204ac02b90f5036e07e2004c363000e1fa431880f30486443a002c0070fae001c179800900920ae400f800500420c0c0e382250492461c00d80da80430c9c214818707fa099cb9a83bb02ea00d411283bf070e056c22d97bd28fd007e3e98006800b012400487c108520ff415c8007030e007c0ba8387004200140dd92c7056a13840a182fc8043061c0ba8387061e1c9c0b9808d0d6600ec358821b0e2e027a002c1750742071c11280050266079a00fc0490852061c00483fd0572001c32397350b7e027c3c782570d6221540b980350aee191a004c0070fae012400382f30012191c2c287a5056e0eb43e084290572071c0bc8035000a020431a801f0bea08dc0ca86770605007e3e98187039e056c26085ec801301241d68429000e04340e387d3044a1f5c0c3803501ce2144c2a815a800f00e400380370012007c3ea83a10c5e016c025805d004207b2025c0390012001c3ea83a10c5e016c01b822300fa012c033c8e528d24bea018c19100610186129827280bb00246a9405b801237e2025c00916c100ee3c4870e804300240108e1b148a00dc1ab94d90c6231cc6e98a9b035d00e601080091c3500de2008009800e1f54004802100b90026025803b1c42012c01b800d000e0024000805b085a00e202dc03700120004025863118fe377c02d8d68807301f44fc8d688013012c5bc8007006e012c00f822300fa04fc31880290076186c13b8c7f1bbe083c66580390e6a01bc004836307d2446a025c0070c0200dc01d877700c2019c0258d5d005218c463c83651bb1012e0db8007003e00341fe92fb01f62384367882f020e239403e8631044653640ac804a80cf019c01b803b000e000408b86310c8e2d44a7283692e6a0022033c03b006e001c033800116da088c27b807c80cf007cc34881b104a235c49e807e80bb00ec0038e351c8e017466f86cb30d2548c97d405d800e391c01d8e3500ba1b2a030c01f09cd0176003801f0c021ddc64d80fb250200243688f252f9e) (q (ReplayFast.packedGroup 5 0x24006812b00ca023c00e400d801e000c1b1800500120064aae816b00465c6472782e923ea004c00f85250442415a004d6d500b900160028033002a003c1b18003007a180c82b91730e8e45e4128800901de01640238ec0801300540078363000a00cc01e86032132002c7e487cd00620112002c015001e0d8c001800b001a0044002812b001210bcb3691f50c4e120c0768017044201b40254017801e0d8c0019056802b006c0bd8033001e0064005885102fa0d8c0018017002a187407796b105460a7cb6182912a52498402080350a0a048c0d680570055007e03b801e802f003c033800f0032002c428817d0006005430e80170cb6177200bc0c30e9a090200ac00f003253940be8363002a196c08f83af15d50056001800f025621bc00c94e502fa015418c811e802705ac02a8e4f2e32000c002801304f60d2401282ad047d000e007865d001e01e4001802100121e940028017004e1a4c00a86c4804f14fc00f4017802e0084acf87928043003c03c801700061e4c0f780f11d720d1c349401d80a200ca00bc659001f08d40ce801d001e002c3d18005002e01240048021038e1f04485879304220d1c3498015053e00da010c0050042002200ec235003700140bd400f801e006c11a87a30501006e11a800f00271e8c00e400f833a08d400287a3038e020a005c00b0026003ca86803a801f002c00782110f4a036c014801a8027003c00980db04221e9407540138016071c00982bf02fa00e2009c0272bd2004a013c31f062e0022009c0130016071c060819d00c9004e007810502fa05ecb6e93c502660a04b7e95752f2e0dfc34680988017004c00596d50026003c0be802701b600a611c8070804f004c1b1800f00165a140bd8223278a54340ef806100be00bc003400b86c6004c007800b010e55e40bc8113020a0224575400b8016004c0be800f003253943a5808900c2019c016400b8026002cb10812a8017002c009c00f00320d8c009865d0cb200a4a6a831501b60184b598027065100be11587c5175d00a60078211047e3ae41949579004f058c017401380260d8c00c800f0256179c01380090422280c3b64027801e1e9418a862b065207cc06d401386c6003c32d94d501b6002402a8061063e01a40b5804f0776004c058400f8052009c0bd800f2dca05f400c94e50e96016a013c043007e013401f80430012003c01481c700f618dc18f817d004e1224278402780860024133800f249e071c03d803f004e0e8409190a12192186c10e404d81ce1f3c04e4043805205f4007876c807f00a400796cf02f500a6021800f0eb60024014803f0ed9010e014800f0086) (ReplayFast.packedGroup 0 0x2001c00783630032000c00580052926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36437 : (runProg 6 (evenMask 217) (s36437,get4 s36437 0) p36437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h15 h32 h64 h78 h79 h96 h106 h109 h111 h120 h122 h123 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36437 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z6885 u13 13),(R u1 Z12 1)⟩,⟨Z915,Z4416,Z7665,Z915⟩,⟨(R u32 Z1555 32),(R (R Z5149 u106 106) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2354,(R (R (R Z5764 u106 106) u109 109) u120 120),Z2354,Z2354⟩⟩,⟨⟨(R u65 Z206 65),Z3613,Z7047,(R u65 Z206 65)⟩,⟨Z1093,(R Z4660 u120 120),Z1093,Z1093⟩,⟨(R Z1762 u106 106),(R Z5290 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2579,Z5986,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z396 1),Z3799,Z7197,(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),(R (R Z4791 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1954,Z5463,Z1954,Z1954⟩,⟨(R u53 Z2755 53),Z6310,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4034 u78 78) u120 120),Z7411,(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1392 u123 123),(R Z4884 u78 78),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2081 u120 120),Z5580,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3010 57),Z6630,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R Z6921 u13 13),(R u65 Z31 65)⟩,⟨Z964,Z4509,Z7772,Z964⟩,⟨Z1571,Z5172,Z1571,Z1571⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5792 u109 109) u120 120),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩⟩,⟨⟨Z254,Z3649,Z7072,Z254⟩,⟨Z1117,Z4702,Z1117,Z1117⟩,⟨Z1815,(R Z5332 u109 109),Z1815,Z1815⟩,⟨Z2635,Z6069,Z2635,Z2635⟩⟩,⟨⟨Z456,Z3837,Z7260,Z456⟩,⟨(R u121 Z1276 121),(R Z4814 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1974,(R Z5499 u120 120),Z1974,Z1974⟩,⟨(R u53 Z2807 53),Z6382,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4186,Z7445,(R u15 Z711 15)⟩,⟨(R Z1470 u13 13),(R Z5063 u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2149,(R Z5672 u109 109),Z2149,Z2149⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6733,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3506,Z6947,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4566 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1614 32),(R Z5204 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2465,(R Z5827 u109 109),Z2465,Z2465⟩⟩,⟨⟨Z317,Z3713,Z7116,Z317⟩,⟨Z1146,(R Z4754 u78 78),Z1146,Z1146⟩,⟨(R u68 Z1853 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2701 124),(R Z6170 u13 13),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z517,Z3881,(R Z7302 u13 13),Z517⟩,⟨Z1317,(R Z4843 u78 78),Z1317,Z1317⟩,⟨(R u111 Z2012 111),Z5535,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u64 Z2864 64),Z6466,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u32 Z774 32),Z4286,Z7469,(R u32 Z774 32)⟩,⟨(R u32 Z1501 32),Z5090,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2219,(R Z5698 u120 120),Z2219,Z2219⟩,⟨(R u111 Z3257 111),(R Z6769 u13 13),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,Z7002,(R u68 Z164 68)⟩,⟨Z1044,(R Z4622 u109 109),Z1044,Z1044⟩,⟨(R u65 Z1692 65),Z5249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z5856,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z352 4),Z3741,(R Z7177 u13 13),(R u4 Z352 4)⟩,⟨Z1176,(R Z4773 u78 78),Z1176,Z1176⟩,⟨(R u117 Z1907 117),Z5417,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R Z6254 u13 13),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3996 u78 78),(R Z7358 u13 13),(R u4 Z566 4)⟩,⟨Z1363,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1363,Z1363⟩,⟨Z2051,Z5558,Z2051,Z2051⟩,⟨(R u57 Z2926 57),Z6545,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z871,Z4362,Z7595,Z871⟩,⟨Z1517,Z5113,Z1517,Z1517⟩,⟨(R u124 Z2276 124),(R Z5730 u109 109),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3327,Z6823,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,Z6895,(R u1 Z18 1)⟩,⟨Z922,(R Z4476 u106 106),Z7683,Z922⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5156 u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2358,(R Z5769 u106 106),Z2358,Z2358⟩⟩,⟨⟨(R u65 Z213 65),Z3618,(R Z7055 u13 13),(R u65 Z213 65)⟩,⟨Z1101,Z4670,Z1101,Z1101⟩,⟨Z1773,(R Z5299 u120 120),Z1773,Z1773⟩,⟨Z2585,Z5998,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z422 65),Z3805,Z7223,(R u65 Z422 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4795 u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1961,(R Z5471 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6322,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z666,(R Z4044 u78 78),Z7425,Z666⟩,⟨(R u32 Z1405 32),(R (R Z4890 u78 78) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u57 Z2089 57),(R Z5653 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),Z6666,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z6925 u13 13),Z35⟩,⟨Z969,(R Z4522 u109 109),Z7792,Z969⟩,⟨Z1592,Z5178,Z1592,Z1592⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5801,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩⟩,⟨⟨(R Z275 u78 78),Z3675,Z7076,(R Z275 u78 78)⟩,⟨Z1121,(R Z4715 u120 120),Z1121,Z1121⟩,⟨(R u4 Z1822 4),Z5338,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u123 123),Z6086,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z464,Z3854,Z7268,Z464⟩,⟨Z1282,(R (R Z4818 u78 78) u109 109),Z1282,Z1282⟩,⟨Z1984,Z5508,Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6409,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),(R Z4222 u109 109),Z7451,(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨Z1474,Z5067,Z1474,Z1474⟩,⟨Z2154,Z5678,Z2154,Z2154⟩,⟨(R u64 Z3170 64),Z6742,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,Z6971,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4576 u106 106) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1618 32),(R Z5218 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2471 64),(R Z5837 u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z330,Z3722,Z7133,Z330⟩,⟨Z1154,(R Z4759 u78 78),Z1154,Z1154⟩,⟨(R u68 Z1860 68),(R Z5392 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6193,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3885,(R Z7328 u13 13),(R Z544 u79 79)⟩,⟨Z1328,(R (R Z4849 u78 78) u106 106),Z1328,Z1328⟩,⟨(R u111 Z2020 111),Z5541,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u64 Z2877 64),Z6486,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4309,Z7477,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1505,Z5096,Z1505,Z1505⟩,⟨(R u111 Z2226 111),(R Z5704 u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z6775 u13 13),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3574,Z7010,(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R Z4632 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1703 65),Z5263,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z5865 u120 120),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z366 68),Z3775,(R Z7181 u13 13),(R u68 Z366 68)⟩,⟨Z1180,(R Z4777 u78 78),Z1180,Z1180⟩,⟨Z1924,(R Z5427 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R Z6262 u13 13),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4010 u78 78) u106 106),(R Z7366 u13 13),(R u68 Z581 68)⟩,⟨Z1368,(R Z4869 u78 78),Z1368,Z1368⟩,⟨Z2055,(R (R Z5562 u109 109) u120 120),Z2055,Z2055⟩,⟨(R u121 Z2939 121),Z6553,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z882,Z4380,Z7637,Z882⟩,⟨Z1531,(R Z5130 u109 109),Z1531,Z1531⟩,⟨(R Z2290 u106 106),(R Z5739 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3339,Z6835,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z6905,(R u65 Z23 65)⟩,⟨Z940,(R Z4482 u109 109),Z7743,Z940⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5161 u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2362,(R (R Z5775 u106 106) u120 120),Z2362,Z2362⟩⟩,⟨⟨Z225,Z3633,(R Z7059 u13 13),Z225⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨(R Z2607 u122 122),Z6014,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7239,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z4801 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1965,Z5480,Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6342,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z670,Z4122,Z7430,Z670⟩,⟨(R u124 Z1429 124),(R Z4896 u78 78),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u57 Z2102 57),Z5661,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z6715 u13 13),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z6934,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z4540 u120 120),Z7808,(R u4 Z978 4)⟩,⟨(R Z1601 u96 96),Z5186,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2435 111),Z5810,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3684,Z7085,(R Z280 u78 78)⟩,⟨Z1125,(R Z4720 u120 120),Z1125,Z1125⟩,⟨(R u4 Z1831 4),(R Z5355 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6129,Z2666,Z2666⟩⟩,⟨⟨(R Z490 u106 106),Z3873,(R Z7294 u13 13),(R Z490 u106 106)⟩,⟨Z1305,(R (R Z4822 u78 78) u120 120),Z1305,Z1305⟩,⟨(R Z1998 u47 47),Z5525,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),Z6422,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z758,Z4234,Z7456,Z758⟩,⟨Z1485,Z5074,Z1485,Z1485⟩,⟨Z2162,(R Z5685 u109 109),Z2162,Z2162⟩,⟨Z3183,Z6752,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3536,Z6976,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z4587 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5225 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2476 u47 47),(R Z5843 u120 120),(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z7141,(R u4 Z335 4)⟩,⟨Z1160,(R Z4763 u78 78),Z1160,Z1160⟩,⟨Z1871,(R Z5399 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6210,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3980 u78 78),(R Z7337 u13 13),(R u4 Z551 4)⟩,⟨(R Z1338 u122 122),(R (R Z4855 u78 78) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2030,(R Z5546 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6502,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4332 u106 106),Z7512,(R u1 Z817 1)⟩,⟨Z1509,Z5103,Z1509,Z1509⟩,⟨Z2242,(R Z5710 u106 106),Z2242,Z2242⟩,⟨(R u64 Z3278 64),Z6787,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3585,Z7018,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R Z4636 u109 109) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1724,(R Z5270 u106 106),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5954,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3782,(R Z7186 u13 13),(R u68 Z373 68)⟩,⟨Z1186,(R Z4782 u78 78),Z1186,Z1186⟩,⟨Z1942,Z5445,Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z6278 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4016 u78 78),(R Z7383 u13 13),(R u68 Z589 68)⟩,⟨Z1373,(R Z4875 u78 78),Z1373,Z1373⟩,⟨Z2060,Z5567,Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z6570,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z897,(R Z4392 u109 109),Z7646,Z897⟩,⟨(R (R Z1547 u78 78) u96 96),Z5136,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2320 u13 13),(R Z5749 u120 120),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z6911,(R u65 Z27 65)⟩,⟨Z950,Z4494,Z7755,Z950⟩,⟨(R u15 Z1567 15),(R Z5166 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2366,(R (R Z5784 u106 106) u120 120),Z2366,Z2366⟩⟩,⟨⟨Z248,Z3641,(R Z7064 u13 13),Z248⟩,⟨Z1113,Z4690,Z1113,Z1113⟩,⟨Z1803,Z5320,Z1803,Z1803⟩,⟨(R Z2611 u122 122),Z6053,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z446,Z3829,Z7251,Z446⟩,⟨(R u121 Z1268 121),(R Z4806 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1970,(R Z5490 u120 120),Z1970,Z1970⟩,⟨(R u117 Z2787 117),Z6362,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z676 u13 13),Z4162,Z7438,(R Z676 u13 13)⟩,⟨(R Z1441 u96 96),(R Z4903 u78 78),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2138,(R Z5665 u106 106),Z2138,Z2138⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6723,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,Z6939,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4556 u106 106),Z7838,(R u4 Z986 4)⟩,⟨(R Z1605 u79 79),Z5194,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R (R Z5819 u109 109) u120 120),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩⟩,⟨⟨(R u15 Z296 15),Z3692,Z7110,(R u15 Z296 15)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨(R u4 Z1837 4),Z5366,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u60 60),Z6146,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u15 Z499 15),Z3877,(R Z7298 u13 13),(R u15 Z499 15)⟩,⟨Z1313,(R (R Z4839 u78 78) u106 106),Z1313,Z1313⟩,⟨Z2007,Z5531,Z2007,Z2007⟩,⟨(R u117 Z2845 117),Z6454,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z762 15),Z4250,Z7462,(R u15 Z762 15)⟩,⟨Z1497,Z5081,Z1497,Z1497⟩,⟨(R Z2210 u47 47),Z5691,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6764 u13 13),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3543,Z6992,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z4608 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5231 u120 120),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u111 Z2485 111),(R Z5849 u120 120),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z7161,(R u4 Z345 4)⟩,⟨Z1165,(R Z4768 u78 78),Z1165,Z1165⟩,⟨(R u53 Z1888 53),(R Z5408 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R Z6238 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3988 u78 78),(R Z7349 u13 13),(R u4 Z560 4)⟩,⟨Z1346,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1346,Z1346⟩,⟨Z2038,(R Z5551 u109 109),Z2038,Z2038⟩,⟨(R u57 Z2918 57),Z6537,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4353 u120 120),Z7576,(R u65 Z845 65)⟩,⟨(R u32 Z1513 32),Z5108,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2266 u60 60),(R Z5721 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6819,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3593,(R Z7037 u13 13),(R u1 Z176 1)⟩,⟨Z1081,Z4654,Z1081,Z1081⟩,⟨Z1736,(R Z5281 u120 120),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5970,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z384,Z3787,Z7192,Z384⟩,⟨(R u32 Z1202 32),(R Z4787 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1949,Z5453,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6301,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4024 u78 78),(R Z7393 u13 13),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1384,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1384,Z1384⟩,⟨(R Z2077 u120 120),Z5572,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2953 57),Z6606,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z908,Z4403,Z7660,Z908⟩,⟨(R Z1551 u78 78),(R Z5144 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2350,(R (R Z5757 u106 106) u120 120),Z2350,Z2350⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3386,Z6886,(R u1 Z13 1)⟩,⟨Z916,Z4420,Z7669,Z916⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5150 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2355,(R (R Z5766 u106 106) u109 109),Z2355,Z2355⟩⟩,⟨⟨(R u65 Z207 65),Z3614,Z7048,(R u65 Z207 65)⟩,⟨Z1097,Z4666,Z1097,Z1097⟩,⟨(R Z1763 u106 106),(R Z5294 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2580,Z5989,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z415 65),Z3800,Z7198,(R u65 Z415 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4792 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1955,(R (R Z5465 u106 106) u109 109),Z1955,Z1955⟩,⟨(R u53 Z2756 53),Z6314,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z663,(R (R Z4035 u78 78) u120 120),Z7414,Z663⟩,⟨(R Z1393 u123 123),(R (R Z4885 u78 78) u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2082 u120 120),(R Z5582 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3011 57),Z6638,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z6922 u13 13),(R u65 Z32 65)⟩,⟨Z966,Z4510,Z7778,Z966⟩,⟨(R u15 Z1572 15),(R Z5174 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5794 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩⟩,⟨⟨Z258,Z3651,Z7073,Z258⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z1816,Z5333,Z1816,Z1816⟩,⟨Z2639,Z6070,Z2639,Z2639⟩⟩,⟨⟨Z459,Z3839,Z7261,Z459⟩,⟨(R u121 Z1277 121),(R Z4815 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z6386,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4190,Z7447,(R u15 Z713 15)⟩,⟨(R Z1471 u13 13),Z5064,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2150,Z5673,Z2150,Z2150⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6736,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3524,Z6953,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4570 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5208,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2466 64),(R (R Z5828 u109 109) u120 120),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z323,Z3718,Z7128,Z323⟩,⟨Z1150,(R Z4756 u78 78),Z1150,Z1150⟩,⟨(R u68 Z1854 68),(R Z5381 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2706 124),Z6174,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z540 u79 79),Z3882,(R Z7303 u13 13),(R Z540 u79 79)⟩,⟨Z1319,(R (R Z4845 u78 78) u120 120),Z1319,Z1319⟩,⟨Z2013,Z5536,Z2013,Z2013⟩,⟨Z2865,Z6470,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4298 u120 120),Z7470,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),(R Z5092 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2220 111),Z5700,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6770 u13 13),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3568,Z7003,(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z4624 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1694 65),(R Z5254 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z5859 u120 120),Z2495,Z2495⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R Z7178 u13 13),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z4774 u78 78) u106 106),Z1177,Z1177⟩,⟨(R u117 Z1909 117),(R Z5423 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),(R Z6256 u13 13),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4004 u78 78),(R Z7363 u13 13),(R u68 Z574 68)⟩,⟨Z1364,(R (R Z4866 u78 78) u106 106),Z1364,Z1364⟩,⟨Z2052,(R Z5559 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6546,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z873,Z4364,Z7601,Z873⟩,⟨Z1518,Z5114,Z1518,Z1518⟩,⟨(R u124 Z2278 124),(R Z5734 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,Z6824,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z6897,(R u65 Z20 65)⟩,⟨Z926,Z4477,Z7691,Z926⟩,⟨(R u32 Z1560 32),(R Z5157 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2359,(R (R Z5770 u106 106) u120 120),Z2359,Z2359⟩⟩,⟨⟨(R u65 Z214 65),Z3619,(R Z7056 u13 13),(R u65 Z214 65)⟩,⟨Z1102,Z4671,Z1102,Z1102⟩,⟨Z1779,(R Z5303 u120 120),Z1779,Z1779⟩,⟨Z2598,Z6002,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z424 65),Z3806,Z7229,(R u65 Z424 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4797 u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1962,(R Z5472 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2760 53),Z6326,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z667,(R Z4046 u78 78),Z7427,Z667⟩,⟨(R u32 Z1406 32),(R Z4892 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 Z2091 57),Z5654,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3015 57),Z6674,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3464,(R Z6926 u13 13),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z4524 u109 109),Z7797,Z970⟩,⟨Z1594,(R Z5179 u120 120),Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),Z5802,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R Z276 u78 78),Z3677,Z7077,(R Z276 u78 78)⟩,⟨Z1122,(R Z4716 u120 120),Z1122,Z1122⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u123 123),(R Z6106 u13 13),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z466,Z3861,Z7274,Z466⟩,⟨Z1288,(R Z4819 u78 78),Z1288,Z1288⟩,⟨Z1987,(R Z5522 u106 106),Z1987,Z1987⟩,⟨(R u53 Z2818 53),Z6410,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),Z4226,Z7453,(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨Z1475,(R Z5069 u120 120),Z1475,Z1475⟩,⟨Z2157,Z5679,Z2157,Z2157⟩,⟨(R u64 Z3171 64),Z6744,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,Z6973,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4584 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5220,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2472,(R Z5839 u120 120),Z2472,Z2472⟩⟩,⟨⟨(R Z332 u79 79),Z3724,Z7135,(R Z332 u79 79)⟩,⟨Z1155,(R (R Z4760 u78 78) u109 109),Z1155,Z1155⟩,⟨(R u68 Z1862 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6194,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3886,(R Z7333 u13 13),(R Z545 u79 79)⟩,⟨Z1331,(R Z4850 u78 78),Z1331,Z1331⟩,⟨(R u111 Z2021 111),(R Z5542 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2878,Z6493,Z2878,Z2878⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4310,Z7479,(R (R Z809 u79 79) u96 96)⟩,⟨Z1506,(R Z5098 u120 120),Z1506,Z1506⟩,⟨(R u111 Z2228 111),Z5707,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u64 Z3272 64),Z6781,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3575,Z7012,(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R (R Z4633 u109 109) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1706,(R Z5264 u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5868,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3776,(R Z7182 u13 13),(R u68 Z367 68)⟩,⟨Z1181,(R Z4778 u78 78),Z1181,Z1181⟩,⟨Z1935,Z5429,Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R Z6270 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4011 u78 78) u106 106),(R Z7371 u13 13),(R u68 Z583 68)⟩,⟨Z1369,(R Z4871 u78 78),Z1369,Z1369⟩,⟨Z2056,(R Z5564 u109 109),Z2056,Z2056⟩,⟨(R u121 Z2940 121),Z6554,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z885,(R Z4384 u106 106),Z7639,Z885⟩,⟨Z1533,Z5131,Z1533,Z1533⟩,⟨(R Z2316 u47 47),Z5745,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3341,Z6840,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,Z6906,(R u65 Z24 65)⟩,⟨Z941,(R Z4484 u109 109),Z7744,Z941⟩,⟨Z1564,Z5163,Z1564,Z1564⟩,⟨Z2363,(R Z5778 u106 106),Z2363,Z2363⟩⟩,⟨⟨Z228,Z3635,(R Z7060 u13 13),Z228⟩,⟨Z1107,(R Z4678 u120 120),Z1107,Z1107⟩,⟨Z1789,Z5313,Z1789,Z1789⟩,⟨(R Z2608 u122 122),Z6022,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3826,Z7243,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4802 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1966,(R Z5481 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6350,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z671,Z4124,Z7432,Z671⟩,⟨(R u124 Z1430 124),(R Z4897 u78 78),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 Z2123 121),Z5662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6716,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z6935,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4546,Z7819,(R u4 Z980 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5188 u120 120),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u111 Z2444 111),(R Z5812 u120 120),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z281,Z3689,Z7087,Z281⟩,⟨Z1126,Z4729,Z1126,Z1126⟩,⟨(R u4 Z1833 4),(R Z5359 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6130,Z2667,Z2667⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3874,(R Z7295 u13 13),(R (R Z491 u78 78) u106 106)⟩,⟨Z1308,(R Z4824 u78 78),Z1308,Z1308⟩,⟨(R Z2001 u47 47),Z5527,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z6426,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4238 u120 120),Z7457,(R u15 Z759 15)⟩,⟨Z1487,Z5076,Z1487,Z1487⟩,⟨Z2189,(R Z5686 u109 109),Z2189,Z2189⟩,⟨Z3204,Z6755,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,Z6977,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4590 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u32 Z1623 32),(R Z5227 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2481 111),Z5845,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3729,Z7146,(R u4 Z339 4)⟩,⟨Z1161,(R (R Z4764 u78 78) u120 120),Z1161,Z1161⟩,⟨(R u53 Z1874 53),Z5401,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R Z6233 u13 13),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3982 u78 78),(R Z7339 u13 13),(R u4 Z554 4)⟩,⟨(R Z1339 u122 122),(R Z4857 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2032,(R (R Z5547 u106 106) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2915 57),Z6510,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4338 u109 109),Z7541,(R u1 Z825 1)⟩,⟨Z1510,Z5104,Z1510,Z1510⟩,⟨Z2243,(R (R Z5713 u106 106) u120 120),Z2243,Z2243⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6789,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3586,Z7023,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R Z4644 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1729,(R (R Z5273 u106 106) u120 120),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5958,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3783,Z7189,(R u68 Z377 68)⟩,⟨(R u32 Z1191 32),(R Z4783 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1943,(R Z5446 u109 109),Z1943,Z1943⟩,⟨(R u117 Z2748 117),(R Z6280 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4018 u78 78) u109 109),(R Z7384 u13 13),(R u68 Z590 68)⟩,⟨Z1375,(R (R Z4876 u78 78) u109 109),Z1375,Z1375⟩,⟨Z2065,(R Z5568 u120 120),Z2065,Z2065⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6578,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z899,Z4394,Z7648,Z899⟩,⟨(R Z1548 u96 96),Z5137,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2321 u13 13) u47 47),Z5752,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,Z6913,(R u65 Z28 65)⟩,⟨Z956,(R Z4498 u120 120),Z7759,Z956⟩,⟨Z1568,(R (R Z5168 u109 109) u120 120),Z1568,Z1568⟩,⟨Z2367,(R (R Z5785 u106 106) u120 120),Z2367,Z2367⟩⟩,⟨⟨Z249,Z3642,Z7068,Z249⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1808,(R Z5323 u120 120),Z1808,Z1808⟩,⟨Z2613,Z6054,Z2613,Z2613⟩⟩,⟨⟨Z447,Z3830,Z7253,Z447⟩,⟨(R u121 Z1270 121),(R (R Z4809 u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1971,Z5492,Z1971,Z1971⟩,⟨(R u117 Z2788 117),Z6370,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z677 u13 13),(R Z4174 u120 120),Z7439,(R Z677 u13 13)⟩,⟨Z1447,Z5057,Z1447,Z1447⟩,⟨Z2140,(R (R Z5668 u106 106) u120 120),Z2140,Z2140⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3500,Z6940,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4560 u106 106) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1611 32),Z5196,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z5821 u109 109),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u15 Z301 15),Z3696,Z7112,(R u15 Z301 15)⟩,⟨Z1134,(R Z4751 u78 78),Z1134,Z1134⟩,⟨(R u4 Z1838 4),(R Z5369 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u60 60),Z6150,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u15 Z500 15),Z3878,(R Z7299 u13 13),(R u15 Z500 15)⟩,⟨Z1314,(R Z4840 u78 78),Z1314,Z1314⟩,⟨(R u111 Z2008 111),(R Z5532 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2846 117),Z6456,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4258,Z7463,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1498,(R Z5084 u120 120),Z1498,Z1498⟩,⟨(R Z2212 u47 47),Z5692,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3208 u128 128),(R Z6766 u13 13),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,Z6995,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4613,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u32 Z1627 32),Z5233,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 Z2487 111),Z5852,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3737,Z7168,(R u4 Z346 4)⟩,⟨Z1166,(R Z4769 u78 78),Z1166,Z1166⟩,⟨(R u53 Z1891 53),Z5411,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R Z6244 u13 13),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3990 u78 78),(R Z7353 u13 13),(R u4 Z561 4)⟩,⟨Z1347,(R (R Z4861 u78 78) u106 106),Z1347,Z1347⟩,⟨Z2040,Z5553,Z2040,Z2040⟩,⟨(R u57 Z2920 57),Z6538,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4354 u120 120),Z7584,(R u65 Z851 65)⟩,⟨(R u32 Z1514 32),Z5109,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2267 u60 60),Z5723,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,Z6820,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3594,Z7038,(R u1 Z181 1)⟩,⟨Z1082,Z4656,Z1082,Z1082⟩,⟨Z1744,Z5283,Z1744,Z1744⟩,⟨Z2560,Z5974,Z2560,Z2560⟩⟩,⟨⟨Z387,Z3789,Z7193,Z387⟩,⟨Z1205,(R Z4788 u78 78),Z1205,Z1205⟩,⟨Z1950,Z5455,Z1950,Z1950⟩,⟨(R u117 Z2752 117),Z6302,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4028 u78 78),Z7398,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1389 u123 123),(R (R Z4881 u78 78) u109 109),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2078,(R Z5573 u120 120),Z2078,Z2078⟩,⟨(R u57 Z2954 57),Z6610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z911,(R Z4406 u120 120),Z7661,Z911⟩,⟨(R (R Z1552 u78 78) u96 96),Z5146,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2351,(R Z5759 u106 106),Z2351,Z2351⟩,⟨Z3375,Z6872,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,Z6889,(R u1 Z15 1)⟩,⟨Z917,Z4470,Z7674,Z917⟩,⟨(R u32 Z1557 32),(R Z5151 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2356,(R (R Z5767 u106 106) u109 109),Z2356,Z2356⟩⟩,⟨⟨(R u65 Z208 65),Z3615,Z7049,(R u65 Z208 65)⟩,⟨Z1098,Z4668,Z1098,Z1098⟩,⟨(R Z1764 u106 106),Z5296,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z5990,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7200,(R u65 Z418 65)⟩,⟨(R Z1231 u120 120),(R Z4793 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1957,(R Z5466 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z6316,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z664,(R (R Z4036 u78 78) u120 120),Z7423,Z664⟩,⟨Z1394,(R Z4887 u78 78),Z1394,Z1394⟩,⟨Z2083,(R Z5583 u120 120),Z2083,Z2083⟩,⟨(R u57 Z3012 57),Z6654,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3458,(R Z6923 u13 13),(R u65 Z33 65)⟩,⟨Z967,Z4511,Z7783,Z967⟩,⟨(R u15 Z1573 15),Z5176,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5798 u120 120),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩⟩,⟨⟨Z264,Z3671,Z7074,Z264⟩,⟨Z1119,(R Z4713 u120 120),Z1119,Z1119⟩,⟨Z1817,Z5335,Z1817,Z1817⟩,⟨Z2645,Z6075,Z2645,Z2645⟩⟩,⟨⟨Z461,Z3840,Z7263,Z461⟩,⟨(R u121 Z1279 121),(R (R Z4816 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1976,(R Z5504 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2809 53),Z6394,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z722 15),Z4198,Z7448,(R u15 Z722 15)⟩,⟨(R Z1472 u13 13),(R Z5065 u109 109),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2151,Z5675,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6738,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,Z6964,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4573 u106 106) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5214 u109 109),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2468 64),(R (R Z5833 u109 109) u120 120),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z328 u79 79),Z3719,Z7129,(R Z328 u79 79)⟩,⟨Z1151,(R Z4757 u78 78),Z1151,Z1151⟩,⟨(R u68 Z1857 68),(R Z5382 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2707 124),Z6185,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z541 u79 79),Z3883,(R Z7305 u13 13),(R Z541 u79 79)⟩,⟨Z1325,(R Z4847 u78 78),Z1325,Z1325⟩,⟨(R u111 Z2014 111),(R Z5538 u120 120),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u64 Z2867 64),Z6474,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4300 u120 120),Z7474,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1503 32),(R Z5094 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2222 111),Z5701,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3266 64),(R Z6773 u13 13),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3570,Z7004,(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z4626 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1698 65),Z5257,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z5862,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z361 68),Z3758,(R Z7179 u13 13),(R u68 Z361 68)⟩,⟨Z1178,(R Z4775 u78 78),Z1178,Z1178⟩,⟨(R u117 Z1913 117),Z5424,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),(R Z6258 u13 13),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4006 u78 78),(R Z7364 u13 13),(R u68 Z577 68)⟩,⟨Z1366,(R (R Z4867 u78 78) u106 106),Z1366,Z1366⟩,⟨Z2053,(R Z5560 u109 109),Z2053,Z2053⟩,⟨(R u57 Z2928 57),Z6549,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z877,Z4376,Z7633,Z877⟩,⟨Z1519,(R Z5128 u106 106),Z1519,Z1519⟩,⟨(R u124 Z2285 124),Z5736,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3333,Z6825,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z6901 u13 13),(R u65 Z21 65)⟩,⟨Z935,Z4478,Z7701,Z935⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5158,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2360,(R Z5772 u106 106),Z2360,Z2360⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R Z7057 u13 13),(R u65 Z218 65)⟩,⟨Z1103,Z4672,Z1103,Z1103⟩,⟨Z1782,(R Z5308 u120 120),Z1782,Z1782⟩,⟨Z2599,Z6006,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z427 65),Z3808,Z7230,(R u65 Z427 65)⟩,⟨Z1235,(R Z4798 u78 78),Z1235,Z1235⟩,⟨Z1963,(R Z5477 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6330,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z668,(R Z4047 u78 78),Z7428,Z668⟩,⟨(R Z1418 u60 60),(R Z4893 u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 Z2093 57),(R Z5655 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 Z3098 124),Z6694,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3465,(R Z6928 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4530,Z7799,(R u4 Z973 4)⟩,⟨Z1597,Z5181,Z1597,Z1597⟩,⟨(R u111 Z2432 111),(R Z5803 u120 120),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z277,Z3682,Z7078,Z277⟩,⟨Z1123,(R Z4718 u120 120),Z1123,Z1123⟩,⟨(R u4 Z1827 4),Z5352,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2663 u123 123),Z6110,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z487 u78 78),Z3866,Z7279,(R Z487 u78 78)⟩,⟨Z1296,(R Z4820 u78 78),Z1296,Z1296⟩,⟨Z1990,Z5523,Z1990,Z1990⟩,⟨(R u53 Z2819 53),Z6414,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4228,Z7454,(R (R u15 Z730 15) u47 47)⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨Z2159,(R Z5680 u109 109),Z2159,Z2159⟩,⟨(R u64 Z3172 64),(R Z6748 u13 13),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3533,Z6974,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z4585 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1620 32),Z5223,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2473 64),Z5841,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3725,Z7137,(R Z333 u79 79)⟩,⟨Z1157,(R Z4761 u78 78),Z1157,Z1157⟩,⟨(R u68 Z1863 68),(R Z5395 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6202,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z546,Z3890,(R Z7334 u13 13),Z546⟩,⟨(R Z1336 u122 122),(R (R Z4851 u78 78) u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2023 111),(R (R Z5543 u106 106) u109 109),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u64 Z2879 64),Z6494,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4311,Z7484,(R (R Z810 u78 78) u96 96)⟩,⟨Z1507,Z5100,Z1507,Z1507⟩,⟨(R u111 Z2233 111),(R Z5708 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6783,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3577,Z7016,(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),(R (R Z4634 u109 109) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3778,(R Z7183 u13 13),(R u68 Z371 68)⟩,⟨Z1182,(R Z4779 u78 78),Z1182,Z1182⟩,⟨Z1937,Z5430,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6272 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4012 u78 78) u106 106),(R Z7373 u13 13),(R u68 Z586 68)⟩,⟨Z1370,(R (R Z4872 u78 78) u120 120),Z1370,Z1370⟩,⟨Z2057,(R Z5565 u109 109),Z2057,Z2057⟩,⟨(R u121 Z2942 121),Z6561,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z887,Z4388,Z7643,Z887⟩,⟨Z1535,Z5132,Z1535,Z1535⟩,⟨(R (R Z2318 u13 13) u47 47),Z5746,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨Z3351,Z6844,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z6907,(R u65 Z25 65)⟩,⟨Z942,Z4486,Z7750,Z942⟩,⟨(R u15 Z1565 15),Z5164,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2364,(R Z5781 u106 106),Z2364,Z2364⟩⟩,⟨⟨Z237,Z3637,(R Z7062 u13 13),Z237⟩,⟨Z1108,(R Z4680 u120 120),Z1108,Z1108⟩,⟨Z1790,(R Z5317 u106 106),Z1790,Z1790⟩,⟨Z2609,(R Z6038 u13 13),Z2609,Z2609⟩⟩,⟨⟨Z436,Z3827,Z7244,Z436⟩,⟨Z1256,(R (R Z4803 u78 78) u106 106),Z1256,Z1256⟩,⟨Z1968,(R (R Z5484 u109 109) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z6354,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z672,Z4134,Z7434,Z672⟩,⟨(R u124 Z1435 124),(R (R Z4899 u78 78) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 Z2125 121),(R Z5663 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6719,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3493,Z6936,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4548,Z7821,(R u4 Z982 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5189 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5813 u120 120),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩⟩,⟨⟨(R u15 Z289 15),Z3690,Z7108,(R u15 Z289 15)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨(R u4 Z1834 4),Z5362,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6134,Z2678,Z2678⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3875,(R Z7296 u13 13),(R (R Z492 u78 78) u106 106)⟩,⟨Z1310,(R Z4825 u78 78),Z1310,Z1310⟩,⟨(R Z2003 u47 47),(R Z5528 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2843 117),Z6450,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4240 u120 120),Z7459,(R u15 Z760 15)⟩,⟨Z1495,Z5077,Z1495,Z1495⟩,⟨Z2191,Z5687,Z2191,Z2191⟩,⟨(R (R Z3205 u122 122) u128 128),Z6758,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3539,Z6978,(R u4 Z157 4)⟩,⟨Z1023,(R Z4592 u109 109),Z1023,Z1023⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5228,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 Z2482 111),Z5846,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3732,Z7158,(R u4 Z340 4)⟩,⟨Z1163,(R Z4766 u78 78),Z1163,Z1163⟩,⟨(R u53 Z1879 53),Z5402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R Z6234 u13 13),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3984 u78 78),(R Z7341 u13 13),(R u4 Z555 4)⟩,⟨(R Z1340 u122 122),(R Z4858 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2033,(R Z5549 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z6518,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4342,Z7542,(R u65 Z840 65)⟩,⟨(R u32 Z1511 32),(R Z5105 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2244,(R Z5715 u106 106),Z2244,Z2244⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6796,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3589,Z7027,(R u68 Z174 68)⟩,⟨Z1076,Z4650,Z1076,Z1076⟩,⟨Z1734,(R Z5276 u106 106),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5962,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3784,Z7190,(R u68 Z378 68)⟩,⟨(R u32 Z1197 32),(R Z4784 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1945,(R Z5450 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2749 117),Z6294,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4020 u78 78) u109 109),(R Z7386 u13 13),(R u68 Z592 68)⟩,⟨Z1378,(R (R Z4877 u78 78) u109 109),Z1378,Z1378⟩,⟨Z2067,Z5570,Z2067,Z2067⟩,⟨(R u57 Z2951 57),Z6582,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z901,Z4396,Z7655,Z901⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5138 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2348,(R (R Z5753 u106 106) u109 109),Z2348,Z2348⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R Z6917 u13 13),(R u65 Z29 65)⟩,⟨Z958,(R Z4500 u120 120),Z7764,Z958⟩,⟨(R u15 Z1569 15),(R Z5170 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2368,(R Z5788 u106 106),Z2368,Z2368⟩⟩,⟨⟨Z250,Z3644,Z7070,Z250⟩,⟨Z1115,(R Z4694 u120 120),Z1115,Z1115⟩,⟨Z1813,Z5328,Z1813,Z1813⟩,⟨Z2623,Z6061,Z2623,Z2623⟩⟩,⟨⟨Z452,Z3833,Z7257,Z452⟩,⟨(R u121 Z1271 121),(R Z4811 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1972,Z5493,Z1972,Z1972⟩,⟨(R u117 Z2789 117),Z6374,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z678,(R Z4176 u120 120),Z7440,Z678⟩,⟨Z1458,Z5059,Z1458,Z1458⟩,⟨Z2145,(R Z5670 u106 106),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6727,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3501,Z6942,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4562 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 Z1612 32),(R Z5200 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R Z5822 u109 109),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩⟩,⟨⟨Z304,Z3707,Z7113,Z304⟩,⟨Z1135,(R Z4752 u78 78),Z1135,Z1135⟩,⟨(R u68 Z1848 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2694 124),Z6154,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u15 Z506 15),Z3879,(R Z7300 u13 13),(R u15 Z506 15)⟩,⟨Z1315,(R (R Z4841 u78 78) u109 109),Z1315,Z1315⟩,⟨Z2010,Z5533,Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z6458,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4270,Z7464,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1499,Z5086,Z1499,Z1499⟩,⟨(R Z2215 u47 47),(R Z5694 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3211,(R Z6767 u13 13),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3555,Z6997,(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z4615,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u1 Z1663 1),Z5234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2489 111),(R Z5853 u120 120),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3738,(R Z7173 u13 13),(R u4 Z347 4)⟩,⟨Z1169,(R Z4770 u78 78),Z1169,Z1169⟩,⟨(R u117 Z1900 117),(R Z5413 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R Z6246 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3992 u78 78),(R Z7356 u13 13),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z4862 u78 78) u106 106),Z1349,Z1349⟩,⟨Z2044,(R Z5555 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z6541,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z859,(R Z4355 u120 120),Z7591,Z859⟩,⟨(R u32 Z1515 32),Z5110,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2268 u60 60),(R Z5725 u109 109),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3595,Z7041,(R u1 Z187 1)⟩,⟨Z1084,(R Z4657 u120 120),Z1084,Z1084⟩,⟨(R Z1760 u106 106),(R Z5285 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2573,Z5978,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z389 1),Z3793,Z7195,(R u1 Z389 1)⟩,⟨Z1209,(R (R Z4789 u78 78) u106 106),Z1209,Z1209⟩,⟨Z1951,(R Z5460 u120 120),Z1951,Z1951⟩,⟨Z2753,Z6306,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4032 u78 78),Z7399,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1390 u123 123),(R (R Z4882 u78 78) u109 109),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2079 u120 120),(R Z5577 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2955 57),Z6614,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z913,(R Z4408 u120 120),Z7662,Z913⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨Z2352,(R Z5760 u106 106),Z2352,Z2352⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3413,Z6892,(R u1 Z17 1)⟩,⟨Z918,(R Z4474 u106 106),Z7678,Z918⟩,⟨(R u32 Z1558 32),(R (R Z5153 u106 106) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2357,(R Z5768 u106 106),Z2357,Z2357⟩⟩,⟨⟨(R u65 Z212 65),Z3616,(R Z7053 u13 13),(R u65 Z212 65)⟩,⟨Z1100,Z4669,Z1100,Z1100⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨Z2582,Z5994,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7215,(R u65 Z421 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4794 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1959,(R (R Z5469 u106 106) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z6318,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z665,(R Z4042 u78 78),Z7424,Z665⟩,⟨(R u32 Z1395 32),(R Z4888 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 Z2086 57),Z5586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),Z6658,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R Z6924 u13 13),(R u65 Z34 65)⟩,⟨Z968,(R Z4514 u106 106),Z7787,Z968⟩,⟨Z1590,Z5177,Z1590,Z1590⟩,⟨(R (R Z2398 u78 78) u109 109),Z5800,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩⟩,⟨⟨Z270,Z3674,Z7075,Z270⟩,⟨Z1120,(R Z4714 u120 120),Z1120,Z1120⟩,⟨Z1818,(R Z5336 u120 120),Z1818,Z1818⟩,⟨Z2649,Z6078,Z2649,Z2649⟩⟩,⟨⟨Z462,Z3841,Z7266,Z462⟩,⟨(R u121 Z1280 121),(R Z4817 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1977,(R Z5505 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6402,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),Z4206,Z7449,(R u15 (R Z726 u13 13) 15)⟩,⟨(R Z1473 u13 13),Z5066,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2152,(R Z5676 u120 120),Z2152,Z2152⟩,⟨Z3158,Z6739,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3528,Z6967,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4574 u106 106) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1617 32),Z5215,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2470 64),(R (R Z5834 u109 109) u120 120),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z329 u79 79),Z3721,Z7132,(R Z329 u79 79)⟩,⟨Z1153,(R (R Z4758 u78 78) u106 106),Z1153,Z1153⟩,⟨(R u68 Z1859 68),(R Z5390 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u120 120),Z6186,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z543,Z3884,(R Z7316 u13 13),Z543⟩,⟨Z1326,(R Z4848 u78 78),Z1326,Z1326⟩,⟨(R u111 Z2018 111),Z5540,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u64 Z2876 64),Z6478,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4306,Z7475,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1504 32),Z5095,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2224,(R Z5703 u120 120),Z2224,Z2224⟩,⟨(R u64 Z3267 64),(R Z6774 u13 13),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3572,Z7005,(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R Z4630 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1700 65),(R Z5260 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u128 128),(R Z5864 u120 120),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3763,(R Z7180 u13 13),(R u68 Z365 68)⟩,⟨Z1179,(R (R Z4776 u78 78) u109 109),Z1179,Z1179⟩,⟨(R Z1919 u109 109),Z5425,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2740 117),(R Z6260 u13 13),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4008 u78 78),(R Z7365 u13 13),(R u68 Z580 68)⟩,⟨Z1367,(R (R Z4868 u78 78) u109 109),Z1367,Z1367⟩,⟨Z2054,(R Z5561 u109 109),Z2054,Z2054⟩,⟨(R u57 Z2929 57),Z6550,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z879,Z4378,Z7634,Z879⟩,⟨Z1520,Z5129,Z1520,Z1520⟩,⟨(R u124 Z2287 124),Z5737,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3337,Z6827,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z6902,(R u65 Z22 65)⟩,⟨Z938,Z4480,Z7737,Z938⟩,⟨(R u32 Z1562 32),Z5159,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2361,(R Z5773 u106 106),Z2361,Z2361⟩⟩,⟨⟨(R u65 Z219 65),Z3632,(R Z7058 u13 13),(R u65 Z219 65)⟩,⟨Z1104,Z4674,Z1104,Z1104⟩,⟨Z1787,(R Z5309 u120 120),Z1787,Z1787⟩,⟨Z2602,Z6010,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7234,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4799 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1964,Z5479,Z1964,Z1964⟩,⟨(R u53 Z2762 53),Z6334,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z669,(R Z4048 u78 78),Z7429,Z669⟩,⟨(R u124 Z1424 124),(R (R Z4894 u78 78) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u57 Z2095 57),(R Z5659 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6713,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3467,(R Z6930 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R Z4538 u120 120),Z7806,(R u4 Z976 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5182,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 Z2433 111),(R Z5807 u120 120),(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3683,Z7080,(R Z279 u78 78)⟩,⟨Z1124,(R Z4719 u120 120),Z1124,Z1124⟩,⟨(R u4 Z1828 4),Z5354,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2665 u123 123),Z6122,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3868,(R Z7293 u13 13),(R (R Z488 u78 78) u106 106)⟩,⟨Z1302,(R Z4821 u78 78),Z1302,Z1302⟩,⟨Z1996,(R Z5524 u109 109),Z1996,Z1996⟩,⟨(R u53 Z2820 53),Z6418,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),Z4230,Z7455,(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨Z1479,Z5072,Z1479,Z1479⟩,⟨Z2161,(R (R Z5683 u109 109) u120 120),Z2161,Z2161⟩,⟨(R u64 Z3174 64),Z6749,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3534,Z6975,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4586 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5224,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2474 64),Z5842,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z334,Z3726,Z7140,Z334⟩,⟨Z1158,(R Z4762 u78 78),Z1158,Z1158⟩,⟨(R u68 Z1864 68),(R Z5396 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6206,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3891,(R Z7335 u13 13),(R u4 Z548 4)⟩,⟨(R Z1337 u122 122),(R Z4852 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2026,(R Z5544 u106 106),Z2026,Z2026⟩,⟨Z2882,Z6498,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z814 1),(R Z4330 u106 106),Z7502,(R u1 Z814 1)⟩,⟨Z1508,Z5101,Z1508,Z1508⟩,⟨(R Z2239 u123 123),(R (R Z5709 u106 106) u109 109),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6784,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3579,Z7017,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R (R Z4635 u109 109) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1718,(R (R Z5269 u106 106) u109 109),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5914,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3780,(R Z7184 u13 13),(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),(R (R Z4780 u78 78) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1939,(R Z5444 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R Z6274 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4014 u78 78),(R Z7379 u13 13),(R u68 Z587 68)⟩,⟨Z1372,(R Z4874 u78 78),Z1372,Z1372⟩,⟨Z2058,Z5566,Z2058,Z2058⟩,⟨(R u121 Z2943 121),Z6562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z888,(R Z4390 u109 109),Z7644,Z888⟩,⟨Z1544,(R Z5134 u120 120),Z1544,Z1544⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z5748 u120 120),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨Z3352,Z6852,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,Z6910,(R u65 Z26 65)⟩,⟨Z943,Z4490,Z7754,Z943⟩,⟨Z1566,(R Z5165 u109 109),Z1566,Z1566⟩,⟨Z2365,(R Z5782 u106 106),Z2365,Z2365⟩⟩,⟨⟨Z243,Z3639,(R Z7063 u13 13),Z243⟩,⟨Z1110,Z4686,Z1110,Z1110⟩,⟨Z1802,(R Z5319 u109 109),Z1802,Z1802⟩,⟨(R Z2610 u122 122),Z6042,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z440,Z3828,Z7248,Z440⟩,⟨(R u121 Z1265 121),(R (R Z4805 u78 78) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1969,(R Z5486 u109 109),Z1969,Z1969⟩,⟨(R u117 Z2786 117),Z6361,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z675 u13 13),(R Z4158 u109 109),Z7435,(R Z675 u13 13)⟩,⟨(R u124 Z1436 124),(R (R Z4900 u78 78) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5664 u106 106) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6722,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3495,Z6937,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z4554 u106 106),Z7833,(R u4 Z984 4)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5192,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z5816,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩⟩,⟨⟨(R u15 Z290 15),Z3691,Z7109,(R u15 Z290 15)⟩,⟨Z1128,Z4731,Z1128,Z1128⟩,⟨(R u4 Z1836 4),(R Z5365 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2690 u60 60),Z6138,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z493,Z3876,(R Z7297 u13 13),Z493⟩,⟨Z1311,(R Z4838 u78 78),Z1311,Z1311⟩,⟨(R u111 Z2005 111),Z5530,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2844 117),Z6453,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4246,Z7461,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1496,(R Z5080 u109 109),Z1496,Z1496⟩,⟨Z2198,(R Z5689 u120 120),Z2198,Z2198⟩,⟨(R (R Z3206 u122 122) u128 128),Z6760,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,Z6983,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4606 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5229,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u111 Z2484 111),(R Z5848 u120 120),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u4 Z341 4),Z3733,Z7159,(R u4 Z341 4)⟩,⟨Z1164,(R Z4767 u78 78),Z1164,Z1164⟩,⟨(R u53 Z1885 53),Z5407,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),(R Z6236 u13 13),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3986 u78 78),(R Z7343 u13 13),(R u4 Z557 4)⟩,⟨Z1341,(R (R Z4859 u78 78) u106 106),Z1341,Z1341⟩,⟨Z2036,(R Z5550 u106 106),Z2036,Z2036⟩,⟨(R u57 Z2917 57),Z6533,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4344,Z7574,(R u65 Z843 65)⟩,⟨(R u32 Z1512 32),(R Z5107 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2264,Z5720,Z2264,Z2264⟩,⟨(R u64 (R u32 Z3284 32) 64),Z6800,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨Z175,Z3591,Z7032,Z175⟩,⟨Z1077,Z4652,Z1077,Z1077⟩,⟨Z1735,Z5278,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5966 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3786,Z7191,(R u68 Z379 68)⟩,⟨(R u32 Z1200 32),(R Z4785 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1948,Z5452,Z1948,Z1948⟩,⟨(R u117 Z2750 117),Z6298,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4022 u78 78),(R Z7388 u13 13),(R (R Z646 u78 78) u79 79)⟩,⟨Z1379,(R (R Z4878 u78 78) u109 109),Z1379,Z1379⟩,⟨Z2071,Z5571,Z2071,Z2071⟩,⟨(R u57 Z2952 57),Z6602,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z903,Z4401,Z7656,Z903⟩,⟨(R (R Z1550 u78 78) u96 96),Z5142,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2349,(R Z5754 u106 106),Z2349,Z2349⟩,⟨Z3359,Z6865,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R Z6920 u13 13),(R u65 Z30 65)⟩,⟨Z961,Z4506,Z7771,Z961⟩,⟨(R u15 Z1570 15),(R Z5171 u109 109),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2388,(R Z5789 u109 109),Z2388,Z2388⟩⟩,⟨⟨Z251,Z3645,Z7071,Z251⟩,⟨Z1116,(R Z4696 u120 120),Z1116,Z1116⟩,⟨Z1814,Z5329,Z1814,Z1814⟩,⟨Z2634,Z6062,Z2634,Z2634⟩⟩,⟨⟨Z453,Z3835,Z7259,Z453⟩,⟨(R u121 Z1274 121),(R Z4812 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1973,(R Z5495 u120 120),Z1973,Z1973⟩,⟨Z2806,Z6378,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z710 15),Z4182,Z7444,(R u15 Z710 15)⟩,⟨Z1469,Z5061,Z1469,Z1469⟩,⟨Z2147,(R Z5671 u106 106),Z2147,Z2147⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6732 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,Z6944,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4564 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5201,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2454,(R (R Z5824 u109 109) u120 120),Z2454,Z2454⟩⟩,⟨⟨Z311,Z3710,Z7114,Z311⟩,⟨Z1137,(R Z4753 u78 78),Z1137,Z1137⟩,⟨(R u68 Z1851 68),(R Z5375 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2700 124),Z6162,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z512 15),Z3880,(R Z7301 u13 13),(R u15 Z512 15)⟩,⟨Z1316,(R Z4842 u78 78),Z1316,Z1316⟩,⟨(R u111 Z2011 111),(R Z5534 u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2848 117),Z6462,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4282 u109 109),Z7468,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1500,Z5087,Z1500,Z1500⟩,⟨(R u111 Z2216 111),Z5697,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3237 u47 47),(R Z6768 u13 13),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,Z7001,(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z4616,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u65 Z1689 65),(R Z5248 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z5855,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z351 4),Z3739,(R Z7176 u13 13),(R u4 Z351 4)⟩,⟨Z1172,(R Z4772 u78 78),Z1172,Z1172⟩,⟨(R u117 Z1903 117),(R Z5414 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R Z6253 u13 13),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3994 u78 78),(R Z7357 u13 13),(R u4 Z564 4)⟩,⟨Z1358,(R (R Z4863 u78 78) u106 106),Z1358,Z1358⟩,⟨Z2046,Z5557,Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z6542,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z864,(R Z4356 u120 120),Z7593,Z864⟩,⟨(R u32 Z1516 32),(R Z5111 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u124 Z2274 124),(R (R Z5728 u109 109) u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3325,Z6822,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3596,Z7044,(R u65 Z202 65)⟩,⟨Z1088,(R Z4658 u120 120),Z1088,Z1088⟩,⟨Z1761,(R (R Z5288 u109 109) u120 120),Z1761,Z1761⟩,⟨Z2576,Z5982,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z395 1),Z3794,Z7196,(R u1 Z395 1)⟩,⟨Z1211,(R Z4790 u78 78),Z1211,Z1211⟩,⟨Z1952,Z5462,Z1952,Z1952⟩,⟨(R u53 Z2754 53),Z6309,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4033 u78 78) u120 120),Z7402,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1391 u123 123),(R Z4883 u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2080 u120 120),Z5579,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2956 57),Z6622,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z914,Z4414,Z7663,Z914⟩,⟨(R u32 Z1554 32),(R Z5148 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2353,(R (R Z5761 u106 106) u109 109),Z2353,Z2353⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36437 ok36437)
