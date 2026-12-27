import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32942 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424615) (lf 7305649324896429572116) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1080981565829988357) (lf 101161378480184) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1026922976333430842) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 138000521216048) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 981879285692973100) (lf 6125057705276382412822) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 981879282806997036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 1080987063388209230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974899) (lf 639588119208902668) (lf 974899) (lf 974899))) (node (node (lf 98966248267908) (lf 1026919677798285317) (lf 792718200839471130) (lf 98966248267908)) (node (lf 1405154423310975000) (lf 1080966172666970158) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 761947) (lf 1022399588314824718) (lf 761947) (lf 761947)) (node (lf 2089087) (lf 8560226075896518934540) (lf 2089087) (lf 2089087))) (node (node (lf 6241624085) (lf 112159112151116) (lf 7305658340891777351716) (lf 6241624085)) (node (lf 97926681079912863791333380) (lf 8265123228703135580212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1022413882771505178) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 792711606051405838) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3359091) (lf 828743699323617300) (lf 1597603)) (node (lf 7046897705) (lf 1035951066443415557) (lf 104459913379900) (lf 7046897705)) (node (lf 52232238784583) (lf 8486529196882861523002) (lf 52232238784583) (lf 52232238784583)) (node (lf 892973) (lf 124809065988156) (lf 892973) (lf 892973))) (node (node (lf 5301739535) (lf 98964972404782) (lf 792716004097916950) (lf 5301739535)) (node (lf 16174686377) (lf 8412634126500250615852) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 1035951066443415636) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 675616913946230796) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 9060335670) (lf 84668704063514) (lf 5972893717)) (node (lf 105015911276699) (lf 1008923970718318638) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 1130512367651176462) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 6124994650483552600078) (lf 3482023) (lf 3482023))) (node (node (lf 1812127759) (lf 1080976068271767559) (lf 7674737337554715590692) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1035930175722176566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 124805307662368) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 7674728318260832927758) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3539325) (lf 7305793440084505690132) (lf 1368199)) (node (lf 3154468875) (lf 1144040757645852677) (lf 1044956066809086012) (lf 3154468875)) (node (lf 123709085556937) (lf 1144026463994544204) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 1022438074846249028) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 117656670355502) (lf 8117450180428713984022) (lf 5436088337)) (node (lf 33538930286629) (lf 8412697176895033917484) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 9372026971011221946454) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 720652912501719052) (lf 8523800663) (lf 8523800663))) (node (node (lf 483355) (lf 131950321729590) (lf 738678303845810208) (lf 483355)) (node (lf 499757) (lf 963869282075590708) (lf 499757) (lf 499757)) (node (lf 6376054863) (lf 137998641889300) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 7674539167076483022862) (lf 3490077) (lf 3490077))) (node (node (lf 794657) (lf 126452897726542) (lf 7231979452087373643814) (lf 794657)) (node (lf 14564270279) (lf 1008923970718318646) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 1022421580024102948) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342673) (lf 5903633724897170210836) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 139647037456389) (lf 7010456384819777716246) (lf 1253509)) (node (lf 95119232770189) (lf 1144008871808188460) (lf 972891875030270032) (lf 95119232770189)) (node (lf 5704933443) (lf 119852807913550) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856721) (lf 1022438076188426328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 139647037456430) (lf 6789122479731647971354) (lf 10403094675)) (node (lf 1098979476296204436) (lf 1080962874132037678) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439131) (lf 9372026979807314968678) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443449529) (lf 8560081960708442816524) (lf 16443449529) (lf 16443449529))) (node (node (lf 4093911067) (lf 963872583764852794) (lf 7674701306558673305632) (lf 4093911067)) (node (lf 12819243169) (lf 7896125296833490157620) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961617) (lf 1130500273559961622) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359023) (lf 738668408241160206) (lf 3359023) (lf 3359023))) (node (node (lf 99517413499043) (lf 125353251864660) (lf 96763331969072) (lf 99517413499043)) (node (lf 14698504331) (lf 918836583800078394) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 1130512369261789222) (lf 893003) (lf 893003)) (node (lf 3359067) (lf 7674539170375017906196) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 7010510426915794632724) (lf 1204357)) (node (lf 126455112851590) (lf 1144031962157006934) (lf 855785090578890808) (lf 126455112851590)) (node (lf 114912724033677) (lf 8265105217603160948794) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 1026915281966759980) (lf 738672808569372694) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1144008871808253996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1080990361923141710) (lf 1761367) (lf 1761367)) (node (lf 13651122103079349665842) (lf 666609714691473420) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517546404981246148614) (lf 1035926879268028468) (lf 8117360110635189665818) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 1080976068271767598) (lf 12416622761) (lf 12416622761)) (node (lf 794717) (lf 1130491476929937422) (lf 794717) (lf 794717)) (node (lf 140204511772910) (lf 5534689832924518449166) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10478164998020239933452) (lf 112159246417996) (lf 828752495416639524) (lf 10478164998020239933452)) (node (lf 8412634141899923931268) (lf 8486511179185817124916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1022431474957811738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227961) (lf 7674674275065304383502) (lf 3227961) (lf 3227961)))) (node (node (node (lf 303109) (lf 3506547) (lf 8560117993903508357140) (lf 303109)) (node (lf 15637749927) (lf 1035953265466703877) (lf 990899676335603772) (lf 15637749927)) (node (lf 52232104501263) (lf 9371981919621785370682) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177901) (lf 127558583386172) (lf 16175177901) (lf 16175177901))) (node (node (lf 79174434898054) (lf 102258474074117) (lf 8117396137233185439766) (lf 79174434898054)) (node (lf 3691421747) (lf 1026915279751987244) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068102) (lf 1080990361923141716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9224480056518695862450) (lf 675616916227932172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 117653515976709) (lf 855768597904474138) (lf 10268893333)) (node (lf 1126004372998013082) (lf 1008926169741606958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701911) (lf 124804099981326) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 7010438366023221690382) (lf 3178761) (lf 3178761))) (node (node (lf 6375563279) (lf 1144026464598868044) (lf 7305703377987562766374) (lf 6375563279)) (node (lf 4899528773) (lf 963882476215304246) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1022425977802244128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 8117459183229922230286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335877) (lf 3441023) (lf 8560172037099036901396) (lf 335877)) (node (lf 12550758563) (lf 1144046255673950320) (lf 7969930293024530235454) (lf 12550758563)) (node (lf 132505178579089) (lf 8486466156383682871372) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 123154362794030) (lf 8560181045397803286550) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 8855446056262632734764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 9371954915616207143002) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644171) (lf 139646903238710) (lf 7674638256163890004000) (lf 3959644171)) (node (lf 69823216705591) (lf 1144013269854765108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338141) (lf 1130511268542185492) (lf 6510338141) (lf 6510338141)) (node (lf 3490079) (lf 6125039686479826386958) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 139646433083397) (lf 7674728331454972461094) (lf 2617548835)) (node (lf 15638012101) (lf 1008926169741606966) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1022425978070679588) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473749) (lf 6789077440436839301140) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384593) (lf 94561624227845) (lf 693636812295585814) (lf 1384593)) (node (lf 130303739076749) (lf 810742496564248620) (lf 990910671586295896) (lf 130303739076749)) (node (lf 14430134467) (lf 131948912214094) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587536) (lf 124809334472796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 918833285130780677) (lf 7305631313796454940698) (lf 12013723795)) (node (lf 31339772698647) (lf 5637586990) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 1022401787203895308) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 135256306548920) (lf 972854491232043020) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 6241345557) (lf 1008908580172857402) (lf 882793494203629600) (lf 6241345557)) (node (lf 12752126112) (lf 1008905279020580916) (lf 12752126112) (lf 12752126112)) (node (lf 123709823844560) (lf 1022425977131155478) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522863) (lf 747675607495917582) (lf 3522863) (lf 3522863))) (node (node (lf 125906229469349) (lf 131948912214021) (lf 7674728336952530599984) (lf 125906229469349)) (node (lf 42336231399437) (lf 8412634134196832010298) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 1130524463889874982) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 6493974571253223391252) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 747678908312502292) (lf 1204359)) (node (lf 3288670247) (lf 1035947770123173978) (lf 936849883871707192) (lf 3288670247)) (node (lf 121509793800333) (lf 8265123232001670463546) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 124807320944700) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 1035922481221517356) (lf 7305658333195195957270) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 8412553061706957799468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 1080981565829988436) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 7674512144379207122956) (lf 2007251) (lf 2007251))) (node (node (lf 117657945956486) (lf 1144013269854748677) (lf 7674674281662374150170) (lf 117657945956486)) (node (lf 1531963) (lf 123151745400878) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 1022413881966198798) (lf 761933) (lf 761933)) (node (lf 1148555360443678910) (lf 6493920524759159963662) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4228128795) (lf 981896877879017548) (lf 828752497698340900) (lf 4228128795)) (node (lf 56630687883331) (lf 8855473082258443518004) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132901) (lf 137999044821018) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 990869989521588238) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3187075) (lf 972858889278554132) (lf 1351813)) (node (lf 12416589993) (lf 1080989263820882020) (lf 108857959956540) (lf 12416589993)) (node (lf 100949364644899552838074382) (lf 1080976068271784012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1022431477373730878) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 112159112134702) (lf 936831191234347030) (lf 1140973581)) (node (lf 12148170915) (lf 1008900880974118956) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 9371927891819419615318) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 958517) (lf 7010456379322219577356) (lf 958517) (lf 958517))) (node (node (lf 10805780629) (lf 123154228576310) (lf 8117504225823265783834) (lf 10805780629)) (node (lf 4094124085) (lf 1144037459110920238) (lf 4094124085) (lf 4094124085)) (node (lf 8523620447) (lf 1022401787740766228) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 8117243010447808053262) (lf 3293449) (lf 3293449))) (node (node (lf 6375858199) (lf 117653516173317) (lf 7010591501604692099110) (lf 6375858199)) (node (lf 5436416069) (lf 1144026463994478646) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1130524463487221792) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 8117504219226196017166) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 9060073477) (lf 936830092662407188) (lf 598033)) (node (lf 26941055082509) (lf 94561624244268) (lf 7674737355146901635140) (lf 26941055082509)) (node (lf 1008921229187940496) (lf 9371927886321861476428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584161873) (lf 138001997611078) (lf 7584161873) (lf 7584161873))) (node (node (lf 14026940557) (lf 126450682675205) (lf 8560226081394077073430) (lf 14026940557)) (node (lf 101716973740197) (lf 9371972904725949218860) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 9371981937213971415130) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 7231871351402665394188) (lf 17114783975) (lf 17114783975))) (node (node (lf 102264984453258) (lf 918836587625283642) (lf 828750296393383968) (lf 102264984453258)) (node (lf 4228309039) (lf 8043618184630142189620) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1022438071625023508) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 7010483402019495477262) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 117656804573268) (lf 972868785286086694) (lf 11476983971)) (node (lf 1663051) (lf 1080987063388209206) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1044959919126413348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 8117243013746342936596) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646761) (lf 918828887084204037) (lf 720658407778156566) (lf 1646761)) (node (lf 1062946280693907596) (lf 8412526040109193527340) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981902380672499858) (lf 1026938369496236110) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367650955440) (lf 5903597691702104670220) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 98965106835508) (lf 720660609083113498) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 139646432886830) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555817045) (lf 1022418279878557708) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 8117423153333391573004) (lf 2089211) (lf 2089211))) (node (node (lf 2214764557) (lf 1035930177802911802) (lf 936836689732173856) (lf 2214764557)) (node (lf 13356277955) (lf 981883680853753908) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 1022435872735952918) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309873) (lf 7674593210272011567118) (lf 3309873) (lf 3309873))) (node (node (lf 8412526037914533249156) (lf 139646903238740) (lf 936845485825196080) (lf 8412526037914533249156)) (node (lf 51132727140365) (lf 102260219166778) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355938164704931299370) (lf 138000520937520) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375461) (lf 7674566191972782178324) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 7674638249566820237332) (lf 1335435)) (node (lf 3825541157) (lf 1144034160575987719) (lf 891817184522125372) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 8412724206189379584058) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893029) (lf 124807857881148) (lf 893029) (lf 893029))) (node (node (lf 918813498284261508) (lf 1144008871808172037) (lf 792716001816215574) (lf 918813498284261508)) (node (lf 132503030833321) (lf 918828887218683948) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 1035947767908483156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 5682272791614206427148) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 102263641554998) (lf 882790193923850266) (lf 3825410071)) (node (lf 11584834534455804051482) (lf 123151745450030) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123160135155916) (lf 1022421578547707918) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162371) (lf 8117234003248553295886) (lf 3162371) (lf 3162371))) (node (node (lf 6375612439) (lf 1026932871938015239) (lf 90166262202404) (lf 6375612439)) (node (lf 127008023060679) (lf 102260219002934) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 1022408385615937568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 7969849201842958352398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3416479) (lf 7674701299961603538964) (lf 319495)) (node (lf 3154485291) (lf 1144039658738401380) (lf 1044949469739221052) (lf 3154485291)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1130531062570352702) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 5637521413) (lf 7674701301061115166742) (lf 2214731789)) (node (lf 837768498751226002) (lf 8412679162496524402732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106603593) (lf 8486529212276024311894) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007269) (lf 720652910220017676) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 126450682740741) (lf 972862188216320026) (lf 14563942553)) (node (lf 499771) (lf 1144040757645852718) (lf 499771) (lf 499771)) (node (lf 69825364451407) (lf 1022408384810631188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 6125012664882062114830) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613844475918) (lf 125351037091845) (lf 882796790993616934) (lf 10551960982613844475918)) (node (lf 7047094345) (lf 119852807913526) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 990869989656068110) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253511) (lf 117656804573189) (lf 990873288190951444) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 963864884029014060) (lf 8117504250012521594950) (lf 90673421184014633310388236)) (node (lf 8855446076609772716176) (lf 8855464088253328293964) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111225344864161882050265136) (lf 124808529166416) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7674638256168252850316) (lf 131950321729582) (lf 8560280124589605617686) (lf 7674638256168252850316)) (node (lf 1098979476296319140) (lf 837768490630152238) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765570287955625000986) (lf 9371981940512506298464) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16577798329) (lf 7231916387398939181068) (lf 16577798329) (lf 16577798329))) (node (node (lf 981886983751221386) (lf 102260219002885) (lf 972865486348320800) (lf 981886983751221386)) (node (lf 17114325179) (lf 8855274923874838855732) (lf 17114325179) (lf 17114325179)) (node (lf 6510321697) (lf 1130491477466808342) (lf 6510321697) (lf 6510321697)) (node (lf 3440941) (lf 8117288046444081840142) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 123151745449989) (lf 855780690384879664) (lf 55528894341157)) (node (lf 13758980291) (lf 1144039658134208566) (lf 13758980291) (lf 13758980291)) (node (lf 16175145129) (lf 1022421580158320678) (lf 16175145129) (lf 16175145129)) (node (lf 3178841) (lf 6493947549655459119124) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10403029131) (lf 94563637493765) (lf 7969714098252183502870) (lf 10403029131)) (node (lf 26941189316623) (lf 918828887084285996) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076821) (lf 1080983764853276750) (lf 51133264076821) (lf 51133264076821)) (node (lf 958547) (lf 7010402336126691033100) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 747682204565684250) (lf 810731505810817156)) (node (lf 1515577) (lf 963872580610506798) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 1022431474018287628) (lf 6241869909) (lf 6241869909)) (node (lf 893021) (lf 7674737324360576057356) (lf 893021) (lf 893021))) (node (node (lf 6241394701) (lf 1144016568389681157) (lf 990879885260718112) (lf 6241394701)) (node (lf 8338874188302428700867) (lf 1144013269855010868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 124804636852246) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 7010555459613533536270) (lf 3473717) (lf 3473717))) (node (node (lf 56628003282983) (lf 1026938369496236037) (lf 1044931877553291312) (lf 56628003282983)) (node (lf 100344827885064449117683724) (lf 1144016568389845050) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 1022431476434206768) (lf 1941707) (lf 1941707)) (node (lf 3506533) (lf 6493992585651732906004) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548875) (lf 3457383) (lf 7674584206371291693076) (lf 548875)) (node (lf 92370185240710) (lf 1080981567239487574) (lf 1044936275599523896) (lf 92370185240710)) (node (lf 121509793849485) (lf 1035930175722389562) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 1044959919931719728) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 1008900883457245228) (lf 6789140491931134230550) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1008900880973873196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974708232082422267924) (lf 1144037459110920270) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 7010555466210603302938) (lf 1237015)) (node (lf 12416622761) (lf 1144016568389681198) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 1130485979371716622) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 8117540246923703418892) (lf 8523800687) (lf 8523800687))) (node (node (lf 6241624077) (lf 112159246368844) (lf 6789194542823244169252) (lf 6241624077)) (node (lf 97926681115941660810297348) (lf 8855419039062914973748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 124804905009178) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 8560081961807954444302) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7010591491709087449108) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1035951068523839584) (lf 1044939574134423612) (lf 11342766245)) (node (lf 44535523106831) (lf 8855464078357723643962) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 138003205521468) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301985295) (lf 3624255493) (lf 8560081966206000955414) (lf 5301985295)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 1080987063388209236) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 7010438364923710062604) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 5637586949) (lf 7674701303260138422298) (lf 3825475609)) (node (lf 105015911211163) (lf 1026938369496236078) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1022431474152505358) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 6493929531958414721038) (lf 3514795) (lf 3514795))) (node (node (lf 4228079639) (lf 1080976069815566412) (lf 8117504231320823922724) (lf 4228079639)) (node (lf 1035945575462789254) (lf 1080966172666970166) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798886) (lf 137999447195680) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 882783598598979598) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3359103) (lf 7674728321559367811092) (lf 1630343)) (node (lf 11611234467) (lf 1144040758115811430) (lf 127550328913980) (lf 11611234467)) (node (lf 132505178579145) (lf 8043744298613848326220) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 1130524465903140932) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 117656804573230) (lf 882787996645490710) (lf 5436219409)) (node (lf 33538930286613) (lf 8855419034664868462636) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210304249880) (lf 8412724223781565628506) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800631) (lf 8560009903114404757516) (lf 8523800631) (lf 8523800631))) (node (node (lf 745499) (lf 131948911968263) (lf 8117315077937450762272) (lf 745499)) (node (lf 1564735) (lf 981883680853508148) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 855765299705135124) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 7969687072256372719630) (lf 3522845) (lf 3522845))) (node (node (lf 15100813465) (lf 131948912164869) (lf 7305766428382346068006) (lf 15100813465)) (node (lf 15638012103) (lf 1035945568885194806) (lf 15638012103) (lf 15638012103)) (node (lf 15638257893) (lf 1130507971080994852) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 6051207677487115059220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384581) (lf 94566925844524) (lf 7674539171474529533974) (lf 1384581)) (node (lf 97318390243469) (lf 810742494550982700) (lf 990906273539784784) (lf 97318390243469)) (node (lf 5704933395) (lf 123151745450062) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 1130524467245318232) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 98964972421172) (lf 720660606801412122) (lf 12013707411)) (node (lf 31339772796967) (lf 1144013269854748718) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1022395190134030348) (lf 121510733373595) (lf 121510733373595)) (node (lf 15638143161) (lf 828739303558807564) (lf 15638143161) (lf 15638143161))) (node (node (lf 6241394715) (lf 963872583899070522) (lf 7969849211738563002400) (lf 6241394715)) (node (lf 12416589985) (lf 8265060178308352278580) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 124804636573718) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408175) (lf 7010501416418004992014) (lf 3408175) (lf 3408175))) (node (node (lf 125906229436579) (lf 126450682986501) (lf 1044931877553012784) (lf 125906229436579)) (node (lf 981896882577490058) (lf 918836584202731578) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 892971) (lf 1022431475763118118) (lf 892971) (lf 892971)) (node (lf 3391835) (lf 8117261028144852451348) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 7231871355800711905300) (lf 1335429)) (node (lf 126455045701766) (lf 1026940568519524357) (lf 7674737348549831868472) (lf 126455045701766)) (node (lf 130306960662733) (lf 8486466146488078221370) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056363) (lf 1022431476971077688) (lf 2056363) (lf 2056363))) (node (node (lf 5167489035) (lf 1026915279751708679) (lf 6789149499130388987926) (lf 5167489035)) (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 1144046255204073550) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1035926879402246196) (lf 792718203121172506) (lf 118207768879251)) (node (lf 12416622745) (lf 1144026463994478638) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1022407284896333838) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 5682263785514463297550) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478164998019837231116) (lf 963882476215304197) (lf 7010591500505180471332) (lf 10478164998019837231116)) (node (lf 1026930679425286276) (lf 8855446060660679245876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 1022438072027676698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277113) (lf 828740403070435342) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3539315) (lf 855765297222090772) (lf 565253)) (node (lf 11879653541) (lf 1035953267547095140) (lf 107758448312380) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 9372026955618059157562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 138004279394364) (lf 15906676941) (lf 15906676941))) (node (node (lf 9664848006) (lf 102263507337262) (lf 828744801116946454) (lf 9664848006)) (node (lf 3959857203) (lf 1080958476085739564) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 1144046255204073556) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007157) (lf 5903651734897633214476) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 117656670355510) (lf 8117450182627737239578) (lf 10805780631)) (node (lf 1126002723126591642) (lf 1080983764853276718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 137998239514638) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529))) (node (node (lf 6375858203) (lf 5637783557) (lf 8117360117232259432486) (lf 6375858203)) (node (lf 5436416071) (lf 1008918473160097846) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022431475360464928) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 891790797853736974) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598021) (lf 3473791) (lf 7674737328758622568468) (lf 598021)) (node (lf 12550758539) (lf 1144046255204073479) (lf 936853182406590526) (lf 12550758539)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 125351036829701) (lf 7969930271034297679894) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 9371954890327439704108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 8855464095949909688410) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 738667311011233804) (lf 2089207) (lf 2089207))) (node (node (lf 6107389979) (lf 139647037456438) (lf 8117360113933724549152) (lf 6107389979)) (node (lf 4228341807) (lf 7527109350565335220276) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 1130512368053829652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 6493974567954688507918) (lf 3522847) (lf 3522847))) (node (node (lf 3422871587) (lf 139646903238734) (lf 8117459196424061763622) (lf 3422871587)) (node (lf 14564335817) (lf 1080983764853276726) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 1130517866685792292) (lf 15638257865) (lf 15638257865)) (node (lf 3490133) (lf 675621311992741908) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646737) (lf 94566925910060) (lf 8559982887014198624278) (lf 1646737)) (node (lf 792728653582860428) (lf 7896017206044386557996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 139646433132622) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 138003474006108) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 918833288956182580) (lf 7674566195271317061658) (lf 14161207443)) (node (lf 34638307680295) (lf 117653515976750) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224362949183415074970) (lf 1022405085738827788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1108019664322756792) (lf 990868890009960460) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 4093861901) (lf 1026922976333217797) (lf 891800693458386976) (lf 4093861901)) (node (lf 104465954111648) (lf 1080962874132250676) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013430876934635680) (lf 1130512368188047382) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211569) (lf 7010510423617259749390) (lf 3211569) (lf 3211569))) (node (node (lf 125906229502117) (lf 131950321729620) (lf 8117450194722365145136) (lf 125906229502117)) (node (lf 51132458688525) (lf 8486421110491804434490) (lf 51132458688525) (lf 51132458688525)) (node (lf 811083) (lf 137999850127398) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 6789122476433113088020) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 6789194534027151147028) (lf 1335431)) (node (lf 3825541159) (lf 1080983766262743130) (lf 972878680890736696) (lf 3825541159)) (node (lf 130306960629901) (lf 8486484160886587736122) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 138001460478012) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552835723) (lf 1035922481355735084) (lf 7674593214670058078230) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 8486340038001930223660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 1144031961552699476) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 8117234002149041668108) (lf 2007219) (lf 2007219))) (node (node (lf 117657878806662) (lf 1144013270325116980) (lf 8117396139432208695322) (lf 117657878806662)) (node (lf 34638710399003) (lf 131948912164910) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890977997) (lf 1022418280012775438) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040497) (lf 666610814203101198) (lf 1040497) (lf 1040497))) (node (node (lf 6375612443) (lf 1008918475643289676) (lf 855774093315112996) (lf 6375612443)) (node (lf 56630687948871) (lf 9371981916323250487348) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 1044959918455324698) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440955) (lf 78071634296846) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3219847) (lf 990873288056471572) (lf 1613957)) (node (lf 15637815465) (lf 1080989262411497479) (lf 972891874627551292) (lf 15637815465)) (node (lf 1712209) (lf 1144026463994495052) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 1022435875420307518) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 5234868229) (lf 972859988790181910) (lf 2214731791)) (node (lf 12148170899) (lf 1026915279752036396) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 8412724221582542372950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 8117261023746805940236) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 125351036895237) (lf 936833391197290522) (lf 12416393365)) (node (lf 4094124085) (lf 1080989262411497518) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 1022405086275698708) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 675618015739559950) (lf 3326217) (lf 3326217))) (node (node (lf 6375858191) (lf 117656804573262) (lf 7674674288259443916838) (lf 6375858191)) (node (lf 5973286981) (lf 123151745400886) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 124805307940896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440975) (lf 936826794127523854) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 9060139013) (lf 8560226080294565445652) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 837764092583591980) (lf 891820484667686980) (lf 33538393350157)) (node (lf 1080978823225868432) (lf 8412724216084984234060) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584161841) (lf 1022435876628267088) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879587985) (lf 126452763508782) (lf 8117540252421261557782) (lf 11879587985)) (node (lf 101716973625493) (lf 9371981911925203976236) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 8117315066942334484492) (lf 17114783959) (lf 17114783959))) (node (node (lf 119857170497674) (lf 102259816349701) (lf 828750298675085344) (lf 119857170497674)) (node (lf 69823216672815) (lf 8264979113515059462196) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 124804502634516) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 7305631307199385174030) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 119852807913477) (lf 990883183795601446) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1144037459110920246) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1022413883576811558) (lf 15638241481) (lf 15638241481)) (node (lf 3473751) (lf 675621314274443284) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7379454317793767374980) (lf 918828890909671468) (lf 7010483406417541988374) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 8855247897879028072492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 1080981565829988430) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 6124958620587021942796) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 98961684070405) (lf 738675005310926874) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 918836583665713198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321755) (lf 124803965485068) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 855760901323079692) (lf 2056411) (lf 2056411))) (node (node (lf 4093911061) (lf 1035930177937129530) (lf 8560226086891635212320) (lf 4093911061)) (node (lf 14161584323) (lf 1008905279020630068) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 1022438071759241238) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 8117315068041846112270) (lf 3375413) (lf 3375413))) (node (node (lf 8412526040113556504708) (lf 981902372551442437) (lf 972874282844225584) (lf 8412526040113556504708)) (node (lf 51132458639373) (lf 1008908577555464250) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 1022421580829409328) (lf 1958125) (lf 1958125)) (node (lf 3391845) (lf 8117288049742616723476) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 8117360107336654782484) (lf 1597579)) (node (lf 7046766629) (lf 1144034161180262490) (lf 936853181466918972) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 8486511182484352008250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 138001997414460) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 1144008872278605868) (lf 7010555464011580047382) (lf 918828891447050372)) (node (lf 11879686289) (lf 918828887621337132) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 1080983764853276756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 5903633720499123699724) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 112159112134710) (lf 936833390257602586) (lf 5972893719)) (node (lf 11584834534455803985946) (lf 131948912214062) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832845004) (lf 882783598934523918) (lf 14832845004) (lf 14832845004)) (node (lf 3293443) (lf 666610816484802574) (lf 3293443) (lf 3293443))) (node (node (lf 4228128783) (lf 1035940071326973957) (lf 1044925280483246116) (lf 4228128783)) (node (lf 127008023044291) (lf 981886979388424246) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022413883174158368) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 8117423154432903200782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3441021) (lf 7969849205141493235732) (lf 581639)) (node (lf 3959791659) (lf 1080990361923141637) (lf 990910671452045372) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 1026932871938080844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 1022425980218163268) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 8926167086) (lf 7969849206241004863510) (lf 3288473613)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 8855464093750886432854) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007221) (lf 7010483400919983849484) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 126452763508790) (lf 990876586725834778) (lf 14564139161)) (node (lf 4094074925) (lf 1144046255204073518) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 1022413882368851988) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 6493947546356924235790) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613441822734) (lf 125353251864654) (lf 936839987327369254) (lf 10551960982613441822734)) (node (lf 7047159881) (lf 123151745450038) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244369) (lf 8560280120191559106574) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 119855827861509) (lf 5903651740395191353366) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1008900880973807660) (lf 936857580453101638) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 138002668699728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 131950455947310) (lf 1044917583902130198) (lf 1543675923)) (node (lf 1098979476296319124) (lf 98961684070446) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765570287955624935450) (lf 9372026976508780085344) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16577667257) (lf 7674638245168773726220) (lf 16577667257) (lf 16577667257))) (node (node (lf 981886983751221386) (lf 102263507550266) (lf 990879885126238240) (lf 981886983751221386)) (node (lf 17047216314) (lf 9371783757939645825076) (lf 17047216314) (lf 17047216314)) (node (lf 6510288977) (lf 1130493676490096662) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 720654012013346830) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 123151745449991) (lf 936845484885508144) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 1080990361923141686) (lf 14698520779) (lf 14698520779)) (node (lf 8855486620552901755048) (lf 1130507971215212582) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211609) (lf 6789095454835348815892) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11476770955) (lf 94566926155820) (lf 8117288050842128351254) (lf 11476770955)) (node (lf 34637904994319) (lf 94563234922540) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 1144034160575987790) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 7305550241306580729868) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 981883680853491717) (lf 7010510430214329516058) (lf 83572884127876)) (node (lf 11511025036863824265240) (lf 981886979388424238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869909) (lf 1022438071088152588) (lf 6241869909) (lf 6241869909)) (node (lf 892989) (lf 891789698342109196) (lf 892989) (lf 892989))) (node (node (lf 6241624097) (lf 1144016568860000314) (lf 1044923081460269088) (lf 6241624097)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 137998776385558) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 7305703364793423233038) (lf 3522869) (lf 3522869))) (node (node (lf 56628540153895) (lf 1026938371710943318) (lf 855785088431390776) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 963872580610719802) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 1022435874480783408) (lf 1941675) (lf 1941675)) (node (lf 3539301) (lf 738671706776043540) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 8117306064141126238228) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1080981567373705302) (lf 7674701319752812838968) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1080966172667183162) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 124806918275128) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 1008900880973791239) (lf 738672806287671318) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1026915279751790636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726246480931749908) (lf 1035953265466703950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 5838675991) (lf 1026919680147488820) (lf 7674638252865355120666) (lf 5838675991)) (node (lf 12416622745) (lf 112155823800366) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1130488178395004942) (lf 6510321749) (lf 6510321749)) (node (lf 8523604031) (lf 972854491634925580) (lf 8523604031) (lf 8523604031))) (node (node (lf 10478164982626674442252) (lf 112155823800325) (lf 792723698397610020) (lf 10478164982626674442252)) (node (lf 125907840344261) (lf 9371927873127721943092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 828740400788733966) (lf 3178809) (lf 3178809)))) (node (node (node (lf 106501) (lf 3424627) (lf 7674674278363839266836) (lf 106501)) (node (lf 11879653543) (lf 1144037459580928096) (lf 936856480001851452) (lf 11879653543)) (node (lf 52232238784527) (lf 9371972912422530613306) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 124809334456380) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174434898054) (lf 8925921326) (lf 828744798835245078) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 9371864818334892130348) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 1144037459110920276) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7674521151578461880332) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 8926167094) (lf 7969849208440028119066) (lf 5972959257)) (node (lf 1126004372998078634) (lf 1080981565829988398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338139) (lf 1022438071222370318) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 6789077437138304417806) (lf 3547567) (lf 3547567))) (node (node (lf 6375563287) (lf 1144026463994478597) (lf 990882084283973668) (lf 6375563287)) (node (lf 1035945575395639430) (lf 1144016568389681206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563297027211302) (lf 1022421579755667488) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 7674737325460087685134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 139269) (lf 3383707) (lf 8117450179329202356244) (lf 139269)) (node (lf 12550774955) (lf 1144040758250029158) (lf 882809986878046270) (lf 12550774955)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 124807723860036) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 119852807602181) (lf 8117459187627968741398) (lf 9731956877)) (node (lf 31339638464533) (lf 9371927868729675431980) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 8486511200076538052698) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 6125057699778824273932) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 131950455947318) (lf 747685505382268960) (lf 6107389979)) (node (lf 34638576148527) (lf 1008905279020384308) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 1130507970007253012) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 8117261024846317568014) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 131950321729614) (lf 7674701309857208188966) (lf 15100813457)) (node (lf 14027399365) (lf 1080981565829988406) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 1022424878559035428) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 6124994653782087483412) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 7969687076654419230742) (lf 1646725)) (node (lf 130304007577765) (lf 6862999537914772619308) (lf 8560280156475442823248) (lf 130304007577765)) (node (lf 6107619411) (lf 125351037141070) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 124809066037336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 7010483408616565243930) (lf 14161191059)) (node (lf 34638441930791) (lf 102258474139694) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 1022398488668962828) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 135256306680024) (lf 855760899175579660) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1812111373) (lf 981886982408585274) (lf 8117423164328507850784) (lf 1812111373)) (node (lf 12752191664) (lf 963869282075787316) (lf 12752191664) (lf 12752191664)) (node (lf 123709890896033) (lf 137998776107030) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440943) (lf 7674584203072756809742) (lf 3440943) (lf 3440943))) (node (node (lf 99517413531813) (lf 126452763508820) (lf 7305766433879904206896) (lf 99517413531813)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1022435873809694758) (lf 909411) (lf 909411)) (node (lf 3440987) (lf 693635712783958036) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 7305658332095684329492) (lf 1597573)) (node (lf 1384489) (lf 1026940570734198874) (lf 891813887597920312) (lf 1384489)) (node (lf 121510062301325) (lf 8855401027962940342330) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 1130524465097834552) (lf 1663147) (lf 1663147))) (node (node (lf 5167521805) (lf 1026915282100977708) (lf 747680005542428694) (lf 5167521805)) (node (lf 62125695688749) (lf 837764093925867564) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 981902372551442516) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 83573018345606) (lf 1080962874132037637) (lf 8560081968405024210970) (lf 83573018345606)) (node (lf 1515689) (lf 117653516173358) (lf 1515689) (lf 1515689)) (node (lf 6241820749) (lf 1022408384407977998) (lf 6241820749) (lf 6241820749)) (node (lf 140204511772862) (lf 5903624714399380570126) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 2214813719) (lf 963882479369502796) (lf 7674674287159932289060) (lf 2214813719)) (node (lf 1026932878649892996) (lf 9371954894725486215220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1130524463084568602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 855761998687207438) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3252619) (lf 882786895388966932) (lf 1155205)) (node (lf 12416524453) (lf 1035953267681312868) (lf 972886377069330492) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 112155823816780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 1022424880303865918) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597698182) (lf 102263641554990) (lf 855766396733718550) (lf 9597698182)) (node (lf 3959873587) (lf 1144008871808450604) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068054) (lf 8265123247394833252438) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 6493947545257412608012) (lf 958565) (lf 958565))) (node (node (lf 12416393367) (lf 117656804573238) (lf 891797394923503642) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1144034160575987758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 1044959917650018318) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 7674521152677973508110) (lf 3227913) (lf 3227913))) (node (node (lf 4228046863) (lf 8926167118) (lf 792724800190939174) (lf 4228046863)) (node (lf 5973286983) (lf 1035940071326974006) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 1022435873407041568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440973) (lf 8560181040999756775438) (lf 3440973) (lf 3440973)))) (node (node (node (lf 204817) (lf 3506559) (lf 891794096388620308) (lf 204817)) (node (lf 1417261) (lf 1144046255808168048) (lf 972881979425620030) (lf 1417261)) (node (lf 132506252353681) (lf 9371909871923351961676) (lf 132506252353681) (lf 132506252353681)) (node (lf 139654084813030) (lf 1130524466037358662) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10805715085) (lf 125353251864622) (lf 8117504223624242528278) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 8486529189186280128556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272265) (lf 9371972930014716657754) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 747674507984289804) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 918836583665713157) (lf 792721501656055840) (lf 120409073868947)) (node (lf 69823216705583) (lf 837768491972378676) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338137) (lf 1130517865612050452) (lf 6510338137) (lf 6510338137)) (node (lf 3195173) (lf 6789122473134578204686) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 139647037456462) (lf 8117504232420335550502) (lf 11208532131)) (node (lf 15638077641) (lf 1144034160575987766) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 1022435873675477028) (lf 15638257833) (lf 15638257833)) (node (lf 3359063) (lf 7010438369321756573716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384601) (lf 837764097616855084) (lf 6493974572352735019030) (lf 1384601)) (node (lf 1062946280693907620) (lf 8043591158634331406380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 981902372551442510) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 138004279394398) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 98961281417221) (lf 7969714100451206758426) (lf 12013756563)) (node (lf 30239992635415) (lf 123151745204270) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020317460381850) (lf 1022408384273760268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 135255501242552) (lf 76972122669068) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 6241345549) (lf 1026922978548154426) (lf 7969930276531855818784) (lf 6241345549)) (node (lf 12349472928) (lf 1144013269854961716) (lf 12349472928) (lf 12349472928)) (node (lf 123709823844512) (lf 1022431474689376278) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244337) (lf 7231871352502177021966) (lf 3244337) (lf 3244337))) (node (node (lf 6641602578041397330052) (lf 131950455947348) (lf 7674737344151785357360) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 8855355991966666555450) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 1044959919260631078) (lf 811051) (lf 811051)) (node (lf 3318163) (lf 720657308266528788) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3506539) (lf 792714902304587796) (lf 1597575)) (node (lf 7046766631) (lf 1144034160575987717) (lf 990893079400251448) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 8855419042361449857082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925805) (lf 124807723647036) (lf 925805) (lf 925805))) (node (node (lf 112711552868493) (lf 1080958477495304236) (lf 8117315072439892623382) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 8855274919476792344620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 666609716973174796) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1144013270459334708) (lf 828747000140202010) (lf 1253401)) (node (lf 34638576115755) (lf 139646433083438) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160135155916) (lf 124804099702798) (lf 123160135155916) (lf 123160135155916)) (node (lf 1040481) (lf 7010429358823966933006) (lf 1040481) (lf 1040481))) (node (node (lf 2214780943) (lf 1008918473160097799) (lf 936838887815741476) (lf 2214780943)) (node (lf 98530627489893313900199942) (lf 9372026952319524274228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1022407286104293408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 7231979438893234110478) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3375485) (lf 81370169180180) (lf 122887)) (node (lf 15637881001) (lf 1144039658134208517) (lf 990906273405468732) (lf 15637881001)) (node (lf 62127843434573) (lf 963882476215369804) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 1022438074443595838) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 8926117934) (lf 990874387568099350) (lf 3288473615)) (node (lf 12550824099) (lf 1080958476085788716) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 693631314737446924) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 125353251864630) (lf 8560226083593100328986) (lf 14563877013)) (node (lf 4094124077) (lf 1144039658134208558) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 1130491477332590612) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8559964868217642598414) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613844508694) (lf 119855827861582) (lf 8117396146029278461990) (lf 10551960982613844508694)) (node (lf 7047028805) (lf 131948912164918) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 137999447474208) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457359) (lf 8560226076996030562318) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 9060335621) (lf 8117540251321749930004) (lf 1106053)) (node (lf 33538124849165) (lf 918828887084220460) (lf 936856480941473860) (lf 33538124849165)) (node (lf 1080987069898653840) (lf 8486511192379956658252) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129454063665) (lf 1022438075651555408) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 126452897726510) (lf 972859989193064470) (lf 14027071633)) (node (lf 134702591025301) (lf 9372026947921477763116) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 9371972933313251541088) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 792710504258076684) (lf 16577781975) (lf 16577781975))) (node (node (lf 119859250946194) (lf 102263507501114) (lf 855771894291857440) (lf 119859250946194)) (node (lf 8523341879) (lf 8412553066105004310580) (lf 8523341879) (lf 8523341879)) (node (lf 6510321753) (lf 1044959918052671508) (lf 6510321753) (lf 6510321753)) (node (lf 3375405) (lf 7674566188674247294990) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 119855693643860) (lf 828759092486406192) (lf 1351717)) (node (lf 6107537483) (lf 1035953265466703926) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 124805710315558) (lf 15638241449) (lf 15638241449)) (node (lf 3490135) (lf 5903651739295679725588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006739467) (lf 918828887084204039) (lf 7231844335302459260950) (lf 1006739467)) (node (lf 1062946280693858444) (lf 9371756731943835041836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995625029) (lf 1144031961552699470) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 5704687637) (lf 98964972666932) (lf 738675007592628250) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 102259816349742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 1022424876948422668) (lf 6510321755) (lf 6510321755)) (node (lf 2056379) (lf 8117450174931155845132) (lf 2056379) (lf 2056379))) (node (node (lf 6241394709) (lf 1080966174076698682) (lf 8117540257918819696672) (lf 6241394709)) (node (lf 13624729795) (lf 1026919677798547508) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1130524462816133142) (lf 827491) (lf 827491)) (node (lf 3391797) (lf 747675609777618958) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113757855876) (lf 981902375571374166) (lf 990888681353740336) (lf 8412526040113757855876)) (node (lf 100344827939109294114947140) (lf 1035930175722340410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 1022424879364341808) (lf 1941731) (lf 1941731)) (node (lf 3424613) (lf 720657310548230164) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 792714904586289172) (lf 1335443)) (node (lf 3825606697) (lf 1026943869269082208) (lf 972881979022753852) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 8855446063959214129210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 124808529051708) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 1144008872412823596) (lf 7674638250666331865110) (lf 918828891648401540)) (node (lf 16174686381) (lf 7896125292435443646508) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 1144034160575987796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056419) (lf 6124994649384040972300) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 5234933765) (lf 972862187813437466) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 139646433132590) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15034196172) (lf 1022424877082640398) (lf 15034196172) (lf 15034196172)) (node (lf 3416479) (lf 5682272792713718054926) (lf 3416479) (lf 3416479))) (node (node (lf 6375612431) (lf 1035940073407561804) (lf 7674728330355460833316) (lf 6375612431)) (node (lf 963880284776317062) (lf 1008908577555300406) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074083391570215076) (lf 1022418281220735008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 855762000834707470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3473789) (lf 8117423157731438084116) (lf 1171591)) (node (lf 3154468899) (lf 1080990363332509798) (lf 118753564753980) (lf 3154468899)) (node (lf 101553901350691461298454544) (lf 1035940071327039564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 1022431477776384068) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 9060384814) (lf 8117423158830949711894) (lf 5435957261)) (node (lf 31339638579221) (lf 9371909854331165917228) (lf 31339638579221) (lf 31339638579221)) (node (lf 103971162662587912732344344) (lf 9371972927815693402198) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 7674566187574735667212) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576596) (lf 126452897726518) (lf 1044919782925385754) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 837768490630168628) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 1022418280415428628) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 693632411967373326) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 126450682937349) (lf 990883183661121574) (lf 1318945)) (node (lf 13490512069) (lf 131948912214070) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 124805576097828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260753) (lf 1044913185855619086) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 126452897726469) (lf 6493947550754970746902) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1026915279751725100) (lf 972886377472131142) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 9372026965513663807564) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1044959922079203408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422740499) (lf 139646432821253) (lf 6051252716781923729434) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 981883680853491758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765561280206010400794) (lf 9371981942711529554020) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16443580633) (lf 8117360102938608271372) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214813717) (lf 102263641767994) (lf 87967238946848) (lf 2214813717)) (node (lf 12819308721) (lf 918833285265195060) (lf 12819308721) (lf 12819308721)) (node (lf 6510288929) (lf 1022408384944848918) (lf 6510288929) (lf 6510288929)) (node (lf 3506477) (lf 8560009904213916385294) (lf 3506477) (lf 3506477))) (node (node (lf 95119098552483) (lf 123154362794068) (lf 972874282441343024) (lf 95119098552483)) (node (lf 13758980235) (lf 1144040757645852726) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1022424878693253158) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 693635710502256660) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13624254603) (lf 963864884028997637) (lf 720658410059857942) (lf 13624254603)) (node (lf 25841409253391) (lf 94563637575724) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 1026943867054456910) (lf 51132995510293) (lf 51132995510293)) (node (lf 974947) (lf 7674485122781442850828) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 747682206847385626) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 1008908577555300398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869901) (lf 124803965763596) (lf 6241869901) (lf 6241869901)) (node (lf 761917) (lf 8117504218126684389388) (lf 761917) (lf 761917))) (node (node (lf 4093812749) (lf 1144016568994218042) (lf 747687702123823140) (lf 4093812749)) (node (lf 55531042054213) (lf 8855401024664405458996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 1022405086678351898) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 7674638246268285353998) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 1026938371845161046) (lf 936849882932019256) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 981886979388637242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958115) (lf 1022438073504071728) (lf 1958115) (lf 1958115)) (node (lf 3359079) (lf 7010501419716539875348) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 1138821) (lf 3539303) (lf 6789149498030877360148) (lf 1138821)) (node (lf 1035920284480454790) (lf 1144031961552699397) (lf 8117423177522647384120) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 1144016568389894202) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 138001057808440) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 1008900883591462956) (lf 8117306065240637866006) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1080958476085542956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400518164) (lf 1080989262411497550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 1035926877187244037) (lf 7969786158045244817434) (lf 5838921751)) (node (lf 1515701) (lf 963882476215304238) (lf 1515701) (lf 1515701)) (node (lf 6510321741) (lf 1022405085873045518) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 990868890144440332) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478164998020239933460) (lf 112159112200268) (lf 792723700679311396) (lf 10478164998020239933460)) (node (lf 918844288368394372) (lf 8412724202890844700724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1022424877887946778) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 7305739393590442262542) (lf 3211577) (lf 3211577)))) (node (node (node (lf 172037) (lf 3473779) (lf 8117396136133673811988) (lf 172037)) (node (lf 12416524455) (lf 1144037459715145824) (lf 972885277557686332) (lf 12416524455)) (node (lf 43435743043599) (lf 8855473085556978401338) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177933) (lf 16845094972) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174434898054) (lf 9060139054) (lf 7674674279463350894614) (lf 79174434898054)) (node (lf 1466419) (lf 1008900880974069804) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1080989262411497556) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 8117243009348296425484) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 9060384822) (lf 8117423161029972967450) (lf 5973155865)) (node (lf 1126004372998078618) (lf 1144031961552699438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001999) (lf 1130524462279262222) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 675618013457858574) (lf 3383707) (lf 3383707))) (node (node (lf 4228079631) (lf 1144026464464650316) (lf 792724797909237798) (lf 4228079631)) (node (lf 1646665) (lf 112155823800374) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1022424878290599968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 7969885230639977381902) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204805) (lf 3408255) (lf 882786897133862932) (lf 204805)) (node (lf 11611234443) (lf 1144046255204073477) (lf 891817186132803646) (lf 11611234443)) (node (lf 123709085556881) (lf 8412679180088710447180) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 123154228576302) (lf 891795195900248086) (lf 10805715087)) (node (lf 33538661720085) (lf 8412724198492798189612) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 8855446081551400173658) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 738667308729532428) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644179) (lf 139646432886789) (lf 792721499374354464) (lf 3959644179)) (node (lf 4228341815) (lf 1080962874132054068) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 1022424877485293588) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 693632414249074702) (lf 3408159) (lf 3408159))) (node (node (lf 123156108083344) (lf 131950455947342) (lf 8117423167627042734118) (lf 123156108083344)) (node (lf 14564270277) (lf 1144031961552699446) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 1130511269615927332) (lf 16175145191) (lf 16175145191)) (node (lf 3424597) (lf 6493929535256949604372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 810742499986800684) (lf 8117261029244364079126) (lf 1253521)) (node (lf 130304007577741) (lf 810742496161595436) (lf 1044949469739335760) (lf 130304007577741)) (node (lf 14698602707) (lf 126450682986574) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 1044959922616074328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 837768495797583924) (lf 7231844337501482516506) (lf 10403111059)) (node (lf 34638441930775) (lf 112155286749230) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241050) (lf 1022399588180606988) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 135256306679992) (lf 936825693676208140) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4093861909) (lf 1008908580038639674) (lf 855771896439357472) (lf 4093861909)) (node (lf 12752191648) (lf 981883680853704756) (lf 12752191648) (lf 12752191648)) (node (lf 123709622460577) (lf 1022424877619511318) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 738668410522861582) (lf 3457327) (lf 3457327))) (node (node (lf 125905692598437) (lf 126452897726548) (lf 7674701315354766327856) (lf 125905692598437)) (node (lf 51132458688581) (lf 8265060181606887161914) (lf 51132458688581) (lf 51132458688581)) (node (lf 909387) (lf 1022438072832983078) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 6051252713483388846100) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 8117315071340380995604) (lf 1138823)) (node (lf 2751782949) (lf 1026940570868416602) (lf 8117504242315940200504) (lf 2751782949)) (node (lf 130306155323533) (lf 9371909862027747311674) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 138001058086968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5167751181) (lf 1035922479140667397) (lf 7231871356900223533078) (lf 5167751181)) (node (lf 11215841098488869093392) (lf 8264979109117012951084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1008923970718318676) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 1080962875541815348) (lf 828746997858500634) (lf 963853893275631750)) (node (lf 1515673) (lf 119852807864366) (lf 1515673) (lf 1515673)) (node (lf 761941) (lf 1130494775464869902) (lf 761941) (lf 761941)) (node (lf 140204511707326) (lf 6124985643284297842702) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2214813711) (lf 963882479503720524) (lf 8117396144929766834212) (lf 2214813711)) (node (lf 1630279) (lf 9371972909123995729972) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 124804905287706) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 936826793187835918) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3449251) (lf 936830091722719252) (lf 1220741)) (node (lf 15637749925) (lf 1080989262411497477) (lf 990900775847247932) (lf 15637749925)) (node (lf 100949364644900102929432590) (lf 963882476215320652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 1130512370872401982) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 112155286683653) (lf 891795194289553430) (lf 1187857)) (node (lf 12550840499) (lf 981879282807242796) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 8855419057754612645974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958549) (lf 693631312455745548) (lf 958549) (lf 958549))) (node (node (lf 14563877015) (lf 119852807667717) (lf 7969930273233320935450) (lf 14563877015)) (node (lf 33539064504365) (lf 1080987063388209198) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338127) (lf 675621314609987604) (lf 6510338127) (lf 6510338127)) (node (lf 3260681) (lf 7969669057857863204878) (lf 3260681) (lf 3260681))) (node (node (lf 6375530511) (lf 9060384846) (lf 828753594928267302) (lf 6375530511)) (node (lf 7047028807) (lf 1080976068271767606) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1022438072430329888) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 7969930266636251168782) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 3539327) (lf 8117504222524730900500) (lf 335889)) (node (lf 33538393350181) (lf 810742494416715820) (lf 990896377935134782) (lf 33538393350181)) (node (lf 1080987069898653896) (lf 8265123241897275113548) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 124807858077766) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 125353386082350) (lf 936831192174034966) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 8855464070661142249516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272217) (lf 8855473103149164445786) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 7010510422517748121612) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868939) (lf 918836587491065914) (lf 8560081971703559094304) (lf 120409073868939)) (node (lf 8523341883) (lf 7896044232040197341236) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 1022435872601735188) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 720654009731645454) (lf 3260709) (lf 3260709))) (node (node (lf 12013838499) (lf 117653516222469) (lf 936839988267057190) (lf 12013838499)) (node (lf 15638143177) (lf 1035951066443415606) (lf 15638143177) (lf 15638143177)) (node (lf 16175145189) (lf 137999715909668) (lf 16175145189) (lf 16175145189)) (node (lf 3408215) (lf 7674521155976508391444) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646745) (lf 837764097751072812) (lf 6789122477532624715798) (lf 1646745)) (node (lf 8707655931444491223180) (lf 8264952087519248678956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1008923970718318670) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 5460875833932270125068) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 98964972617780) (lf 8117288053041151606810) (lf 14161240211)) (node (lf 34638307581975) (lf 131948911968302) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 1022413881831981068) (lf 1810525) (lf 1810525)) (node (lf 134155989614776) (lf 1044912086343712780) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6241624091) (lf 1026922978682372154) (lf 8117504229121800667168) (lf 6241624091)) (node (lf 4765294659) (lf 963869282075836468) (lf 4765294659) (lf 4765294659)) (node (lf 123709823778976) (lf 1130517865746268182) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260721) (lf 7305658328797149446158) (lf 3260721) (lf 3260721))) (node (node (lf 8412490009117514285188) (lf 139646433132549) (lf 8117504237917893689392) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 124806381404208) (lf 614443) (lf 614443)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3539307) (lf 7010555462912068419604) (lf 1204363)) (node (lf 3288670245) (lf 1144034161046044762) (lf 882809985133166652) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 9371927876426256826426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 138001863180348) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 1080958476085460999) (lf 747680007824130070) (lf 774698310208405636)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 1026940568519524436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8559955859918876213260) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 102263507337270) (lf 855768595756974106) (lf 1677910037)) (node (lf 11584834534455804051498) (lf 119852807913518) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15034196186) (lf 137998239236110) (lf 15034196186) (lf 15034196186)) (node (lf 925793) (lf 7674512145478718750734) (lf 925793) (lf 925793))) (node (node (lf 4228128791) (lf 1026932874152804428) (lf 990882084149493796) (lf 4228128791)) (node (lf 98531217821732469624815622) (lf 918836583665713206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1130493677161185312) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 7674701296663068655630) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3391869) (lf 1044916484390223892) (lf 188423)) (node (lf 1400875) (lf 1144039658604183652) (lf 114355518177340) (lf 1400875)) (node (lf 62128917192783) (lf 981896874993287244) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 138001460740158) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 9060335662) (lf 82469680807958) (lf 5435957263)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 6493974566855176880140) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 125353386082358) (lf 8117540254620284813338) (lf 12416458905)) (node (lf 4094124077) (lf 1080990361923141678) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1022407285298987028) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 5903651735997144842254) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613844508686) (lf 123154362794062) (lf 855775192826740774) (lf 10551960982613844508686)) (node (lf 5973352521) (lf 139646433083446) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 1044959918857977888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490127) (lf 972855591146553358) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 9060384773) (lf 972858889681436692) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 94563637510188) (lf 990899676470018116) (lf 90673421238059478307651620)) (node (lf 1080987069898621072) (lf 9371954907919625748556) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7583965233) (lf 1130524466708447312) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027202705) (lf 131948911902725) (lf 990874387702579222) (lf 14027202705)) (node (lf 828761849185206420) (lf 98959670804526) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765570287955625001034) (lf 8855473106447699329120) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16577798361) (lf 7010555458514021908492) (lf 16577798361) (lf 16577798361))) (node (node (lf 119859250946186) (lf 102263641718842) (lf 936836688792485920) (lf 119859250946186)) (node (lf 8523341871) (lf 8486340042399976734772) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 1022405086409916438) (lf 6510321745) (lf 6510321745)) (node (lf 3391789) (lf 7969714093854136991758) (lf 3391789) (lf 3391789))) (node (node (lf 55528894275619) (lf 119855827861588) (lf 8117396151526836600880) (lf 55528894275619)) (node (lf 6107553867) (lf 1080989262411497526) (lf 6107553867) (lf 6107553867)) (node (lf 16175145161) (lf 137999849848870) (lf 16175145161) (lf 16175145161)) (node (lf 3539287) (lf 6125012668180596998164) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 94563234840581) (lf 7674566193072293806102) (lf 9597722763)) (node (lf 34637904994343) (lf 837764092583657516) (lf 34637904994343) (lf 34637904994343)) (node (lf 51133264076869) (lf 1008926169741606990) (lf 51133264076869) (lf 51133264076869)) (node (lf 958563) (lf 639588116927201292) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 963869282075574277) (lf 6494001596149522546714) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 102260219002926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294605) (lf 1130511268005314572) (lf 51133398294605) (lf 51133398294605)) (node (lf 958557) (lf 882782499087351820) (lf 958557) (lf 958557))) (node (node (lf 4093911053) (lf 1080966174210916410) (lf 972865486751203360) (lf 4093911053)) (node (lf 14161600707) (lf 1080962874132299828) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 82470016630806) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 792711603769704462) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 1008923973335646294) (lf 8560280138883256778800) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 1080966172667134010) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056429) (lf 1130512369932877872) (lf 2056429) (lf 2056429)) (node (lf 3457381) (lf 8560009907512451268628) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 8560081965106489327636) (lf 1597587)) (node (lf 7046832169) (lf 1026943869403299936) (lf 990896377800671292) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 9371954898024021098554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 138002668585020) (lf 893005) (lf 893005))) (node (node (lf 1171471) (lf 98959536537605) (lf 8117360108436166410262) (lf 1171471)) (node (lf 132503030833297) (lf 8265060173910305767468) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 1026943867054456916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 8926117942) (lf 990876586591354906) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 981902372551442478) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 1022425976594284558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 5903633721598635327502) (lf 3449251) (lf 3449251))) (node (node (lf 6375858209) (lf 1080976069681348684) (lf 8560172045895129923620) (lf 6375858209)) (node (lf 1035937878814244998) (lf 1026922976333217846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 1130504672277626912) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 7305793436785970806798) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3506557) (lf 855765299369590804) (lf 1237127)) (node (lf 3959808043) (lf 1080990363466727526) (lf 120952588042300) (lf 3959808043)) (node (lf 101553901350691461164236816) (lf 1080976068271833164) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 1022435875822960708) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 117653515911173) (lf 855766398881218582) (lf 3288604689)) (node (lf 33538661834773) (lf 8265123224305089069100) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691760790363645214744) (lf 8855473100950141190230) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800679) (lf 8117288045344570212364) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 131948911968261) (lf 6789140497428692369440) (lf 1269787)) (node (lf 499765) (lf 98961281433652) (lf 499765) (lf 499765)) (node (lf 69825364418639) (lf 124804502355988) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 7010456380421731205134) (lf 3440925) (lf 3440925))) (node (node (lf 270353) (lf 126452763508814) (lf 91265773830182) (lf 270353)) (node (lf 14027399367) (lf 139646433132598) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960214593576) (lf 137999715631140) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293521) (lf 5682272796012252938260) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1187973) (lf 131950455947269) (lf 693636810013884438) (lf 1187973)) (node (lf 97318390292621) (lf 1080958476085477420) (lf 990900775981645894) (lf 97318390292621)) (node (lf 6107603027) (lf 117653516222542) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 1130531063778312272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 139646903238702) (lf 6493974574551758274586) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1008905279020367918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765570287405265141786) (lf 9372026978707803340900) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16443580601) (lf 792710506539778060) (lf 16443580601) (lf 16443580601))) (node (node (lf 2214813709) (lf 963872580610506757) (lf 1044923081459990560) (lf 2214813709)) (node (lf 12819308705) (lf 918833285667848244) (lf 12819308705) (lf 12819308705)) (node (lf 6510223393) (lf 1130494776001740822) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 6125057700878335901710) (lf 3522861) (lf 3522861))) (node (node (lf 99517145063587) (lf 125351037140997) (lf 990888681219260464) (lf 99517145063587)) (node (lf 14698504387) (lf 1144046255204073526) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 1022425978204897318) (lf 893027) (lf 893027)) (node (lf 3293529) (lf 7010456383720266088468) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10403045515) (lf 963864887183458348) (lf 8560009908611962896406) (lf 10403045515)) (node (lf 34637770711055) (lf 963864884029079596) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632900) (lf 1035951066443415630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 8117206980551277395980) (lf 974931) (lf 974931))) (node (node (lf 98966046916740) (lf 1008905281503756340) (lf 6789194537325686030362) (lf 98966046916740)) (node (lf 1405154423445192728) (lf 1035930175722176558) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6241869901) (lf 137998105296908) (lf 6241869901) (lf 6241869901)) (node (lf 1711431637323710524) (lf 936825694615896076) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6241296397) (lf 112155421147141) (lf 7010510435711887654948) (lf 6241296397)) (node (lf 55531042086981) (lf 9371909858729212428340) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1130491477735243802) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 8117360104038119899150) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 1035945570965700694) (lf 990893079265771576) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 1008908577555513402) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 124806381682736) (lf 2056431) (lf 2056431)) (node (lf 3408231) (lf 7231862348601457147924) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p32942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc33585c70dc6233c48280d104e20c1c19c939d16a924161838905256625b41998902920b25bc1998904919f388c50f92c71bae3504516893703fa233a6a0ce2325664b940198d411c2e11ec4f04a1f8de2035422683691b46287c2ae8cd4941f035403949fda7362e1c34686950dce17642eb86e9141e1bcc37882a3272a4e2438a9397098e389c29a89fd13f601ca507d39b170e17fc3378a0f037a0db29cdcb870d1a1a5437385d90bae0ce42ff86f512de25b49c880730cde03541b64b879986173c5c34cc38d2a1a34372813b0dcd2e1e2ff8cc30cde0c3c34a868d0dd2133c09c8135053a1bc4350868d05b62e1c030806d0dea07d49cd8333273b0cf45484b87971e1c545c3539b8d421a3416d8e071b46350470f8dbf0abe0b145c353998cce0db2661c30f0d2a1a3437386e90cce31f609c836c941f1a3434a86e70bae176437486f30de2199c50780d5089a11241b58a1f199a335427985151b61287e38a8a1e941f1bcc3789389141a1c549cb84c70ace31f46da4a0d941e28340394c7d8a6a14e46384a1f86861bcc37a8c19143a287c6618073089231f4629853907ae187c27e814b25794e5e50e8a1f00e54e565078a0d27054e4e46788cd27054e464b7896d27054e3e3a6872aa71b4a0c3be472f8986014c39787dca7171cb441687baa71328dc51c8072a70f04ec03941578de61bd40aac15502ad4e1626384ac82ab005c0aa538385460a8403953818232049c24c537f86361e6426f537d88ce0ddc1ce537b842e076a9bcc2ad02964a2426c87998f321e743f553778de21b44325870aa6bb1b249ae5375905e1f429a8d3510e154dce3f787b6a6e304ec118936f81ae01ca9b6c79d0f314dae3c09369903e200a984c5f126121e52983c349260d4d9e1568347062d4d969508834a6c7052c29284daa61f15dc98753618192029a9afc6050d4613aa9aec10705ed4d6e1c985a0a4e30f24039526f8dea49bc1959271056a0adc99353598e5e014a937c6f50c1a0924125926ea6af20b43c447df8fbe1e363f6878ca6ab050c26c535388ca1262393c7270ea94cee37a864926754d4634d8324a69f204c2f8534d8c921c229a5c3931f554c8e37a86a7056a0adc99184ec906f1bd427386a706591c7638e8836a66f4cdc3e847e1908a1f829a4c64325614a7e37a814f07c24a7c9a3c6f50496053c195534580d601bc0e353438c921c3a9a0c0a31f714cfe0738112a67b12dc24c533b86b21c3a258c6f50da60d6438644ab89621a64255533983fa471a99bc82f10914cd62bb85a4a6671b4c38453319de605f4910532f8452088c2cc42058afe160c102480f8fc2203c26b86830be14cb6393880f0be14cae37f85f1106a211440747e98fd249cc95847238e461fa2994c8390fc54c9e1f09322a64b021c0a6932387be008a22ac4550fc54c8600f8152a63f4c64424531d8b02160c01147af903e1eba408c62f25b513de22f84f709ad1e462be862d25b51da62bb85f110221c743b187ff108e0a242d284290e0d1c862bb87910f2a1c7439087630ffe204c14485a5084e17c2392c7250ed14c6e2d187658eca4c664178800a62f08fc141531584720a3414153138c0617cc13653118c0617fc192530f87261692986c803103e1f4a985c70725f60a0a984c81f10254c1e1568316a60b08fc156831ea60704bc086530188ba125a8fcc6570ca247e297fc7e1108a20d297ec81f0ecd4bee3b3881f10954be60208202a5ef1c4c53a52f585fe014c3c5872f90321cba979c371073d0b860188223039a07c216bc2d70d260b82978c041044a080a977c46709cd039607280e30d514bb61578324a5d700bc35d8100a5d30efc22952e78d361a9c25452e5805e04cc03952e38afe16b430752e1839a07ba96ec04325b94b7e112822304d94b761ba839ca4d749ac1d183bd077e105296dc6f5048a183a96cc041044e01ca07cc0e101f14b5e10e82faa5ab038409980f8a5a7010c1e18072a2e7194c32b9172a5a3038416980f8a59f025c04c92cd8c5e09b204bc02d012d1d36419874ca58f010496352c984464b22965c35f06c64762964c041039a081a963c207001601ca962c041044a08223d1c8310f454b0e2208072a5830c7c0dd92bf8f2220e43a352bda572136c18c87e10cf64aee39388350dfd4ae63c787970e4e1c8c41a87e909b2136c33c92b78bc21bfa95ac34b014606da286c1d906761432959c30d061e01ca958c6c306aa1c1a957c3cd00e54ab695586ff106a1c9c3c78821062e17b434452ab8bbe178c34483172553209441787928e3f037c07f450d8a1a0dfc359808f0aea16343fa871f0eb21eb494085ef07f54a9e03384d0902b1ec42f8872310294a9636784c909514a8e23386f309da0f7c1cf52a1908a1e3a22ac71d108d113e227806b08a94a7e35384eca4db49b4276529da42e3b941f7921aa5371bd41228328a503188c940527d8aea1ad430e927ca5330abc16f52978afa165a94ac6f307b613aa949c71519c14a461a78141251f0cd411d831aa51b0c1c16d528b878e1b92944c14b063d4a1e08381b4a50b211c941c8390f214a06047825ca4ff0aac18b527d83b2163293dc45f09f2135a93cc371077a1ae41c5527782960c6a93ac845108549ce391884ca4e313ac353832aa4df13ac936c46d08de008a935c3750749) (ReplayFast.packedGroup 6 0xc1c16b4c7d853a09d262bc5a319860c5a62ac6030cdd24de97e8794919f4aa434448878c7e1b1c0fe931b050d1d864228760910b07646de470b8c921c2a441c02f0066402c820859f2091203e01680310cd6180c1374427847218740ec84268e73191c2d946a18d9e131c37244278d7e19041a981fd1ebe4604213876889fb15f427e460b900220bc3d944fd8d72173c2cb447388e600b40188033110e16e4467860b0c121ce4333826f09fa111420e84ef0de220cc30c802f00621a8434688830a530c1c16e44fd8b8e1bcc37886f5101e186c2dc85750de61bc437a86ad0a5213f2441c6ad0aea1bc43c3833d03b21bfc5b1858a90df207c3fb480f8aea269c4ce894f10e6264431d823b0c321ab419b898109fa14e41eb84f92576203a39cc473005a00cc44385c70b72233c2ba86f30de218242ff86f50cde106430c86ad053a1ce427e483391361c54441478792261c5447f44fd92b621ec4c389f113ca275419b823b0c760f5427e932a8e731ab437986f10dea14a44d3899d129e21cc4c888b10d7e0cdc27c845f069a4ab4156891a8a531ab430c802f005a00c401985750d421a341bf850b0b1233dc6a48dc70fea20bc41d86ff04aa0b1c16f886488e7221c2ec88cf126e1bcc34a85ff0d1a11cc337886f119214a414e82a327064acc08a86e91b3e04bc26781351ab234d4442802701b6365c10c82c506021e1c419873901ee143c28b8db096ab18ec2d0472d905a1cb40294789887a4e2c02945298a52233c443847310de17fc33785c70bb216e449b86950d1a193c14e82a327064acc08a86e9096a132c09784cf026a22143c486f30a2e381c37e8e0c910b1614350868d05b607d23c4c6f30d421a3416e87891ade35346e580db004e0b1410c83010f0e20cc39c80f70a1e2d523c4c55f01821e246ad81991b9d1e262c285750de61bc43c483ab076222141628b7b171a2e045c484650c7614d45c348859a92352c1b8838a8f130864014843d0f7620b43c4872d0602014c0ec888498a3014c9c781da96c71fd4417883a8a53233c443847310de17fc33785c70b0a24dc37986950c121a34151938325661ba426584cf074614a46b08e5b084634ac054801b00ee0e2c20c85151a1d23264fe88c90dd12d5628b8e56943f133c03948c9826e2322437c5ff10de19ba496c63d0d8e4d6c3ff82ed104720e4411868890df00f40218041007e17642c2886f125a387c7038d171bae386c6b282e908462482496c0130d421bd4346829d03de0b6462a486f8b8e1b8c4374893892626ca437c69f007e010c34a84af00261bc437a8307053a0d7450f8893125a21bc5aa8e231c36124c6b2486f8de21bd44be886f1232239c4568353067a384a239c8cf110e17642c289370d2a182c37a868d0cce31f4374847318a2004c18381f104da2d8c62acb5510de0cf44734b5586660cdc433492d80821bc437a8a0912c624b45aa88c296c71a7c01f8695008612bc020803d1c46345c6eb8df11c362d8c6b24c518d2a1a3495986e896c709e424988c28fb71f6c419873888e71a543468937119e221c63e86e90d5a171c2c286f30de21bd406a844d08920e3428a8c511cc6390c6d8855d1bc211cc1bf8c5518ae2f9c35f830716c62eac155833306924ab26f0c6f30de232546318ca50a72343a6b5c3d307f135862948e509abf0ccc5474d2194ea0ccc54b4c7d8de631f406a844d0196112428a8d0f18a2349c0ce8db09a1f39ac628cc511a0713cc7154c7d8dc6199c2ec8c7d099e131c6ed92d3007e00f46878d211ac235ec6818d6b04f210a445b4d21807a37846908d5f1a5537866878de11abe383c7138e009abf12546af4de19bee389c7044d5f8de61bc44d98a090a7227d2687c041007a00fc6878d5f1bc237ac24a8429136531463798c51189f32542858c4e98a31bcc37885070e2a31421bec37d25e938ae27e84f9187131f634f869518fa00fc021805909661342713c2e904f2229a63ecc7d00e514a637885291c2f385c28f85210a4631d270bce17190614cc65b4e178a6a14e463745298de61bc42948cc9195b31dc29f8cac8a531bcc37885291962149c63d45298a5214b46364de9a6ae1db26edc4cf1b8711340394dbf905e1dfa6d1c6b51a8320bc41286888eeb20e43ba4b55869a2d52661d3690f292e1e3628497261a168239ac8330e6927f609c88c981a601ca443c8cf126e17fc33586690d1a1a5437386f5110e00c4183829d06ba27f448588c911ca21b40ec8dc293fb00c40198e2b1b7e161c70b48c98dea232448588ab06a6245a485c33706662192464c6f10dea226c19b897a910f035c34686950dce08c466186e50de21a742ff86f500e64b6400980430b660c1c14e835d143e224c4fe890b110e252c4be834511c1221e37e86f50e2a1c144648de90ac225a419b88869193010c01e8e6d0b3e3934690856104fe2322485ce391bb6167c717489392e62914485893d11260764199834923252d560fe8dda919f24dc34e86950bfe1a345c388cf0b9e19ac33485970dce166411880d7006601cc0098a1f84620c1c14e81ec93fb38ac6eb859f1c35233e49b85ff13fa233c11885d90cd524de34a85ff0d1a175c334890587961b92467c9fd170e233c37886f5120a4e44151939306ba4e241a68e12920b0a8c48248cf93fa2e1c30585ff0dea)) (q (ReplayFast.packedGroup 6 0x1dfc4418643053a203c13785b9046e18344718db10f1e1e54422881f0fe220d440985890dfe17c41f384ef083a246a471c5a5122d02a623985a51c0200cc27e80550016018c1a188e304061ce405488a1120623944848619047e0ab418b81fd0d8e18fc39088ee81530154031800b08e6169470088e304061ce41a1803309fa365c31080a9119a25b451582391b6207f4363863f0e4226ea213c5b90cd502a623985a51c02238c6cb82a9068607640548dc7115502a623985a51c02238c6cb81d90aea002c00386210d62015403182030e720d0c02f802d001a00c40198065047237dc6d8878f108a1fc43aa88351bd6163412e86ff0c02192427783f301520e7c20e899d1302109c4d34df783b21ce470080311bee25c26cbc05500c6002c10187390686169401984fd1b2e23344b68889145636c414e857703fa1b1c31f8795101e207c2dc88030b45365e15486b106861694016803100661864703886311560a7413782370c1a0c5c3c78845106a1bfc27785111b2d381e30c857505521ac402a80630016080c39c83430b4a00b40188e070efe220c3618643053a203c13785b9046e180c3378e0f088a1da46d8878f0f2a1e4c422881f105e1fc441a8813104a162437f85f10d120f9c23a89868ed3190c3618971129e25540fe83d30ed1383e32186c30aea383c6d887950e2a207c51188031c4707f42d14e0f8e2a259a703c6cb2699367e0fe8d9e9c0300b40188c7d1216239419e886c9baf047c97a48439b621e3c42288351085371e11d83170f1e211470688ba9a6b08e40ec85750d6218842778dd71a6a0aac6d8878f108a1fc43aa8e0d0b1a09741f989869a6b253c285895a8e4f1c9c3c748e38b4a238a441c03309fa218c43688891b621e3c42288351105247e2a2870689431a4425086e891c7238c1a1803309fa1ac448b8935114a36c430c878f108a20d437f851109de247c6e3477f806613f451b889b053a203c6b285b91a6a290a2d2c5a50a531aec15785288b4b0154031800b04061ce4018802d1be200cc27e877f268638042d28e07067a2284489890906a607f48bf82551d9d381e017803110c6226c432889106a607f48bf82c72011169602a80630016080c01680310066169470386c31c1e228448189090c8608e41a9857503fa47048bf8ecf0b0e09442d187650505383e02a80630016080c70788cd14560d4c70fc1fd236d383e0ec83551c1300c48c94e078062237c4898a37148607640fe835122fd1696017802d0062218c44d88651112224432183530d861ac430c81fd22fe3b3c80485a502fe1bfa700c031005a37c402a80630016080c02f8007126a238c4a488a510d618640ec864304720cf47008257014a0d5c8bf82791ec5380619e81d90d5a18642ba87590ebe20bc3ce87f51082205c2c686ff0be21c5427783e71262247e6eb891a8eff0154031800b00c2080c39c8031005a37c401984fd00be0024003834306b202940868e01123e1b0c3bf8e07067a22844848643047207f470490811ebe3b140d782532615382611c8643049e09549858e9d035e39ca703c33f10c91dfe01984fd00c6002c02a8031005a37c4101873906b238041a18e09119a240c4448a2b04720aa40fe877f1087383c4f0477f8c861b0c41e883b106a207c41788450ece1dfc42182891c0e0bda707c6210d621bfc38a84ef0a1628746eb89969c1300cc27e8063001601540308031005a37c4101873906b238043618009021a0d0c30c86ad1c12383c45089090c8607f48be8e1f103e20f470dce1b11e9387e11c8575005a00cc3b388030506168c12885871da1386e37f878709de142c6eb88ea9c1f1b0c1a18031055207648be8e0f11a6190c70f86cf1c3627fa70fc6ad0c3215d47138e1f108a208442186890e0e116c2a18e229c4f1ab42ba869113ca3834422882110861a24383845d1c4714c44ff93851445383e15486c3068600c431d81fd1c1e1b3c4608e1b820e4212707c6ad0c3215d470d8e1f108a208442186890e0e116c2a18e0e9c3f15d43f887730b160b242dc82f90dcd386e35685750d2222ec70688451042210c344870708ba383e29888c1270a231a706c6ad0c3215d43f88773106a1634167847d0dfd382636183430e7200c443188651122190c0fe917d0b4a220e704887a8b4b0aa42ba883d1076207c41788030efe16942d182f3071e16e42c382c51105382635686190dfe20cc277850b1bae21ca48fc031005a37c402a800700be029449a88e3114a21ac19e81d9123e028c7b04e07835e1c1a700c05500c6002c101803111be244c51b89491136290c19e81d91bef07f48be47398afe1ce26f8c29d048a09ba6f5c5750fe21d542c582570b720a2c3354de1a3124214174917c8ef31de43adc81f0eb5375e0168033088a107a6e7c3d724f5372e0b28d7c9b8f14244984db1847e49fa6cfc1070726424239cc5c70d9a1ce26cbc41d116135be14582829acb171c323866a9ac3119429a84d89ab335649114d5b903e1ed26acc587242d353611f83169a97352475c816521c535260ae81711d5d34d630c85750d6200b4019897b1a6a237c11f82ab062e0f443c788450fe220d42c486ff09de0f9c20e89a69a6b25ec46f823f05560c5c31f93088a5300bc01885289a2f08fc1a283169a1f159c0e347f785921fdc40f877899ef) (ReplayFast.packedGroup 6 0x3d7e01e93609deb010c9be4ec58de24d0a74ec6f1269939b637893329cc7088c97c4e5f8afa4cba72bc04325e5394601f933e9c571bcc9774e278dea4bb2421c22325c1209601792d481f300bc07c42078082081a105c04104150e8602183a0874b010c1d2439f80860e7a1cec04307390e8e02183a28e1b1bc4386470f8de21c3a384c6f10e111c4637887108413010410441ef806207ba274c6f309d1139e37984e6865b1bd419644ed8de613b2272c6f309c913ae37984ea813700b404d4099805a02620e9c58303a50de62c0837881ff00bc07f40fb805e03ea056c03d015916de2bf85b68e3f00bc38f410f807e043a089c03f0225044601f8110815700f405540a7807a029a04ec02d013903f601780fc821b00fc0864101805e04022ccc57d0b31166e2be859a8b6b15fc2da45b38afe16ca2d8c57f0b6107b601881ec83eb00c40fa41f1806207c20f9c03103e50e260198388870f00cc1c3438b80660e2a1c6c03307190c9637a8324864f1bd419343298dea0ca2195c6f5065516762be859c900700c442144fd8c4a13f2400c6f326bd08160208204820b00cc93c40dd81ba04123dac337047917fe29b823d82964ae493b40dd81ba17cc72140dd8be62f6c5e28aef17be1d9c425881f100618fc38a8bd106da07140fc80dd1ca208f20fcc6c50aee4d6c5da410583f2193430085ff17b62f143628aef0c7e15dc08886cb176a028c2a08393048216e49ad8801105e1ecc21885e10f0a2f5c2ed86ad00d20834082823c8f0b15dc35c86e9096a1e12120c6cb178a1bb437384b50d222ef4268845d092e1f4c40f87b508620f4c1eb8baf1796144c27241f984822f6c5e286c515de18fc2bb81f90b46200441788490ece390c5ef47d18a1e1bfa3b3c3570a8637aa0fcc76703f11e165c3845d17791d9e7218bdf0e2a389a0fcc23d128201cc5ed8aef03f2044413b82790ece17545eb86190d5a04165ed8bc50d8a2bbc31f8577128624fc1d18bb51cc602ac1c9935b1f4a3cac3fe80c3020a211497a87f1076216223b3cbdb178a1b145778943127e1bb47318e4317be150c6f58e390e2a21241c9882f0fa22ef422e93811c56397472f80a51f690e462a0934a8483395c06ecbc517b603741d18bb5047a0e4c0348209235108f65778bc517b60e8c5da80ab01460e4c7bd40dd8b721bb45778bc517b6250c49f8111043e03747318069041246cc84581051c862f7c71c8715072638aa06ec21f0b721bb425a8bc50d8a18fc2bb8943127e390c5ef83570a8637ac71c884b10920ebc1c8881f105e1d9c3e88825177a1abc22e868909324e0406e92f505fe02d43c28289106208f412087198e320012715c0c31c55398e5778bc517b60e8c5da80ab01460e4c7c34e5b87262ed272bc5b915de2f145ed859f0dda390c5ef8e3986ae38e2728c5b90dda2f6c2cf8bc515de09dc7218e3917bd393606192f49c871bc436587089c7312d436285431bd6212441787d126022ef2717c9370511389e7138bd09c570eac3c440a5814a0204041860e9c4f07141b64377874216041bb86a89c4711a423580229c37386c8ab855b22b1386e2af855d24651ede320842d0e0e49cc3db437586ea0e7a707c68f0d2e1b92704c6430a8a028c95892fb0511381e35c85cf0dc9380630e81d904ad1bbe3778df7808612aa6f5c63f1b8f1afc3834d978b06181c0f8826e8b2f1ae494585969a6b1b3c62bc4ad0d221ba2377c6cf095612b41bb839e8ddb1bb434586ee944727542b94a1f87820f1c1bc49d5899a287a4c0c15d02e23aca472c12f025a1ba2471c4cf0ae1220e441817502f23a52441d05902e23c1a421c05b002607c2409c4cd0ae1203e8288f1b084641323c7cf471e360594740477fa1de41ec0d08f588ed3003c00881528b4b411489581651de902a6017803119ee02a226ac86b10c60d1443644758aee18fc3638e2284072244435886310da15dc31f86c703fa08fc62b40a988e6169401984fd1c0202a49a182031142240c47289130aea1864356823f0c861e1c23a886509aa20d4422878f2521135601984fd12061ab430c8e1a88eb00b4018829d04de180c337844511de23ac28883d32655080e23980a926861694700803309fa11d410188cd12da28dc1a68842840711cc2d28e01015211d49a180550016018c0ec87690406135445588df0692382226ac4d504721ce40ec86210d6200c48bf81fd148625c438a930714461e3c69a92ba8ed311cc2d28e01015211d40ec93430ed222ac46f834f1c111da623993430ed226041a689488ed307647008e0888eb4d0c2d2803309fa11d4466896d111228dc14e880f069a190c6b285b91b6228ac3ca85770d7e207c40185a303fa24d223ac6b1268616940168055001600c403185750c32238c15482030e7211d443188ab11be234c14e880f04de0d2431d85b9046e180c18b866f0f1e1e5438a8845103e231c3f88835102611142c486ff0be20f9c45844758b4a11d426ac34506a625ea23ac05500c6002c1018739055218642ba86b10b4a00b4018877f11061b0c321829d101e09bc2dc82370c061834707866f088a1da46d8878f0f2a1e4c422881f105e1fc441a8813104a162437f85f10d1213bc22d84d508ea13944ea48e3914a1694471834b268626061ab897a91c718642ba86b12686169401680310066))) (q (q (ReplayFast.packedGroup 6 0xc1c0518b47177a1ac425b845d0a06125c3e987cf1ab61f1438e882308624adc240424197b62ed406e806b177a2bbc05580a3072618f43628577096e11743578503170e125c2dc87cf0dda1b9c3e2882307821aec2408f87057a2d1a06ec0dd0dde090298dc0e7209b04b408640dd97b61bbc5e280dd176a0e8c1c98307061e2d1c5de810101ea4132377d31b01ba131c36786ef025a0434840932f803e0e7a98dcbd126362f148d48bdb176a0e8c577839301463eac05580c7019645ac2af925aa637037498d932b8e2a2f7a98dc6cf23521c345da8aef014625144a0830725660d7c1ac8b4717460ccc7c9915d0196157c91b5315838a4aca985c2350bb5250e122832a839724fc4a181cb177920161eb84650ffe201499493730faa137c21881a1093d072e1c9863d07ae119436285770d5e49ec3f387e51ab64da49ba8d41086210ac41c9335092e028c05083b9042a072c25d872b0ea607fa982c465096a125c5de87cf26074ca493d52fb81462bba97ad3750fc94ade15f92b6a5e71dc439552ef826603f2976c70706ae2bba970c2ab06314b7e07682b90032054296ac07f01594b4607280fc9ea71cac3b882929c13186c70448e383d60b6227bc847265213da06ec0dd1ea62f6c5da863d00da15dc96784cf178a0e8c37686c5072615042dc85db10721ae440293190dd24dcc42486cb17be1c1c0e188e322d610cc0cd842e9f4f4bfc37f4fa58c421bfa3b3c76715dd3d4e06e92d115de2f145e8806717b62ed41d1845701560e4c0518fa50abe156c7a981391f4d4b3e36792cea5a32f4406e871517be1b4c967c06d0996396e3768e5b0dd13d7e03f8f5ea58f01fc05352bb81ce0542954c5630dd9209e362884b10924da49ba8827092e16e4948c4b50dd90f462c4847f0f961fe206ec0dd07a24a445da47b7847e1eda948d1a917a214ec2a0854517962f145ef8e6d0da6180494851a98a5e2ed23dbc3390dfe4d9418d43d181ba4a8c5ed8aef176a028c8d48bdb15de18fc06e84330f6e028c1e88bdf1cda1b4c3008bbd252237c45e552a3819602aa948c46709ca13b42b091589be30f5c6f8927a9bd7356c3f347b781ba115c06a80d706d90f461ab8deb1096356c35f863f01461edc21783d107ae0f4c1c98bcb175e2f1423392338a2613928d4cbc507464d2a6f8c7e71ab610b206ec0dd1be248cc5da852f23522f42945c22b03e949fe11985daa4f3117c936c3d709ad49ae0a181b6a46703746f886d317b62bbc31f857723522ef45e886af0a0649b45eb86190e121c342fe923324d61aec5a3527385360a5c039526d977a15f435c926b8da61bc4384870d0c020d0c1ac8bb5174608fc9358bcb08be0f5c0a5927b26fe1f9c37d880ca4d708fc051846709da1aa409f82a701da0c7c08687950f2e12cc6ad8749071e4ad42af842ea4670d0c1ac8ba323830ccc37f93651b6146a636984c7210234d48c4c39f2303007c0864df197be37c48bfc54517694566256909181ce04326f8cdf101b9422e39587710529420625584a908d60432822c46709c937c65778bdf06ae2f6c6f588470e3a37c27bdc2331cb71ae42ed4e398d6638261bf85889be32ef43678bdf0e2a1abc5e884c70dd21aec35c850f168e2f5c3d9c33f0f0b186437f471b81a6071a120c71b178907e611f831e81bb2f1438d80dd15de07e45da86f117b62f14362863f0726028c3c285b90dda090425a83d1177a10c422e87b326ea125a3c2cbdb178a0e4c36586f10d8a15dc41c880526e610c41e8824104661e142ed44d5819202aa0fccaef17be07e42dc86ed17b62f1472d84d483f32bbc5ef835717b637ac4259369178a18fc0fc4ddb8472203206ec94501b91c6e2a08bb48e331c6438d44f787aa13da26ac7131c71080e26a8202925b15dc49647218c8a1c823dac23b0f69029601e80a49b2f15f46cb4b878aee2e1a6a4c44b1bb531f61a3937896ab1bcc9364981805a4b3a443c3511c11165e2be8596908b15dc44348398d8a4d6a418c6f126a120be021926a905b010c95144a18d321282415c175130120a60b98d48904f15dc5aa48218c5231f240fc6291be12076014937a903318e498a4817848a4b7a405c3452609202609992d08b1315d42c445a18aee16820edc02903b50e060158380870700ac1c14091804a0242084c037021103de01380f6840300e410041ff807207fa1cbc03b072d0e5601d83948b4715dc2d1475790721d5a3e2c8390f891fce41c87f28e63211439847fd908a1ff23e6c8450f991d1642287448f3f20643cf475190321d423a7c8190e9d1fbe40c880a8edf20643b747bd90321ef23d3c8190f4d1e9641688088f3b20b43d247838f3a1e0a3bdc79d0ef51d7e3ce875e8e971e743a547438f3a1d0a3eac7ef0fa91f2e3f787ca8f631fbc3d847498fde1d223a0c7ef0e81203640f934e8feb207c40e4777905e1dda3e3c82f0f8d1f0641787f48f371e6c3e047ed8fda20323b8c7ed0ee11d4e3f687528e3320c438c468990561a223f1c8290d111cce41386888e63208434445f1902e17c2029c73300a51cae39880528e531cac029471b8e52014a002c71b00091a0629e834f02960c64343831b0bde1a042f48707108e20e43f184de8b1715d42c5458d8aea1632286c6230a190dd60218374943f160450f4f63807e4c0a385c6f10e15) (ReplayFast.packedGroup 6 0x71aa0bc45d0e6150565ed8ce0a8270adc195541188ba1202a07c0cd013950360958110a817031c055540980f2054aa03c357280b190c383540383423d42a00c77705954f1607a82caa67b12dc22e933d0d6e03d49e253ad8d5e4eb29ffc3411f4b1abc7d253fd864e0ca434d86030e214f6e30d93daa7f70f541fd53f981de11c400d8152a7ef039c08753f584724e429f9c23f24ed4fc60ec86b50b154fbe38a8ca2a7db0ccc6d853eb869608fc94453e98bc60c729f3c5e30dfd4f960a5831ca7c70ccc57053e183b20b22551c61f15454f7e0a193dd88be13629edc37f0b194f660f582dea7af0f5c3228430a7ab115426d53d383fa4d72344c7830d114f4605183d305121c942f853cf8eda4d5c18048e38d7a238a9e3c107278d4f3626393b4a6231c34387869b26214e560a59394a7971af494b52fb8d724bea9e4c5eb09ad4e86358862127414f1e0fe9096a78b12049e1c7c50f9d4f06365870ca77f01dc01153bd8d9a16da9ddc63b273e21249584bdb8d722f6a9dcc643166d4ede36693aaa76b1b3c9d551a98d6246a29d9c3390d034ae434053b18c824ac29d7c6cb27554eb630f86fea70b0ab49c253ab8d760c1c37453a98c06389a9d3c1070726127a9d2c6c70d9232fa63ec2af06551fa60a58c7d09b217a43f453a383d61662551c62115454dae36381fd08ea4dac17953a1867a1bfa9cfc5770d8e35029cec2af064d4e6e19f8b949bb719146ed539784960ca29cac33926e54e4e11d833726cd4e46051864505094e3e39888348b2f165c24c538b820e1b2499ec45d26794e161548b58a51b1aec94653818c1a09c29bfc46508be32429bec1070d924d4a9bdc3d7014619142165379855a0c629b9d2b906314d8619c9116a6bf04bc088535b86a20d1c5805343836e1d2c3f55341867e0ce45ac532b844e0822982c06900da071a976c68b0d264c443884de9867e0d0453942959bd20a52919c141063145fe15782da9c7343540ca8fb697af04ac0864bcb867e4d0a5e2c1eb177b18b42ce4bb586b2125a5d7c62b07152bbe155831c8f6709141924703855e1aa224bc2451c4d0afe03d8096839704dc03940dd81ba4d3c5ef917f2656072c34880dd057e2f2c4138baf0d164d3c5ef86b917ae2ef430c850b06fe2bbc25a84c70f662f143188703092d2bbe35c8bd7177a1a444138baf06fe142c30c86bb168e1aac5778bc508ba4cfa577c6b917ae2ef43488827175e0dfc35d8b470d1612b425481050e3e03d4823482787b648ca3d9c6b917ae18642ba86bb168e2ef43558691265603749a78bdf098e2f14360845d104d0afe9a78bdf176a2ef427c86b917ae18642ba86bb168e1aac34986910d1619041eb92790fce1c8c6ad880d107e213411b86ff06662e8c19283430e0e2bbc36080a3178a10c4263838f0951072e06e934f17be45fc5de850f177a1abc06e86cd2656072c37286e91c72170c18387c117ae2d1c41d87b283972ef435780dd269e2f7c5da86410afe4cac36682bf1796072c5e286c1096a4c145d7934110924bb29a0c45d0f8e4dd423f8bdb06fe2f5a982d32b07b6144c2748bb515de4b549a052fb8d9a4bea0e5c6f308ce131c35484ad03961ba215fc0dd26562ed45de934f17be117c35784f924f21f9c3f2872310de1f1c41f8e39096a131c5e286c1260a2f5c2ba8619057e350271cc6cd09e225144a086e50dd238e498a92b3175e111c2b84e398b8638e430d8bd6a6574cac06e535186e60e1a995cbd126564d3e368864b0e114d3635b8d40a66f4cdc24c534b8f3a1eea71cc5b90b8638e45eb47cd86fe186c24bc6b308ba11fc3e487c310de1f342c484970b720e3c2d852fb8b864bea982c4f90d5e1b3423285c325f62f6c372838f0f9e12d498287c50e3a17842f582bf10454d0e07a8186a5f716c42da85f30f6f397c3db4827904e2e8c97d8baf06fe142c99fc0f5067e121437f87cb107d4bee5a38bbd07b6144c275814d01fe143c07a833f20650afe15386af09021bfc07982bf251a2d1a5edc6cd0b861b9437384b5061a125c1c785b10b6a17cc3dbd2f9039a16623b3c37107391bbe0a087b68b2f1f543f144f1899a172c37244c58f321a02120c22925f1072e074904c81bb072c12080dd00de2ed42cb85410a8a2f145ef8467098a39b4369860109e1165e5ed8bb50b2e2f141c986ef17be03745ed806f177a1d9c1838b4702024a9619f80f520691bbe12080dd099a2ed403586cb0e1a2bbc05580a31f560efc1e1857106be1bb22cbc24101ba13140e584670d9e1bbc9528bbd0bf20f6c1e183bd175e1b942cb86bb17ae2d1c1bf833f2455072e5e58bb517b64bec5e2853b03954bee12080dd099a14ec03786cf21022ef41df83c30ad21b9427786ab0d7649e45a3872325f620fc8d4c33f0dfd1bbe03786cf0992119c278c4ad212213b2120c4f117962f443778bc5265646a412046ef81ba01bc36784c908ce12b408680e709da180438a8e6d17bd13c65e8932b176a46a42788bc504831b2c12044f187ae2f6c31e91a901ba01bc36784c9177a4204278838f24f21bbc3f3533387820f0c37252fb8c2218645eb92b78ba6165a1c2c62b070a4a5a413c34f05561c1c41188468ecf11741c988270ecd2e1e5ef871517a11bbe6ad92fb08610af639187e2848309045ed8bb5072618f4362857715de)) (q (ReplayFast.packedGroup 6 0x55fe3178097083d55f634c86910dc94d669ac87dd098155ee038806d09a150fe077943eaaf302c476a55778c561662130c2610c1d55562109554aaeb07240ff55738022002409a83cb00e555c61e08072aa2f0344a8b556f858a0c02ab6c017014d09d61e7956a84d709ac2fd8274aad704e46815569802e025aab3c3c3073d55961e4838aaac70f0c1d0556183da533c0f8555f87860e72aaec0cd0131556e0668096aab30dc41de8386aaaf0f1c268555587560e52aa9c23500e555462e786250cd5553e03b80c50131553606f810eaa9701e44c0554981c24a9aaa3c009002201ca15cc1cf05715516003800f00e554eea9d80faaa87039407d55418756108421d445187960354228553f90461ffc99a553d81fa54ee97580e485a30b440f854cb80f601f430747df89861f7c1805435879250d2111c223299553c631494f0aa7304bc9fb5537818a025a681c02d019a01ca627cd03189e54d62818507186d54ce28785010a2230da1dcc213077154c61e185ab06e9164e2c982e0aa5f1cac3c682faaa5b039c7b152a7826a03ea3d3c06b254d00063d3935900020e52a95c62708391d9e1de8766a55f035c9575529840e006405342d585aa539a414c8291d0605847445521aa4205dc0b08ce8aa4f162c3f987feaa4b01fc98e4d939c5205846c9542d8c0e50b26ddcd371b7638141638d3caa4702cc691542d84e650b413843b985ca0bea1d8c3b91c8e0ec472e5423858e508aa90cd8302be33ca678ce0502ee33c2a8fc031005a09caa8cc6070d4a15f42c1868f04e209b4a6d9518a85b15f42c1942caa3b030c05a8d22aa370f1c1c5551985b607c269fc12901be03ea69bd5191a7e0b0469b551985860b146de5517881a0262a8ac02b005237121dcc3b9076a38f2628c1c918a1544ea89817302c234c2a89cd3f02ba360a67cc0b9018233e2672cce519e605c469f4ce582e63392a86c00f00ae0262a79c6970d4612a46998dab1b5236b4a79950d1b655446169950299cb05dc6724dd39ba6380c1088dec9ba7087c10a8dd2aa1f193c985550d8842123c62f550b82620402a84c319030e541e3a08796aa0b038407f55038afa160c70b5501802e0262a7fc5871b4d53f605f908aa9f700ec01b8d68a9db1a5c351857f0b020e7c2574e539ca653b2a7cc5ef09b953de2be858329eb08bc0f843d18c360dfc1e854f39b4e11ec6d654f1853e19baa77c57d0b020e2a6cbc05f00d2034406b8d96a9db36ac2ad8dac9ca715742af8e52a9d70a6411a866aa9b700bca6d54e9878a0e2aa73c1330201539642392830631538e2be857f00ba016c2ed54e1a9c233ec0b88d50a9c305d40bc8ce4a9bf397432b8e02920b1a5c34783cd12094cce34b868f266553762a28c6e9c2f08b40f84cad8e02385c6564e659c9e39942498d78a9b7038403c931ca9b315f42bf94d780de01b42ed54d5879a199ca69c0d708ad4a4e35e9292a6974d2c21d54d18f4e1f72a67c62d252d1e7e3cf87dca99b089c10345af8b5616bc37254cb839a07b2a64c0cf012d531e13f91a6a98b3b341778ea0a9870ad41248324a98316dc12085b0a97f16741179296a97b18bc13954bba32645f41779084a97304d407c54938d96524aa5bc0d501ae0da2a5aceed233209448f054b38c4e1124066841aa963031c963465f8cca197c30754af8a8a14c458854ad87b6144c27453238d4e4c8aa55c60d0492092c5aa54a988ca137aa53c57103860714a5185d7294b19c41b186eca9474acc03985d90dd951fe1bf947ea93b131c367949d089a112c95986e90dda1a442e383750951527630085f90ae219bc33481c32939528608684aaa93f191c2e38668a93b175c9c14673a70619c633985f30ce1526e31384450cd152662bb8838a92f04ac087549585521b24398549386b21c42a48c6d30e19523e0968110a91b0d64386548b86b24f02991c4ed07c24c8aa44c4670951521e0f09472a90b18b413854838c9239b2399c80d0e65520626386e8a8ff16241fa87b10ff151f611781f4a8f70f241c646798b861baa33ac67b0cea19e43558dbf26ea0bd424c82f9096a1ba2a3cc23b062d51de11785daa50f0d5494354758d360b62a39c2af25320b6409980faa8e307ac316826ca74709d413881e1048e008a949c62d2745335e9498cd6a8df11d40fe88070f060bdaa36c5d9015201ca687c0d51a1d51ae36e86d70d51042e00e80170216509aa34c0e528b5519e087946581d603a43545463818e029a07bc47b01b603daa30c5f30c0210629ded3bd0bb5107e20f85f9082d517e20984030c1d517615a82490655516e09880faa8b3169c1cf465b8cc2196c30754578ac219baa2ac6bd0b39514e1e185ab073d514601d8037218d513e0688456a89b0f0c1d1544b8be6180420d54498bf2183413644018802103c3075447802a01caa22c40901a2006c04c5443871a0e1c26880150baa2752a20d3690e6550fe07686a8a87b073c0f8543b8b2607c2a1cc0e101f550de7f7817d22a950d62ca838aa86701e404c54318cce0daaa17c077018a029aa16c22b03e150ae11681eea4e300cc938542988ce12b27ffc027005600a47ff4e679c9637942cf8e66a84f388c256533f8d624cfaa12c69b0d4e12b2a11c1c903b5508613181eea83f16e4376541d83fa221aa0dc1350201506609c84d100d6) (q (ReplayFast.packedGroup 6 0x15dc3b2566380ce54023a9c0e501fd00163a9800488ff11fc3e587e2acc317bc18d565f8716107ab2ec01701f5596e3a1818689bb1e4c26e96598bd635023b2c6c51a81168e14187650b45595e32586d10b65595649b9390ac9b1f943f58d4126da17b418f517b878e0e1a402c393100a526283fc3d709b93d768bd8f5d035e41faa2ac5f90c1a09ca2ccd4552c9a1662b29c01b003e0542b28c4410715593e5e292932c9b0f241c3415b803e056a9ecc6bd27b158ce2bb9632ac97452c7bf8195213d188e047862304b5405e1e983fa9daf405c88181651dad59268198eeb02e2456ab23d3290ec55916311880c9eaf41e40d78f56ac873d3c83881af22b959060be817f22b556a67ac907b035e45e2837cf4d2b6642da7a6c199032a3e4a792cf2522a641bc0d78f4c9e4b56a4855819d1e4958feb1e817d1f833f047fa81af1e1958f67608e71035e3a6ab1dc133287143860b390e098fb091463e563988be14ec1eb84deac6f06747915323a9564c8c19556358aee1b1cb19c1fd2ba53a5e0b981771d2d58c6a658098ac5f033c04e562d8b8658ae36685b2ac533e448ad81952169589e0f18022887710ec8a35611a97e58441c3532180364c82b12c01f01fd1e6e86f816b1d6d10ee76a815f2201014e029879b0875588e35c85c325f658862cc859b077a0dc43158386ac3f04d407e439b80860e6c011561d81a25612b0dc12f021d586622f84dc906f20dc30684e8ac2f03d45ca5615aa6e4b1c065944aa5cf4b9c7b184b2ac270ad4af5832cac2352fc03883c903da1662b07d4ab26460cb2a5fc59d297e07b299ad369266950ae03c809aa5330abcb0780e1253250ac16d560f855e51cc0f7806d045a03ec16d560d853a18a4337560b847e0ab4b04c1fd05e60a0cb03d2fd0f0151d63459474ac0b4b54056960381020caab00d48f022204a416d55ff851619c2afec6190d5a162a993c6a705664c9c27655fb855e4d1c0a68467263a1c0aafcc3e1004557de23683df09c920461ed8810a587111c96155f58c5257ce122826cabe357aca2e55ef84723802ac5c6430a8a028cac58706abdb119c41355eb803200740a955278c2616eca9395e6abd338043af88409b87112c6e155e78b7611d2af2c2ab066248caa3cc2ab065e51e29e8c64527a154fe2bb953e8fbf049c3ef546d8bae51b2a21c3c72885511e0199446aa3317d4a8c40018076000299ec5052679201629d880486ef010c1bb55e380ce50e21c1c3ad070556562a19594a50f150c943410b80c2042aa37c6c728dd4e5628093948fd314f43f452cf80de4b3aaecc64b2bb1283e01f8a0eab271034ac955e18a125602a11c20f2845577e0649528a9d718a4a7540f7823603da278c6cd09e1571e11795c6a87708bca1d42d1845a0b42aa6c1292a9911462b384509b2f17d46cb542d8bea50b2a2cc3c328b1526631e9498abbb03a47b153ff8a1e4ffaa10c22b28412a8e30a8aa2a76315149d84809805e2022a9bc0772a6d576e0989438a9df0f1ca774bc58d7a2f122fbc3bf06e911ce2fb84729cc707347314e57877a395a421c0311085576636894c0ab5306540cc8f8aa6f70accad451cb8a764dea41cc6cb1d3917462e883848f6f1edc3108ab08f6f185465187b7194a192441c8bff106309141ac8830907320e43ca85e306724d9c5dd48398c2a328c30c8c9f0c220a743db8ca50c9219ac2e08ca118c616e42ef85dd26d220e4a418c8e8f6f2eec63195d917fe0d24361861519460a7430f8c390c32327c3db85dd0bc61be437d93070e72173c35c84fd0f2a4db46508671070a395c97e884f080a2c6438381fd051210a48e555d98c2a328c14e861f1872186464f8611048a09c42e784fd081219c2aebc7990639575622a87068f6f186464f8615194618442e786b90f6d4e1e051864506ae1514383884b25fa356c14485ef08611e7e1189386897f08ac0f6438382360dbc24983830f3e12faae9c8230efa0bca16ac13305a955de1c3957707155746068809c85ab0b54aa154d1891e152cae894d10979574624784210729573e36a85b4a79707b49e581eeab9b1ae42cc55cb81964b1aae4c4c70955571e2ca81f0a88f11142269447070d571607d8101002e551c0f28096ab87033cac255c181aa071aadfc0d1081a50caadec139038d343e09c8d0eab77193c22955b982ca3a82adbc015071555ce09a957301f556d60f78021286956ce0ce8f26ab631b3c25952af84664abaad7c087010a183aad6c0d70466199c15255ab81aa116272fce5f040d56a61588022ab4f3a840bf8fcaab4b2d54ad1c14d0045283e0958a0e85ef0ab417b938d062d1c0e37a8702ab43032405243f587a60fd29c7d1a905524e3aacfc6910d321ba2acec4ab0d9e1284254559b877e0e7aac7d58f18ea14ec658558f8a8214dc63d42858c720a1220bc5010a12143c64a84ef2b020f6c822958f2832323c4ee934509d2139423684171632019c9638c631dea15040518f332b333edc2498faaab2b56549435597855e4a32acac74b109e4ac2ac9c6f3081e01e440094caab23171c376557faafe105220bd345260a071c68180d5082d563e095810f2b1b11bc2724417882e2ebe5d7841aab1706dc3a4884cab131a2c34d82daab0f0334ac2c079012d560e2878c94ab0314442878c38a4bb3edc930842324b9) (ReplayFast.packedGroup 6 0x1c5460d97110aca158ca534c13907230a45d086c318255d0e9ff8c0298272bfc41a9275280d2fae35c974a87eb0fd460d8717184e1c5441c8c2887eb300c28783f516ae4f346058aff17ea028c2a08fb925463ee4a05856e87eb300c287897112e65d0c6098c272e9e46a441e87af2ea2300c219844517ea2facba283f4aea315bca5381c3038a1334a368672ae9f187c310861917d62a4c610974d888a0a74b52c5cf0ce1304e60180f50576143c30a8713235230a441a86cb0fc22fd493c8c132d4a1c2460586010a8213a4a829058ae8717ccba18c270e26390c61457439806189c312862917d65d0c610574b8c921b2c95b57498a8a2fd29efc52527bd4aee03f92baae8f0f041d0555180fe05429b8c29d2d654ade31285cf2aa2381c95b866926e21b9aaa9c3cd2aa55d161bd837f09fa3082ba1c50d15255d0615486b710455c7e263971eae7f0894b9ec1d125f15cee6ad843098a3083c62856f782220434367946481f304c407c432d856e0cb204dc09b2856092c19547f786761fdaa68c3ad29a14fee9d0833d03b25bdc41d526d88ca14cc93644ff89fe4feab98c6272e6153ae14c94ea87030ed41c0564182e25902b09c2492c25042e02c810aae271b04b8953db8d664f6a704c6b31c114fc630e93f085a3073c168538f8d624e3a3fbc61d27e207643fb57398c4e19aab9bd6f926f1220e44191791fea05fc76042f3855a0bcc68b57358e121a6427257338c3e0ce437f973310694c2611f93091a2d595611f965527d949ee22f84f927921bfc2ef85e11a821f9493d56998da25a62b99d2a12e45526e222841b083e512c1ec956529354afe0e081410a5e202c95f92b4ae63111433744dd88be13e426e572f847e595468b53938c424e4ab92c06f2e4958867319620ae5b1114b95c6492c195ca6115836c863f0d1c18f572788be1174658438d871a0de240ac3d310295c960338452ae470ab41a39232ae430d1457144dd868e137268bc2ad1a2d5c7e2b886d309560efc234437186e20e22b22c6412c895c760b98fd0ace7187cb39571b8c02107227bc4f70e0d5c6632195d4ae2f146c2b75715866a0cc453957138c8214fc383571186b60da2b87c35b06c95c36978836cae1711143385709853a0db2b83c577288211d22d8d36908e90e662e486d50c8e0e642d8570586b60d9a23fc57506fe11fa9fac28d27e952161229484adbb028c2a28f9cac4f0cec11c828d0c451bbe28786ee8d7b589c73645998c4a1af42cc5667adba599ab81cc090a822fcab6dc23f2df553e611c828d04b12f160f58bc5082209aa165c0f506620b2a26ec2ad02965b6c26e94f8ae0303a408956ff86662b7ab7ec6290cd55beeb7c8316a7270cdc9c996f9a6ca1bfab61c6472d8517ae29b85eaadef1ddc16456b189f24ffc0a196b11069574e2bb81fd06a2574a9e8c3510aee4f42b7ac35116615bce03382a4ade30abc16f80e128e55006a0091a8addf04dc0e35401a80220eaafac29d2be953ae116931329d50bce0fe87931b7e0bcab76c01d02a14d4e07a873126a55bae1aa8b9cadd34ec45f953c9907620d46a087e127915b9e1a28b30adcb51940895335a66a1f4ab71c46709da5b8c7154cc39016330c23a56e387b61472956c50f06724ab2b70c23928395b0e31296c2adbf07f40518f6aa7a307f49e854f9a9f20c7a9a9c77305954bd6083853702864d4c97a84d8ac8b0f4cb2256ddaa5a12ca467c229041117ae1a382ad08be052cb6d84df0bde17ac4679288adb70d1c156814b2c995b6629e84d8adaf04c40e356d580f25572b69c2ab059d5b462a28bf2a9cb19040a0834f0a8a539438356cf811e0dfc30e886f0f5e1d6c70483fd0c4616e4affc4332bfd541ea83818aad9b56bc0a856cb8a7a13dca0356c98e462134a0344d79a821f9426b56c7a5421fc2b2cc14b27d659343c9965909bd5b160ce8f8cad87170433556c18c8a0f4c99656bf83b23832b5dc337251e3e9293bc14b09f249dc3cb936d0e462104b5d566f87ae59bab5ec29d06d15aee37f85e12c315ae63018270ad6f03d4b5ac83b0f8e1202afcd5f72bf21392b59c62904e15ac63f093dca7e7052c95c93f2ad5f0cdc55f56adad1620eab55d2a127c9577e11295dead53089415253f386964fcab13c6012d4d4a3e9b2928e8b33589c2cc56a788ce13b2b52d0450c0239b2b51d32927915a269419688a9bb150ca6e56a1ad42151429e8c76ad43332429d8c8280eb01d40588090ad3f0f0c255569d8d2212ca234c4ad095611a41cf5689ad12208ab23d647272145967cd90bd032a4592b4dc2ed1a8153060be8eaa87370e6ca6056998c9616c2b4bc3c70719205640a83f4ac4f00cc018859c8b33589c2cc5695872654fab49c3db0835594620d965108395a46993968f8c0a1aa2956c2ad0d5e4ab2b46c3bb26b14c9e1589326ad171abc22e8764ad1317b43428316a55b11749565687898e1b3ca1443818b0e0e02b42c4f927b95a0e26784c7021d586627c9618a97f1ae4a5f568182ca3afa864c5bb219159fe1bf83f4acfb03d4489567b87664d62b3ccad10b762b4ab3bc6cd0b6159d6349869b0dd559ce1e9880cace306847dc566f8c8a2032956c6c9255959b602080430b6d59ae27c9278acd301c410352798a7649e283fc45f20fd599e3699488accb009c01584848ecb))))) (q (q (q (ReplayFast.packedGroup 6 0x144c4ae948107a20b8c1c9925f1f52109492c496f92de149c4b48957098e15044b1496f92a2149c4b4844512ee010401f871312fa1b4426382e3115a24649e3896292a325bc4bb89510a4e25a402b804300ba1c4c4be86d1098e0b8c4b1895708a60e4c21a854124b525be4a8852712d2010c020801500ba255ca43897d098e1ce44ae838712c60b8c27e853f072625bc1bf9252a90f255c020803f0da2520c1718963123222b40fe8541020e425a293d48712ae149c2a38057007a017441c897708ae10dc7d980a31159149e290852d12ca25f42a3805700860174368883905c625dc4ab8457086e59844b185270726496ab30c6d308ce4f6aac5c05d00b21342a43c71512f95206287895ca83f1c4c4bb531d8b760b8a368c64b0da259b2973c4f912b90f464b180430082005425a845d0d9a16d42db85b90b8617cc4b795652eaa1acc1e88950a2b3171cb3b4719827613420ebc22725f1062e98e915903ae1c640c592e6a7b700fc02184b29c13271c4e28022831738240c5846709da0534367968711ca04320c5ce0901ba1514af684670c0a31a4618818b16d61b3c381418b8d5e062a704c0dd0d7615145b5854518d21514af68c31067e0aa435585452ec220f441d886f0eee4f1417c84c70d72507c7048c86a5cf075c298854519011c668ac81d7090f150c2a28c7283af075c231ccc10a82322a0ebc1d719b614bc64541d7abda31740eb8cab01ba1aec5ca976110761ddc41e886f067e1aac15493c505f2131c37686b90b72382466f44618d364b9a0ebd5ed18ba037465586af279a2e540c5c33f2ec20aa441d8777278a0be43679480811703d4bb0883f0e82062c045808d030e20ec3e3883d10de1abc30f837f18364f6c99f848704360eec0eb846108c6049438c531da2b230ac2a28bf68b671ae42e185b2a2b34c745fb8541181a1b4c233934f1cda1804b5396532cc20e7c03783c122b14c761ac958a88db4c7437986bb0d5211b4a438022ab174c44ac594911819562e2a08bf683f30d3ca03928503f155c61ab958aa43f010cab84ef1a43e3bc40be903cac0f4d74b038288984f0ab461356618da6119cb335307825a4fda95ed229206611ec91d4257908e4a0c424877710961d6c437861d04760aac19786b503b24fc4983825705925d2c167858d076a087c6eb4287acc24af2140c2870bd20a02bbec63f05054fa69f491a8a6a7117c35b9352aef718841a086feaef3028c79357778a82041c863577586460da2bb9c1711dc94e5e05392c7272d5dc60c78f9cae830efc1d042f7820e0bda987c6c5261d5a3e379968f09d95a4635d86f308ce1b4cb4896a685e71b1c179534d88be4d32577c331028a2bba26dc53b09b50ff611f974087ef0ff42f083f6aedf20f443793f0926f1b042a1870685070d1468b81fd126e0a0abb6c6bb1cc64be411382d8aed708bc0f757698a8a028c7c954738d7651ca6e0c1d91b815d9e3f0927509b613642f3867f0e0d4c3e31e930eaecb1adcbb1c0f5059d504e07f950528255d86288861f23514f6663e82af27b258ec471569980f2008a48fc34f123d588635d8031005e0b722d9c6d10c965a64b1085b2a44f40c423e9226a7bf3a7406e45058a0a4f7a966c24525995d7e19c85092df54f960a593e50d0e1362baec86f2bf95d66bac84deaeb714ec0a583d727ae1e543f393eb0d0e137a95ac14b07ae4ad43a393292506137c34381f8a9570c8ca5557598fd61d2c0dd4b57814649e429d8b569bb715d46ed407b87b6189cb06866f083201eca6457578c4e1114baac3db0a261052b26c2392c995d4e1ae8324aea314bc63d574f8a7a150c646574b84ba02ec12b5749843257f26edc61d1bb54e1e0fb9386ae8b19043218af4ae8751243178414a70f0e3c9c35411896e5042ba0c34b0635593628593ff2c9a20f2b9bc53b26695c7e8ef8f9104f246f2b67c51b0ad159be0679432ac9b0d04b675647869e0c6aaeac47b20554f5e11f966ea66b373c27c8fa6a65f593426f45eb8d9217aa6accd5923251d3e3a7878aa5830ce41a49736a51f4cd424f459788ba12dc2cb4c298b7652622cbc2ad020e1b242cb4c27820e4b02402c6c51009308606b84528ddf0d2c3774c1b8a1638245b186fe98274a0c38e93e70635302e9ff8141251d300e1ed84ec97eb198c3074ba1ac8e59aa5abc7e71ab64f5a57fc0270056121a3bec5352baa35821fac6370c722c52171cba105c625c46138aff17ea028c1fa877d181615040838b571e664a8c26a90cf0cae42825abc111025e2a4e037806d0bb61bb23bec3f512e2309c38b8c1b098e34d4967959d0dda043424cc3c3265d0fd61718c2112e2309c3898c290d961c5c60d83f509de300c35782f9061a0c1c3be8b5718160aa49fd870d0e122a4c1ae835f26265c7c0f8801d20990b8e4b88c270e2630a437886cb0e2e306c2be86b917420b8c187877d2dee302cb8f835f0e190b8e4b88c270e2e306c3898c290d722e8436586e90dce131c2ea8c0b12e2309c38b8c1b0e2630a43658bf50a82300c22e84890d5e1b2408382090efa1ba425a84cf093204443e790ab1aee425c17188228efb2bfc1a881070d922fd42a08c0308ba122417c830f060e04445ab82a905ea1df46bb974092e7131c3678e0692e320e4614974918265d0c549829d12e625c41fa88391852) (ReplayFast.packedGroup 6 0x122e0fd86a50afe1a3c19f834117262b4c16c81e52a310b2614181fb0d2e181c352857f0d1e0b2430981fd09160d84195876505d21b9c37492e72a5a0a746b1834115a51d967028d9d02e633c4a6d8d3c859315fc2c1820b0c0e1a946ec83611baa0cac6cc8f5f1a1a06546ae81731a7e34e2141c2830afe160c10582c90ec9122e2bf857d19ba181c35285831c4e1ecc5c98ad303e63702141c1fb06225c3c347869703f61b9c37483cf091608fc188857f0d4a15f4145927f053a5dfc16c8b350c7e34841414b358afa15fc66e8ad32d8e2e4a3b2c35b1bb1122e0fd86970d1e16e437342c985c607f458141fb83f60b247148c5109160d8c3b28db689170c1c0fd82c91c0638a44968ded0bea181c2bf95031ba209b41278ad3151207f453042c9925a07ec2fe86070afa17d42bf8b351a320b243358ce117be0c1c0fe95031b7209b424542c99a322cd417c86070d4a15fc145835d064a0c1c1648ce117be30ac363863f068a582a164c23118a204ec352860706ba0c9414585f503f60be42fe857d0cd20a7415180a907964e0c9c4889d2cf20b2268ccb351a322cec2fa8c5103f617f433482a301520f2c47092b29a332cd42fa81fb0bfa19ac59d4b358c9e2cd41838d550b0615f418681f10bea181c352857f1a320d741928d952a3e0a6c6cb8333263a30926cbc583060e15f418681f118a224b42bf8dd50e2e184c4ea97849b2b1a9430383250c9e0a9469094b70ca2387268cc6070bea09b4a408d19067a37ba68cc28d29012cd62be857f16722cec2dd8b3498a307ec7074b8f95e20d1c5814a439486392251cca391b51290e72e859f1bc528e66cc859f1b6d0eee1da83bb1c7d24b62bf85832999204e284850f19491de630386a50afa160c34792990655184e4a58a4503fa2382246cd931b6d0bae359967683f707ec18394f70afa15fc246930b079a346430385f504da0bac6908def1c3a36f432b848b99be1de45ca42eb8c0e1a94192835f102507ee24694e32a4a08d4a6c9271060e53dca8a857d0afe4c2c99983cd074e34643718583040e16e430386a506ba0d8c192892d03f637646ea82eb067e5c845ad42eb96920ccc5d241fb8d4a181c192857d0afe00e40fd8bd917ba2d245d286130d5a0aac1998dbd1c32083c24541fb8afa15fc51c8cdd171e07ec30a86b105d528e63568613147207ec1754a398d4a181c192857f17260b8c1998e11068a2ce2175c0390ae613bc3528607064a18cc36382eb0b4239247258dc91b5238643ff8125018259e438e91a918a10bae0fe86a50c0e0c941758b0306662b8a175c0391c220bac245492d8afa15fc6708a4b19be2f7c5ca938518561ad419986191baa38640fd848a891b1b8c2bf8583046a081c2dc85f51486123418782a328d9123634b86a30afa15fc01f8043129628e452284af139a28241c98ddf1c9635a424686ad1259290e2eb86e30afe160c11a8207290e290c2bf803f1296291447094ed03fa28246f28d5d0926377a521c3070bae34642fe85f50cde11342bf8583046a081c97292b31292290c46f89f103fa59f469c4d198dc615fc2c18235040e15f42fa8e21060e0c3ca7b97851b9a0f3498586672f0e3654b338e331be6157413c8da52f1234626cac57d166a237c4708d9700e603546ca56678afa15fc1e6930b0cce0c3c37185f504fe09dcb338d112f13035401e946caf0f37342be857f079a4c2c333830729ee160c11a82070c0e1a942fa832504da34846ea57858d4a15f42bf8cd919aa2cc45e98b8d03fa37646dc834503b2307c3d98acaaccf366c2ae8dfa9c431b8c2dc82f90c0e15f42fa830706ba0d7ca7b826d2cce388466a8bd3171a2b2c15487f78d6a1fda710c30729ee0d7c18786e30afe160c11a82070afa5e147298e211b2a0f340fe930b166a237c6cb57858afa2f6437186070bea0c1c1ae835f29ee2d241368d9503b22a22b33c57d0afe337466c8b9315a607646ca48c9846a1a5c2be857f0d1e4c2c46496669c4337942ae8d989b9b0c1ca7b86e30c0e1a942fa8e5306c60c941368d211c42156c70e4d959b9a15746ca4d9795c623840ec94a31b2e2982bc1c75f04b95b1e9f896c728f10b2648a82c912f95e060678dcbaa8a025a698cdcb02e2057c698577f8afa160ca0f4d219a4259e619e833716b533ce6798e1507de3872b3bc6191835372e6e58d32840b0894102566d8452081ab33c5fd0bea19ba26dc3d709b553fe2bf8581094a0e82283c5030a0e3102442c33d1109364ea7f8d949aab15f42bf8b8f0b762e4a3b2c1731b2655246aa448b9c3a38842a385731b4213bc06081250dfe4d6441d848b0ec9585e20c851aaa4b15f42bf806b00d2176aa43c57f0b02559aa40c57d0afe59e2a0fc22b03dd1de60ec8ad485930aac35a823b03b238043bc82c8a78f369c67a815f1b0d4b9e2bf857d0d2e1a3c1b6926d8dd20f3c93f4e4d843a39324bbc0e72a4925be1e785da92d30b0c162919692af0f2c22b4951ac2e32aa3e3c5fb0c0619aa299c7570ec5149e2eb85d900e505662938969098e05621e8d2631f72108c92f415987a22594973895707a225944b1926d0fca1f1c2328533008212d44ae86af090205641c982e3269e1ce4a0f897c82b3149c4b480430022003c92f856322d605640ae912c87a3258c4b7803d0086149c4b4895112ae)) (q (ReplayFast.packedGroup 6 0x81424a83f3147210746244051817602f402786970bfa36ac6fc8e590e12037c38283611c61013634b86a3095a02cc05d804f01b602fc2de805106ee01346ab856512ee1e846b9437781b615fc6d68dfb0aca1d9410289771cc2399c1f98c4880a3036c1bd86050bea10742b283811b3501362a380bb0162013c026805101b615f42bf83771b3636a43b2820506de124c51c8397189232e43d1837f0fb212f21bbc0db0d2e17f430286a30aca25dc38484e501be1e847348d2501b65d3c3d4847b06ee35423d4c0db034a5d3c23b8d8a8b7b02cc05880bd1ada348c2de8e588f430fcc23b8c348b7b02bc0d292c71b1102fe2bf8581074902e61df94ec8167339c67e80b3017206bc67140b9809e52c467540b3834a33a2027c0b9009e02cc67192a319f1013e02780771a6d013e02780bf07031d94707404f816601dc6768d1f01b602fc3b28d2d0b0615f4a108d0b0b0e00b4057857f0796013c68082051a1a167c516879f1a260ba45ea404f8796036c059807719da347c1b780bf0eca34b42c1857d2842342c2c3802d00a202bc34b857f007e04bc03982251a1a167c642804f0f420e041f284531d3a1ea469480df0a7e0e5a027c051009e1fb42de4d4f9a5206646804ced8afe1604acd4765879a33b21cac36f072902fe3b2942f017d351e11a92709a7b362c0ae8d509a7339840ba8d4e99df508416c40bf817e02e46774d378182548a68ec57d0b064c140f8474d846a4b9206dc0db29de1d347074d198ca2537a67ac12b038d33c634b857d0afe1a3c222856726161ba2676c57d0afe199c93f4ce188ba121266ec64f0bb5014e090805298a306bc6b9412d825a39642118e4e92ef39944bb848f092235a24bbce4b092a35c2442c12b27ed1dae01f80e702111d466998daf02fe33aa3a6c57d0b025592096c4250852392206dc0db1a8e34fc0968d871c8a06946b3412d825a369c06d95db1a8d1cee34b86a30e5300fc02184ae8e2300f49df469d819a071a245c40d0a390eeeb2e809683ff046417481ff05fe0ebe3a8878a86ef00f424542fd8afe1604ba0412d9c8a04b40c98d86825b036c6a3802f033206746b38d1d007e25da06dcce1025a036c34b868f022e39040c08e14825b0bf467a80cd01b61a5c34781c702721ba208bc5630dd104262c18581005a5a6206dc10901b6369a084c35f0e2238b206dc10901b605c40ba8cf52b7e3902084cd8702ce385206dc0db0e9a009c4968ddd007204246768df50422045c6d3811d025a09e468e942f06ee045c9e3437799da37d44968ddd004e00e406d874d0212084408b8da7023a04b413c92d51a3904b671e86570ed63d4a08bcced1bea24b46ee835f1c5a09dc2fe86071c7a1a942fa866f1c2a0c9432b83391601042671e857d0b06030c05b80bd1bea347467a9421110a38546e2824d2845036e4968ddd025a359c08b8cdd004e00e439d83770e52036c6288e4481b7036c08b810905de38b41ae83bb1be90dde2bf8581074e0ddc3718e47075e0e7c71d4377874e1a5c352869d0afe1a3c71f83ad29da0dda3b5cd371c7904b63888e2d025a0d746fa412d8e2238b409683bb817e3462096cddd042204b43888e2d00721dac01383bb1a721ca21ddc57d0afe0e9c1dd8cf11c8d34e608e8d1986be369a096c12d1bba00e40138d191bea084413c8d1d021a005c05380af018e032c6d38e3d023a1ca469bc3b707621b8c71f4d198e220d7471647118bfa0d0c34b871101be1c147224cf1aa1e0a4a676c36319c3369c0b98e1499bb15f42c1820f042237146fa942105fa33d2628c4890afe160424884951c7e5d1c71d42fd82fa38520edc2fd0e9e076a59ac0d30afa17d42bf946d24fd252634b868f0dcd01de03b80af014d0eee1d383bb075e53fc71d488580ee53221bbc3771c7507fe10982e903fd1d9605980bf1a2107ee3b2818d031e340206fc0df03f622141a383511605221606f83430c0e1a9419241fb9292037c1a181fb06c9037e06f8b3511092e4e38b8bd2910b1a5c34781fb0dce1ba41e7894b0afa2f6430386a50bea15fc1b68139172622142ed4b938bfa17d433780d528d92216117826d05b22a244428b48966b037c4a4c949129607ec34b86a50afa160c34786e70dd22cd411985d7053a0a8c03981ef026a0b646dd8b48966b1a5c2be857f0d1e49b437347659aae0684683448b805e160c2c0807f01c2008a164c6150c32337a15dc14b0a4a13cc9b94283855a081e11d96fa81bf0a0c164848b03f61a9434782071ac6037c69f82da81bf037c571420783f6381434b857f0b061a3c1748dd5040e04a611486e681bf15fc2c180df0416375206fc1fb1c0a0aec2be858305d2358c06f810d00da04a40f88d3681bf0aec0fd8e050afa15fc2c1858101be34dca7b81f11c5201c42cf839f1c31122e24582830ec91de619f833916b51d9619f8ae289170a0c470848b06721de4581448b8d1e07ec35282d92c42181c0f2848b2a320cac19c8b02891707ec34b868f053a0a6c59d87171662275437442c98afe2ce4141c57f0b06082c0fd86070d4a17d414182c9091637541b6832b0eca09c40668b350272071c2b186fd1bcd2cd60fd8ad38d2e1a3c374476583f61a5c347958719da05f469c95490dd1122e164828303fa15fc30981fb0c0e1a941b6832b2962122c6f782791a29) (ReplayFast.packedGroup 6 0x7f4a9f847f0926423a432c6af2c9a2192439c6af0066231c27e80a92eae2334308862911620dfc431850b0e220a0c450852911551cce05493ff0a1b189c314887287ab1bac030805f0066018c03283d5142623f427e80a9141a189c31489910a1a22021eac6eb0d860f5415488a1121e02a431396cb11d50f5622f86eb0d861abc01988751142243c32184fd0152240c30886270c5215d4475886507aa08e4399487589f2117c36186af10ea4e844458895091a28c42ba8619271d222e27c93a108be018c00592f90d861abc017803309fa02a430886270c521bfc43988630cca22241bf835303fa58cc161900a90eb018c00592f90d8620ec9e4939f0cc614e44e28843806613f439c8a2a8fdb0aa433147d98d72166a3d0c6b90f411ea635d87a3860e1b9a3d0c031006618ac2ce448d806200cc246428386920cdc1414711a7422d8c93e46eb805e00c467b466d83ee1ce2332c8950e722242331c5751b45198612991868b7b4d8c2f793e48b5b06a40d0907c8b233d6c0d28f1e8b1f44fc163915089d74394a019072897b3fccb4090ee891b1ae45de44079d123fb40af8fdc872f1b4ca1442078c42081a1c0c39f09650dc615586b70a16187c1b843778a165aea1b8c3332df20c6217ec5430a8a26ca102c53d0a8a26d2040c039006a514484b8f3301020e5c754848d05fa189c31588430702422486d83712142094444b888b040a161c867840721850dc606496a885fb0204a2883770c4a0bf41b890cf0072425c246808106ee18944219089072e3aa41f78875133209442c390a10cc6436a1b8c039212e123404083770c4a210c84483971d5251441df86650cc20dc485090db218609442c3888a86ef00d4799945106ee433c06592e886ef0ddc86d820509790dde1bb848d072e3aa404080351e6600e484b82290b1e1644861908907de21d412890a101920a9225ec48d072e3aa444b808f13410dde24683971d5200e484b945110860e0484490db040a28cc4d0858706ee0dc4861448d872e3aa40408039212e514431786290c5a0e0486d848d077e0ddc867820513411236040862d0c5218bc01a8f3328a20dc4861848d219e032c229448da8a200e484b80810c5218b41c090db0c5e0e5c754820507de26821cbc035285e3cca1c0c229078616ac2ed4377877e0ef486783ef21850bf686183bd06e1020601a8f330102032c86780c51d52032485080690072425ca2892f90412398c0e885ad0b56422413790db0cda09441028896810300d47998039212e51446bd8080840b081432a90a08103029c00d80190102020c9719669073d081601a8f330072425ca288d7b1af208143278039212e00d4799822501920a94a28862f0ca24ba48674205abbe16b4ad041fb84f20a3a08bd41b0d76550a078c25f057d02e6162903681631b1cb83408d8c3651fa028c51d1806145a027c04f24aa108c929404f88521094928404d809e0144058804d0ace2b4a026c04d00a203c4ae8840d2a6e023405c80af012e17f4ac980be811b014405780b1009e1d94ade808c81e3013c05795bd0162014434b868f01e21d9437540f1809e02c405785f50c0e09b4352868f2dae0b6c68e40bf8a121404ac140b18162013c09b8051009a00b405786070bea02fc078951101f609b4008801704624b0c04c40f1809e02c430386a50bea0d8c136928d2a0502fe05796ee8163013402895d1081a54dc02780b106c6105c05ccdfd016a3492058c04d00a2574402786970d1e159c03bc44119e21b92028c04f009a02bc03b80bf016202e406d837b0d46181c35285f500a2553c07896ef06be5d54084c32502a902fe05780db06f6181435185f5082a553ca1984eb2a66395405b8d248163013c34b868f022e013c05781c7009e04e45694077809a013c03b80b1015e005c2fa860501b60dec04c841502621a5c3478117038d02c609886a50afa160c347805101fa33bc0584077809e013403b805101730d8c058d51d1a2202dc6fc4077aa22013c02680af0c0e005c1b18980809f013402780b1009e013403b80b9002e545c059cdaf016635f205cc04f1afa013402881fa80ef013402780db06f615f42bf858300ee36ac05c810900a201040218d07016a366ca108765091a28e451640b9809e01dc6d5804d01c256fc05c8dae80ef01340278076817334cc0c08da0816705bc6d040b19b5601de05b80771a0d014601685830b021c42026c0b3009a014405d804f1b3602bcb6b80bb016234440578d3b02ca4b1c6c040518b7a014405c82fd016602c402780af01b60dec2be857f0eca02fc10283631aae341c6d68db7147236a42498cb91b264b1ca888d30817f16f402886970eca1a3c37540b98d2e1a8c05c84ae811b1a3c34b86ea80a302cc05d80bd009e01446d58df906c61a5c347808d078202cc05e8051017637e40588d23007a013c6d58139166a1b9a046c0b3016202f40288d23007a013c6d58139017637e41b1808d079e2cd2046c0b3017602f46fc8205148602cc05e80bb1bf208146f18d6d01b60dec30285f5083215fc70582e9011a2eb2028c04d015e56f41e580b3017602c402780af01b60dec2be857f1a0e366c01e8ced0eca081451c89490f3e00c42468a2a809b02cc05d804f01b60dec30285f50afe013426380510ace0bf42b08d571b3636a46d78db30eca))) (q (q (ReplayFast.packedGroup 6 0x72e00386990dca567c11a81ca840740fc78a81af1f99045e09a811682b7006c0ad40a98d760b62032c62f048e024c1374063887210d45f94061800e01cc3cf82330dcd017e00380d7255e1e7c37340558c4a173cae640338d5e13e47d396188063472c6f59638805f53a420e402d8d760d7416b82db0456073c0f7400b8c4e191c22185c90cd1002611c83350c461c9c68b40078dd6002c00380090b320024003802f005a1c5c4c9402d80be0194054800908ae14a401882a900aa0d641a18007005a00cc20f84ef0a521854006871712cd0036358827c801300c402a8061001204341ac8343000e4d3c10183e700ca00341cf802f0152018c45a88b111a623043d08393020e23342ed90c887cf14a4154802f07ce0b8c4f2899d13fe4fb422e87a10d921e4c3318a2a87cf07f436386390a520aa4358837f12aa256c4b0845d2d290dfe19993ed08fe1e5432985b0806301541ac8343000e14a4452891705564fb438b879312624d3c101892512765a2c49540078152002c003894080174f0402a40078152236402a837f0b720f9c51e81fd0d8e00c451886190016001c004800d1c1214a41a1835912ea08fc39093ec87cf002c03192f92cad0dfe054805506fe4d3c51e8063006201942ed800d073e002c00380091c12236402f80a70406280c1c980a31f590dfe05480311462186429486b111b200bc4cf805500be00b4019806508ae107ca3084ef0e1e524c1a191c112e909f619996da806300bc05487a1133d00be02a934f005e0154246800b00661b2ca5f85f30e1100be13e89bf0152271430f85290d6200bc018803300c601942ed89bb0b7626b41bf8c1b233e0b1c824427d80be019405483e508a60154016800d0062018c13e88d9086a0f9c15288630e2e231c101934f073a230446983931df2468412891ec87cf017c03280a907ca114c13e88d9086a0f9c24688cd06fe22ea1f3c529005e00c4019919d20860b1c912427d80be019405483e508a6001c0538529005e00c413e80a31eca3c5c1638f8e84fb028c1f380a9086a187c29486b10c8a001c02f80a7006609f44ba82ab066608fc9f696fb0f2a0fb468d967287cf0d0c051805f00ca02a41f2845300aa001c053802d001a00cc9bb839f009e0fbc74084211cf509f602a800700be029c1ac802d00663e541f78e7880ab02a402a8a4904fa17c2141c60d083109f602a89f104fa142c14189a684fb01540548a49139609f441e89f10fea1ebc30a88df0c7200c40198283134e10d4b3f8a37091a1ae444d859b051a16e432c428380aa02a4524827d107a1d6c4e588df0a52018402f802d0066018c03287a127120a0c50b83db0a2610742f9862f07ce226c14695ee850715d402a8a490c2a237c1eb93d71bb625ec141889a84fb015429480a91492185446f86391396001c02f80a70016018c03289f10cca25ec388889b050609144d3845325f2547c287843504fa18b451b427d80aa269c46f80330aea0fa440a8fa104fa4722388c50f2741199630a86b106661f422f8c7171449166638b88c68a532284054890f00aa244c02f8007001a019438b88ff014e23bc051934f12120e7c101839111f1080e032800d269e0e7c0308009098e5282054c055015220e448940a9815217cc01680311042080c1f3c0550e220cf443694931135080e0548627006613f401680311042002c03192f90e72080c452886b126a246c49d82390c7e0f9a101c2a900c6002c97c8739015217cc01984fd005a00c4410864f00aa14a444d88630cca2224a4981fd040645f42c391b88a53018c00592f9015217cc01984fd00aa018402f802d00620194294938910862334a4981fd12da3b348be825108fd14a6018806300164be40ec802d1d8e00bc7fd86b105520184004810d1bc20be40bf93fa88ff08fcbbe43eb8d6a4f8205cc0b924060b1c814404f809e3e847d184211f3d0fa602a89a706fe27c21eac3f123d102e616080b880ab1c4c02a4283805a00c412294bc80ab0f544f5847f0c3e0f941ea83e900aa278405485290d5a2494314895b10f6144414143e7867a187c2ba83e687d311fc30f83d5006622ec47a864309fa02a44f086290aea21ec11c833d07cf07641f5927d07ce4e8441e875b07d220321f3c3e707e65e0c2f843eb867a187c3f887fb0f824cb43af883b04ba0fac9d043e987d2097202ac0550012001c00685988e67191c8ac447f87aa27ac0548627130d0f561ea847f015218a4313803309fa1abc452893512365934435450d8d5e14e499a447f92820f5623f88d90c860d4c1ea86c3005e00c4399883524ea4a84383818b27da1432399c47f005e00c428793ff112a123451886192352143667b890e88ff0f5438a887306a611fc28682ad047e1abc05486110c521c446a696fb26da142c42087328e2300bc0188cf712151436031800b25f200b4019896709fa1ce4054975712da25c4314894f06fe07f4436808f1da111fe0168031103e14a438a83d500c6002c97c8061001200cc27e80a90c4e043423f8889108628744cb89032d0e142c15489fb2d5a4e8223fc0a90c4e1c541ea86c30d5e15d423f850d132623ac19e9687055207644c694171c1911fe1ea871510e6190c36187010a160dfc23f87870e2220ca23fc37f0a16018c00592f90d5e00ccb43886505521c4443f866508ba) (ReplayFast.packedGroup 6 0x23ca000c045008e012c024802b004e2bfc24284c10cfe1f743de8001087a16ec2d045f789de142c4e789d3098e1b3c82294890bee15a22c2c6ad0c3616343fc87cb0b0a248c12e875d0d5a186c2c687f90f9616143f8927513de18ec3d6c543256113fe012802b09fd161601580270b091d7630d858d0ff21ec43f887fd0d5a00a4365875d123a22cca938e9d13851d7642e930f0a1622e40fe89228b0b142c67041858056009c30c86ad0b1a1fe43e581850f5a1d742c284b5098e120c22d845d104e27ca2c2c6190d5a16343fc87cb0f8220ec42b875d0fe21ff42c284410ad1215e3ae802b004e13bc28986ff19c20cfc4f993cd11f516162c2825d10b6217c42b888f11ae2314af688bf185222ca447c6ed0b7211d449f892f2bda24a4614891c90bf0974428885f2bce214a42dc4450ae607140e188c1002a216c1c5975690f30aa41664857861e0c3445288f90ae51eb643c86190d5a16343f887e10f8220ec3d687fd04ba22e442b89e92bce248a42bc4450a02274caf689cf0ad2111442b84cf099a19cc2dc9499135521e630c858d0f8220ec35686ff0fe21f843d6858506725dec8d488f3060e097401288b912b221e463e87d10fea248caed92c903c207f41b694211da51eb627785130dfe274c19c977b2352256443c88f318fa09149e68e27027e273c1ac8d6113dd061630c858d0f8220ec3fc87cb0d5a06144c284ef0056009c670898b279a46a4474475d89f21d720c2c8af0c3216343e0883b0ff21f2c3a086ad130a061428787ac90e30ce41fe47ad95fe12d42b64185804a009c0de89850a1e4ffc3778185235221c44a6813f18fa23a23b0c029004e0cccb69475d88be59923accb630b1909764de825d14421c5c38a8a3b14821924468893929264afc171425d937a097451d861511a21d743ac888e8ebb24ac3aa876127ea0d4449c475984ba28ec3898a410d9624d446887590eba5234171475d804a009c0a0950707f91d6619f8339120e2ed4171425d929209743ae8759137a256c3d68a290682223c48f960c90bb009401590168f5b217401280290b9e25544b0888f11a20a2c11c82588ebb25244de87ad0f561f0493a858d123628a23acc9490eb21f042c68a2904ba1d74301892512611d764a489bd0eba1ec44ad825d2c1a24c212ec94912762504012802912ce223c12e823911a125063ac87550f8225024b3c4ef137a2174314829d12aa28a42c687f90f6225842ec895b2c1a1804288899b0836025429381c31135256e012802b086611144ad4961804a00ac338970b0866256e6b5899a92ab0a7402a85cf03ce19c444a88eb129f0c3c37649498c32188430f8a29111e5d344cd493b927620f441a886f128349d42c68a29137a246e42e89091236290249dc6ff0d5e278a49ac50f13c51636014802b0d5a1632498c341111d24ae012802929f1249614e9471067e241a48fc649148226f4014802b0c321ab42c687f124ea246e9d8893891930d0412e4007800e2322293c0070a4d245e003969088db001c2364913800e487a487c0072c1d242e00394aa9213001c5f54903800e4ada339c0070ce50e6e003839a91ff001c99148fd800e57e247cc007258523d6003932691df001cafd48eb800e370a46fc007141d2366003937a91a7001cad248cd800e529a463c007255d230600394a29177001ca4e48b5800e510a458c007284d22ae0038e22914b001c98a48a1800e49ca44dc0071445225e00389d4912b001c6a44891800e4e0a445c00724dd222600393249103001c5aa487f800e4b6243dc00725a5008e003802280e7001c03948758c861d7a1eac87507aa47bc1f791ea87ab0fcc1ea48759dba3b6c1f68ed890e71a6c374486b8d760d841af95db251a1f4416b869b05620acc9d586e7027208bc2eb85cf2ed618a4435886daa8a0542435c00700ae0334b2993a28f1b07f4435427d8f1a09f21f1c253049e3b22043c08707c51e16356878490d74c3c98f971290cb082499582290dd9208e2ba86b50552208a431c6a30d321a7c34896e49087001c1e5936e90670d1c613407b8c0601ea2cbc52b0b2d20861a893d2801b0aac00641ff842607fa230c6a708c1207e1a592b48efb1abcb9b475f8d821df226ec6af09b91bbe35786ee87cf1b243af4085810a0f9a40ac69f022d20362198d18900b190448f47fb8c7a20121d4c53726f90bce1a282f285971adc165439587520e523fac2af0151083e107957487eb18d41fa47d18d7645fa381c6bb0e050b7e35d82de85b71aec16d4081806e02023d7c6bb28751e8609981350dd91e7e1a596588f0f189ca4d475f88ca4bd2395c6af24ed1c9e35d96008e231aecb7846eb86ae5b72165c2ab0595199635b93c48cc7112ca23460b8a1e4cfa2f8c007079e08cc4fe45938d76164a2e4c2632b8516c619c97228b33565406e43fd82820ff2108c18f1e6107ee10892f303f5155e3458691095d14a636784ae891b010c01f84672b6111fe8638423219d10c60cd81971e6510ae021803d22e23d6c211916a87d315642ab917087cf001c12495a285bb1aec16e4335814618e4218842f0bde195c9c8400b8c4e1ccc39c857f08e63594a4f800b2e7e4b7432f42d9800e4aca100c0072aa5001601c8005040109f601280bd0e5507a607d801f00d201c40f495c52cbd09be2d0860b0855)) (q (ReplayFast.packedGroup 6 0x1cc43b997628f572e5c1548b4a8f4b2d441548b9a8f1b2e941548b5a8eeb0d5c56c476195120d145304749869a0d24528468186721e1230dc61b15a21e3409f868115822974542853d0d86501c42393292d0a2aca340c68114e2186c5688a850e922a84bb0883524ea4ec455447498c362b445428a5d0e262b3c3ba8ac72bda2ae40058aa907f62b32340c6bb0ec22a443c6888d0d022ae436788ee8d031e3409f86810686186c56886c10a8629745429407020e21343a481bb01462aa23c6c78d15822a1430d8ad114ba190c29e92b1108e4ca4554966b15651e363ba8ac70c362b444468713159e297454286c30f1a2ae455483fb159a1ce49c387328f1b119c45d84ec8eeb186c38a8ad08ec30c44340861b06b51d768c991fb058a40aa3acc4e302a51d56bb9902a85630ac40f746818c362b443408713159d1a06542861b15a2223438a8ac70cfe0d54340467f838a070c33f8527099a159c3394681911a1a041b582a10546225c33185708d032a1455986af0c362b4436182f9060e29c4154868129ce143c07a8d43207a50049a9861f1582144c5504681860e0cfc538467f838a070c460852708965292331c44d08960b64a1886ec8c6707f431f8351047e0ab471792888c372a149a78acd14ba18fc0fe86cb27821c241a183591552180454880a3047e0ab414496070ec62ae4941880b251204fcb538ac08bef14f419c8501028a1a022e8d035058a4662113cfef02ee3a2a094d2f9044e04a22dfd41320690b76117823505b916ee31d8635277116861e4837307151636118822d04d5161605482b125f115ae2048386887f195c061843e89af179c2f284d68a6717e430084032996557227fca5501462a62260c57d0d721aa2110c2212e91127e09a9556893b0d34a0244858d9a170c241c6b90dcd116631d8dc6887b13e41eb803320fe178caeb442f879a11621ecc3d906f10fe61ac93a929250fde36586e8859b034422942bd80f2054212ec3c508a50966b92856a809718643ac8784808f150c08393370f59011606782a480030004022804b04ba09640238a350d720af43508a06857b18544a382cd0d8e15dc4f7845d05790b3615488dd12220d440fe9293113224ac2998818857b1abc01580270e621dcc3e182bd2522120a023c25d0056036c01386f10d96011c35c86e50dce12d426684c7060e4cac1d183f7059a22fc494835103fa0fe41ac9008859b009c16689ab1172248c1c981fd20190b3636285770056036c01386af08ba120c3e487c326d21cc415386a9059a247415488ec859b00940158027072652648208e8f26a21944204904a808f10bc4dc88cb13be27e4357845d0d8a0e4c2a08047275e1bb448082f912660aa4ae94259809609742dc8259146a10bc4fc82cd13bd10be46593cd29222404499834306b20dfc4b542cd8d5e26e436283932932150402387ff275e1dd448093c10ec20d644b542598baa09644a389c90b720974319864f00562374326820901460d440fe8475108a201c145828d0e4a2264144862d046e08fc4bc8791289209c42ca942f1ed90af6014802705f20c1c48886b1059909662e986b904ba00ac06d825907461b2c37886b90b7218549e08359057a4d7c21788bf1166228c1c99776885f1854217843d0726254c37789aa887b257c37789ce885f00ac06d8117005200ac01390010b2a41021fcc92911ee0dfc4af43f781ca587a15ed3c106b20d0c36593af0dd20be41af856d0ae213bc95183f907ee247415e88ec87f3009c451889f11521ac4154833328010fde0518391125223dc15ec2a926d5096636586f107f1012e12e85770056036c02586f10d96096415e86b90ba6173c4e188d701460fdc1fcc4c708d22394b7b43f79386097401283a314020e4c2a08efb285e3eaa12cc6cb04b20af674e8a2e84b31b2c12e86b90dca1b9c26784cd098e4d7c186932b0746096427e86250c92198c33442599386235c06e8d9f1401012e0128029005628d44308a470b9e255415e8899139223744d2862104720f4cb6087550f560964aff83f8808b000402289b9009610bc2a189b10d9e381c1fb442f898e150c4d8404b84ba000402289b90c761afc42a804b12fe0af41fbc71313850af635c85cf2e16174444884cf129d012e42a80250052187c38989c312aa247443b88b306a608e4383884b0eb62322022c00104ba01142a2804b12664ec442489df0d7e1abc023863b0d7e00a40138777263216842dc86ed05f20c1c43c8900809724cc35f8577071e0e4c4fc84c7279a06144808a0b0d620aa429c89df08be0af46e740478056009c25a84c713f2117498093c30905011612e83f7008a214c1fd8850808b1c4c12e83f7008a011c49f404985f21bb2023c71307f6235a022c71304ba0fdc000854712aa14fc35f8045280e4ec445140458a7e0e4c31d86bf0aee01140258049109621246ad936926ea16842df87a50fde1eec3ee8047020e21a445182390146591421f842e808f011c025849f093a117426143fb86a61e321fbc3f710b21c4c5008955125221f4b7088be87ef1ae426386cf279a1ba470382f90e2600a4013893f121a1ac415482cd0ee649d49d841858d9e5222000c18504ba161430d858d0ff21ec427f87c110761f2c3f887fd0d5a151c012802b0bee0fec1fb885d0bce00044e793cd2ec2) (q (ReplayFast.packedGroup 6 0x1dfa512c85512f228940ae865320a528ae0d18f9694531734039480da9be20343298df8944b441480c815d2291288e8278efd02ca44c24bcd17312f128867c881611e8928760ba817b02c63f7250bd07b035a3d62507ca17141e3a1c0bb9014942f451c75b817d1fd126e676e91df02d644224acc95913723cd2509d5f72641283e0b881731da90a0e2fd828293df53bc50543dd883e006c1ee8bae93d327a44f78eeb02be447a506c16f03063aaa4f4c16102f627a24f9c155080d27164f989c4941717d4302841485630b6c15882d6940f0f1cbaa81549407059c8774a0191b20b6a4ffc987058e0b0c8c1403b806e00ea4dcc1991f79269646b9066934326e44d289a093fb138428b4373878e0dccabb49fbabee056a4d0c9a10332063488549f992ae1062495c82b1fc6057c74948299fe205f475e44079052101c49594c11fa927ce74b8eef02e240da4f8c17302ee3a424f7c17902c63aba4f5c233117127a60bb8eb293cb3afc0b590ee93c73a9c0b88fd093c35484059425f84be099c30749df8bea181c13849d5aafe02624e9d02f02ba446a4e7c5f92701272e2f996b89393273c4e489cb1d0a060c7f949cf939e05dc0b9817b1d25273eb24817502f23a224e5c1812c823afa4e4ceb92c823fb24e2d15f1fee05f476149c38c5e106a4c3d18523aa0b1480a42b9a20a261c7be41cf839e0ae426049bda14a47ec17791ae84c309a4130458f8b1e3f9c7f582c11fd9266e4de899b205e0b148ca49bf858a483a4dec99b05860b0480140b98172466a4ddc19f033a3e5a4cdd18d204a0b1c8fe4025804e00ac0128e8c92b75584a1e899a807700ec4ad49b9937206340c990da937341ac0cc913c934b19544d249b19e9a42c24d6c9ad240a42e417491c4935b26b485382e5212526b617382ef236524a617382ef236913ae49484ea92ff25fc7aa49ab8346438a4d2c9a5031a064c8674999806e26624d3c19d1e392696899819920c52346214920a89d713ac4688f37035a416a4d0d05d032642824cfc18d032e0664894499daac200841ce41cf839e07cc4cdc5830d51266601c80351e41265e4c99083058e42922c7c58f05860b148a0499385860b148424991806a3cc243bc877220606b482e4877834e068484d45878aa621da1c1c587070522e601e88b892532344494819b032e3c724c6c1e506060b5a4c5c6512145261e0d0909c930b3b843288eda92d716b44b5497fa0ee06bc8b8497b832a06647c040c5807a03140394979a29219448a74975a03e194480c49719e9641b40d7914c92db0ba4a974967843a047c4b3496b9e163f540ca8fbe92cf4f3c14743bd80860ef403949619e820654831495f84a2186a4adc0351e5525660ce819521b525560ce81951fa5254e13b827b1e1d253e32b8f00929b195c82949498c5a251e35c9296928304e4aab493f8a4a5d4249dcec121e205ac8ae493985860b1c8c54935843255ba023c6c1008d24ce15b846092630d5c1aa8ae69053101c0bb8828925f3d3c87181a120e124ae0b3816b1d09101e6a584069253418487281951e7d234646881a70322068c78f48d189d6063c0c68f288b5b16442d6818d03263cca465c8cb11a1164649485ad0b2124a679b905b035e43c2492cf7f1cea05fc7884903a13e3a7c0bf8fc68f0307f42a083930f01225635c89028cc7198c225844d112a0b64150836a924715b42b4891f826e0354100491d88ca14dc26c491b8afa18b430749118c1a180cb9a4781814619149ae96070f0217bcb9d490d882250ca483c0d70cce24061e6845291f75194a4b48f782721342479ce63045216122d6c18f0b5923be03696f291db3cec86f819520b923a6534828d15b523967e78ff1032a3c5a46ec45d0d924e9a3b0cfdf21ca05c475847498e921d8246bc1030efe06340ca8f4491a343c42af9132919715442a990ea919344547f282c521e923160b1815d20b1230615582ad1691228e897855f21d9218615588a2887310e443048bf868a0d345d848bb82ca057c7f744c3876e130a45cc0c900e522ce0d1907c903320646568cb70a6e3322457ce951dc60b1476548a991523c1c74a81691d6922a6454913b02fe3f92454c16502da4162451c2a91739227e020822900e522660e085050286596c3f540b1855202c2447d3d52561214e0fa947d061a1bb20e7c1cf03e50f8e1f18852911b03241b4487d82fa05dc7fa4879a96a1986330824f04aa3b7a330c6611d951d56998903e80130a340044227844e50dc75d42278eaa05cc11348778abe1574930458b8d66162a434c30728ea0b5c08b93aa90c310d4553485f9dda40d40b8915c90bb1b342ed485ba45640d423d923c90b3161c30d443780d601c4152406380c62f9c21b8be08ec31d8454b48578362417a42ac8550cae194c89a4855a20a19448864853a32a094477348518ca647c240cc5310a56149465847fd8d9e5a7c37247f986aa0d5c56b476194a60d4c53b47498e921d821a4c349183e5b9c5e94349add60d341a48aec8fe31fc491b855322ad1fc62a8855f22b91fbe1a8834b06ae2e923cfcb0306aa2b9233ac6750f3d01262dc80488fbb14bc2958c748f9314c4a6e47c38f8615742af92488f87458c2ad91608f83047c09390568f7b41a40ca8f468f631904383971308b21b0c5e14773a2ce42fc0c691288e63) (ReplayFast.packedGroup 6 0xfbc92b4163a85e058a1f6c3f11dee0fb477f43f187e20fcc92a416392e226940b181791d692696878816d1d8126864d089a521e205ec89d49a582c205bc8bc49a1a2ba44840b1923e92f725ec4d089a51fe605847f149a5943a05bc7ea49a192f629040b98a0292f725ec7f68a1d206525ee520915b02ba447a462c97b118a43c40b48ff4918b23140ba8fe492f744ec82c815d22f125c6783913b02be45e24b0ce2502c2362a4acc22b1205255eae189c8905740cc81382c1200912f625e882b12ae3aac0bf8fd492af05b40b48e849283009c6eb4903856207d247bcf191cfe05947a248ed82d228e20e8c01903a22602472d29b057e0ca23bfceab1d360694760460baa02516a28ac0e12811120e46b894f02da2152214c42924b10846183836c81b3036472185fd0d961bc408b412f81aa159c4ab40d9a6be4d3c06c82110a2a10342418413285e1044097864f0c16073c328897f11ca05cc4d8460b819e0f3c36e823324fe0a94131859c8a2b120c06c8515099e13344df45158a3a0842241c0d90d9650bc72185fd278204bc378864f0422145424182b900f21b74a1f82bd02a60c84270946a8a2b10344b0448381b250bc097877e842304bc06c942f1c8618049e08359090608444b581750b21120e03c81552b1a0542097c12f08a30d849e0412f8906390c30086030be6193c06c8451019a04e40e38563099a10540978515262626046e5801b0baa546a28ad435045e005413a412f8272036406681c70de2193c2288e430c02158c9e083590bfa1b2c524942f025d120e721864f01b2114430080cd02725434a19940f038e225c9898563045e13a450744518796159ca2743d59ebe101a15cc9250ca6073e4ac8f5c825f215447682b91459036606c83071c86036435d86cb0bfa04bc9a7864f05ae1b9c11783cf0bb607ac0e7836d11de27ac43641cfa782193c72186cb01b21aec37382d7269e0f3c11785db0b2a250416d86a70fa21804228836111ee158c27281552a662a5a097c6f1025e519a06cc64f1c860f544a0851501b210144e440d981b24f041ae83590c9e390c1ea89410a2a180430186cb2896073c28989f2839f562cabd87a70a2e0a94a5e848300360084b2988808277185430540d98c9e390c1ea8941078e14541b6813b09a21b8c30185f304e24f041ac89030d961bc40e7844701b225e496a89a0839f0f1c09d84d1061a073caa3954502a252b2241d51b286a120a4a0c6010be628cc20c856114492496492897092071b2c378812f021e007c07580e914a9145630085f30a2a1e9c4a089f88a2b158c2b3944a87ab4f0428a953907aa3d7c1b0886d90da58fcb21486d90da05dc0b989551cdd21b67a695b310bd0f569e085151c861b2c378864f07aa0d6496a890312c225ec26684cf01b217f41b686e1061a50fc436497b8a3a240a4b0c561089d240e28a953907aa240a492c97b2c6e4282481d2d5116b220c45a95a90332278a45ac8b5033a06640ba8f08916b58f40bf8fc087ab4f0428a95391c8617f430185f306861b2c378813908a252c44b083cf0dc61b7447b943f0ac60d640e289fb02a209c445a80190c2a5844bb583d51336240c1f188e914ca1bbc52749039206269449243d587aa195c492898709fe2d7c6058b4a934b06bc8f849618a2a390c30093c10d960d641af86e70d2250640aa856309c923b6328865723f2428c0d78f828a2b390c300864f134a1a442768a2f11da14542668c212e2d14565178e430c02269434884ed0a2a2582476ca2f134a390c300869109da1b74476935f0a3654cc2b792a3042123b6327844f11d928be7218601134a1a4427686dd27820d84517442988523ec2517c451145e158c507d53311ad26964d28a0f0ac6101a507c9a5099e133472185fd0c021b2c378864f09d254cc5078e430c0213a4a9993c108a20d8454bc9b91445283e2b784530196519c10849a59c86180428e84e9283226924e2c9c50ca6283a538c8e512fe05c45384a918796107a542c6af0bd527fe9ec94770fe9261e4ff898694e33a940ca8e7c94d329a44bc497592ea4272534c94f02e2253252ec6510cae478a52ac4c12a3502de05e80c3016e39d2529c2b50045292615e8a490d7250fa3c0c3510f01292603c89d52ca6546a521d54d09d529060c08a1d02d2438a0e7c6e30dc20c3416c9547002a11c40e79576944b1e9c4ab465592f22154512815d0ca928f628b944a94771abc93d49ff93fe404c1608ff8905720ac25e816302f23a0a51cc17f03023aba51bc16502d2059c7754a358c5e09c2519c5f32e3528ae7968f8905d23dc24f2c9e520c63d040d6912293cb27945158f2c93cb069c0d090b88573279415c4a2f91ee0f3c476c51511d9279632981a121a1095686e825521c526fea8688a12c5d26e632b89b8934b313c4c5c9e913ca456a030c0cf00c1261632b898a929f2614329894e92eb194c8684961989e12f24a6c9750ca625321eac65707a923b662788d7937e26923bfc8d7145e1dfc4768960937f195c4df4a318c9e15fc2be896f101928be32b88d6945b3df43298fb4937f19448fb49a5a3de194c932492ba34626fc82748ed831e063432b8f2c8eff195c3bf48d791da235c0c7818d1e45235e7a581a120d91dfe83b8f55034243aa32ac9750caa253225ec92b097908464d288d70422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126a6acd231245a12448574d3b8b8634ec97d4d578d764edc2788211099e22826aac3310939300635786ad18012d3619f833916992d4619f833916a1352e2f18fa69a931b249c74d438b9e015467886ec8d67212442396a326990236359808c84df0e4c1374049809258d269ec45d288134ee3b389489a6f014427346798d9a1ae433c4d319a7a36ba696d5131b4112761a6849d1b6133f63898c1c91770ce430a86af0dfd21f66d98d5302e233f22e8c5d124011d863b088bb1d760574745485f90be21f476081731d2934ae06782631b95348e108941a9a3f21544bc815f129d074e12482b503a5347615693949a37442c76f8165203934662fc86010cd1345e35d82db1a271a6c3734d118d221a6437347718ee24762686d117205605947724d0ba446194490d4975929a25d44a74d09934a3b5a683c6f30bf218041ed96308ee7438c0d2907087e70fcc3b94d01934243940d8905a99f3075cb864cf7853a5bf2678c22d03d9056e3e8815b1401257e67b895f217606847cc495f8346069c79745878b0e257a5deccf119de068c79945558aba15522c3c5871779257e2c391770aa245b23b8cd592326257c77242918ee20a42459c8b3227133de7a19125035a4192678c1a719dd22ce82b816724790fce1f988b299df3e7489481a1217d046e08d8121024e3f22676d1e11f2609e48df4927924e041c4e84ce999d20644bb84ce9a252066c7a343f387e6267c834819f20c1309e36f86d90d512ef62ad854d22e126860d281ab20e515662ad90768aab156c87543f38322063485f43f1831e063479341df92aa3c6a017c02f0aaa2a9a017c9a1005e077c8bc8bbd2a0a0fcc5de80e1247e053cafb802328720fc40338558977b2ef491f43f3a47e145461343f183c2078e18387f483bf00bc67683f1017e053c0a695f707b6008ca3981df03c2078cacb943900de019c1c580972a560a9410843f1aa0a33a41f9818107e133b62aa9580995b09149b84c839f3a42fc0ca9166805f1554553802f134111e647a82da805f05542aa8aa708f215540178ce3195a48fc8ae81791dd930a661492bc805f320cafb855508f232b46768aa7005d33b694981eb2c9e174ca2a826b29a6270a017d5f719da0f6c317802f138533b6ac09179247e309e0bb8f0688f31554553855519063384a828c27247e48f423c90349907320c1839704990715546418c75154e33a691f915d2a0a05d481a4c8386b65af2553c7c9196e150464147a5954e1e92673c1771d4d29be19f834114dd338e1a08339151d2b3e404836c942f2b3c50b916499c30ce419f8b5288732a7c21c8ac899931bb437486b928f532e675c816d21c532b615e80ed01c24a32642cb8d0e262e2a63acc75067a357a63acb53066e29ba614d22708ee11e48164c27994a306e3898ca298070ba48e84beb84c625625eac0d12ba20afc20048b3916643c25e1c06f00ce115a5dec3f302e641625dac71726812ebeb8a8a9506762d625d6c34106722a5251cc0d1286528be51c8a2e96eb1abc35686b116e92e969d5869b25192e6e14e821097270f141df83788c37188430d4b5585b24e643764a65868229922aac55516a92aceaa6881e86170c2c5594b638a4e1b92224c449088601ca5aacb550a9a154c8ba42438486008a2aac5490aa92d56934855d22f115668bc81771342561478345558aaa15648bb4a338bae28ca5a1cf5b035a41f2441c8832b0a2312569cad31fea3b040b290f0943b154c50e4a39869e28e259aceff20a2059489949a5966a269413b827b1ce526964d28e78966b254c0b28ae795ce09dc13d8f3895cf3cfc13c90fa92a7254c80482791e2922fe58588bf17dd2b4e5698fe502be3a52569c17102ba3ad2568d0d72ce244ea567cacf032e06547cd4acfa17a066c7984a91878e2a4255cc62715710a7e7dc818f22750a6614c829f00e52b36292852f18f12b1e2fc86010cdd2b061548a3a957351843374ab3861201ca554d3ef19552a9e15682ab16852a861a89338893b4a1424e4a99840e5bec30dc6190c352a5e00c96ec94ab0aa43324a4986865792520c2ab030e1cf43a192a110824fa251cc357160128ce2e795b70a4d28be615834b167528762a8916e93f356a44fc90d7032a3ee24d3c1a91ea121de1a383530f3d1ef62908b108b5b21dc50e45918b5a16443de8199134d28b65168db51afe06a46844a2d945a36440ce8d04945b063c0c98d2a930b5b8c28b497582ca215249ac98512e9245e06695bc9183039ca04437f868a0dfa40fd06f2c8516b609f85ac902b047c49a47dd8a621f723c6c8c10f190fa62a483e88c7b14ec40f460b819a182a304c1310d3915ae1e2856a8a6718242994185898e06121e5c6991029022eb3089168097012c04541fb807207ea02fc3cb00bd09be31e826e8b7b14942de41db8432076a512c6b128010e6e36a839a943b3de479181a31e75283e1a582e294071c4c5c949fb86ae0d3c3cf49f98332067479849f3832606747a2493fad4214c449f49b193622c642798b1693d71c5c3898b3093c7035422b452d8d165a72291c4f52a690f061e0839e8a4314842968523161d14865968521162926fe17382e5212926c628184f91651269613c8ece90a347e4428926692e3143c2808c6087e745748bc81811fe90fc681a817b20b10fb61f692631e0e) (ReplayFast.packedGroup 6 0x1c1471a4077809a01dc2b18ce480ef01dc130c0db06f6013430285f50aca106434786970dd21b94351851b09da098439d81852666001a130c5fd1c86037c06d837b009a18142fa84190d1e1a5c37486e50afe1604442956312ee4eac1af942d0e6233cc4988e1080ef3394026c0db06f6181403b84cf009a03ec00b826104da03342b389d484db098403b84cf009a55246fd941b099a09b44f780d11aba0eea136cd3f2a9e1642130c077009a552469f8563021101360268077095209b430286a309ca133426786970d1e15bc0688a390ed223e4030826105b21b9a130c1550f3617f430286a50bea0b7413044a98c0a1a8c02684e500ee131c06d837b019a159c50589d52a9e54cc00b8d251cd2586c628426d9a62231430286a309ca17f472180df0a8a25c2026c077098e133426786970bfa181435186a50bea1a3c2b185610e12037c136876b009a209c0aa8769285e0184a2b84a9101a28c4a9282dd04c25612254c5351b6634a41d8c1951af101362bf858100ee131cba3826d0ed653ec02686970bfa1c2406f85610ac6036c015837b0afa1a3ca19966f285601a4a78824d146225bc24386e7076236cc6ff8d5309520474845426d80ee158c6964109a85e164203bc26d00f2036c1bd86970c0a1a3c084892d019a5b5403b89d4925b04242b648019a7236b2084c69704da181c352868f10025b54374835f0a260422400c26d2b7e15c2254c92d1ba509b634b86a30c0e17d434786e50dd208d440080cd026e21ec254836327565034a7b897704da50bc3988d831ac6068468a48018d1e1a5c35286a32d1e15c4400840d0a3534ce2fe86070bea19bca9289809a5b34b4a898d7d02ce34ca400c8010d2e17f42be857f0d1e1b942b986e9079a08d43b280d126165cc4a86953325ca34c270cc6970d1e552470ad63b0dd138361af832499f7181435184ed2a66362c67d81651aa1382e69f84069bf700446fd4e059e1a05f47384e0382660c0caa380fa9bf7016407d4bf58cba2fd26d0c35b06d51e2e9ad80dc875b0edc1d6476f8f161dbc1494d7b9e0635ec89b479b81b60deca15961d141510ee3cd843a99d7034c1524791939609ac4e7879103e133966728ceb1b4205f46994751a9c21d42533c33f0682299a4d5d04f02fa3bf2451c2a9144906466fd8191135641c22aac555114536766ce8f4e9bfb1a4ca6782d0832f417c0ca8f3c8323065c0c8905e9bf74554856818d222d0d363bc834d1ad937e6206844e9beb08a4b9e49e59f1a42b40d091168eeb068473c416d91da3a240b68fdc869b0d3419f877492bf257c2ad89e49be7034cb6b4def86c2101a2d6c5ad0cae27926f6c653268137ae0a181411829379e06696ee9bcb05546f1c51712f537860a18b509bbf005c07f4da983a24be26cfca2f175e1dc26cac501223d297652e92390ca6476a0e5c6cf0956362425680430ffa072a13bc2771b2927f681f817122cd1efe36789fc8523195c14887be9b3336a46cf4a0d941a36640b781811fb5375e12282be937b375c4de90ad05d246da6eed59d10f61bb26edd02f1dce05c48ab44af8d9e567c2574dd9898e34d262ac5fb18a9148691f971f0a4127f64fe84ac937f033c4df4dd7937a0b9c172908c9bab37540bb81611d31375674d816b20b526fe07896309253019cab447bd925226fc8544539a0b205f478345218f7a14845948539166137460c1816f1d0536ae7e4900705de408a6d4cdab02e6438242cd243233248ac43c88588737092c1cd427784ee36a2130c6f504c257ca6e7d1b723b209e47c64dcd824e047c8184261a9ee09826e3c03504f63d4a683c6051a0d22c62558043116136263458691095932e67758d89223d28368ff902702ce444a4f4c50f0a022ee24c5c98b13d2283465c44fb8a12328c27d8cc68853371c2144dc99b9205ec0ba8fca9b935c7485a4dc7884210947d44da3884625c24e9cda313a5299619f8a649b6f36dc83843ad875a0ecc9284dc5945258aa6e1c0270056411a6e0c4cb099201ca6ded155222e05748154a298b9628a26ddd11d1dd205948184db9807200d47b449d393a6455a4f8cfcb2b72417a414c9f1105136de7e581711d4136ae7ed81611fd524e649c8ffd0582408a6d4c27b1ed1369e88d902f02ca3b9a0e8c1cd03a1369611781ec9b47368c0b081731fc1368e87581671fe1367e887902102ba45426cecf1302ba3cf26cdc10101fe506c08541fb816a07ea6ccd1ff221e05a48104d97a47a124c85b4d95a98e3dda6c9d121206a059477640f1819e03c4a2f4d8982ca40ca6c3c13125a1360680a8ed502ca44026bfc5510ab6484a6bdc16520a911bea8280ff08de4a52532c33914c935c60be923c9adb0cfc19c8ad897bb57d4af881f094eb0d0419f8a748a7f22441b243858d72174c1c2448f891e125485945358a7e14e429a8c728a7f31e429f8cae8f371e6c0b081771d5929ae9d08ab48fdb1b143648bdc8fc71b243f64731867e0d0453545df907e1ac48d485df0fc50cee35b833b0e6135ae2228627083535a6a628ee49acf56b43764d6199961214667461786820cfc536425b8c2e0a3411c825a9abf08ec11f8a5e8e6315d40ec873089ef1b0429a84f686171aec18586e89abb2284108449b8a02143c5fe42ed88ba0e4c362883d10764da49ba968b29324c3c17685b92522)) (q (ReplayFast.packedGroup 6 0x1104223843305b222640858713090e050c1cd89051bd10e6e243937f09b21f9c3918d5b109a0e6c1eb8641085a027c3d8439b890e31cc360940716250a062b88833081a1114220844709de0e6c2228441088e134c0a1815505b220343bc82812b1e1b3c37486ab0d720b2437f88350fc24a8429d8c6b17f22db4b0c85ef15dd0a063bc828110f920369da958f21e23ad40bb91208737103420583ff09de0e6a185c6cf06150e6e406810b800e1bd416c86cf0dda34d4ace892d0b4e28a4307810b04920e6a496d2cf23112036269958f101a217c2a78898901b134cac7880d14ea241642f824528252036269958f050232ac06e8cc1101a2e5244cc6ed276e0db44ff95ac9067134c28d475f976e30ccb998bf88b1314f43898589145e1d7a406c6c915811a262bb868910411f96051823f10651e96100930d29311dce0a196d88b13050c9d9437d86fa2d443d2871301ba1b0c3b944db8e26326a1bec1430e264d0406e92b90d8616c49c288988443189ca4f4123a79a1b3c09186150c32334c4b98ccc824732745c280f5067e1abc50c8a15235220f441d883510de1ddc95084db0dda567c2c186e90b721f9435c8c17199a050416585b1148216240918221037e0df23f2cc7b170a1bd42608ccd27e22b141228b2d282658140518f1289b70be452a8bcc85e30a745ee830d06d90a060a1861509b6117c35793dd101a1f9439192fd1ab620fc8d48b6d07ae2b8c5a480a323960d44bac8657050a0a042f682f12d35136e0a18c6b16f2136c97f91a891bb050cb42891d19251ace35992b0918b32746588bcd182e22ee1a392ac8fd34d049bf80dd0d864e143f488999476301243ecc2b02864ae41fe8b3a90e718543898c9d170a32c45e69727067e03d48d482a91a9220ec512968b0aea0be46688679199920363f3935490030d7437647fd8bf6180c33443df803600841ef88808fdf06c46db468f8d1e089a3f6c7ef171d1a1e66985371981026e15793d90136217a130c68704c11f262a18c6c8f632acc42f479b85521e0233dc67b106a49d422c87b118cd19ee37f87850cf63004a728c648ee73054a728c788ed74a142d8475f981a0b8c0a1863b0ebd1d9674d907707de41d20efc1df1f811d4669f810101fe54140338017014e164239dc73b1eae06740cc8f2e8e7738e48bb40d181a21bb2347c68f10bd1c9e5078b388e0b1c044fd46a5a43610947c646a38afe2b4a1b8c54303162df46488c4b069e0dc234bc7730326066482f446d87e611b4680899f20c1181e8348ea902be41f2176cc0d152a0b8c5fb82ed180915f6303857d028231ac6198377155915f621a8c41189a2ec4552857d18b51a3e0cf81b31c0a3d3a331cc83285e17d2303cbf9086a2fba302c19f1a0117f62fe86050356067c0d98f368c0b17f467490f1034e3d6a2fec5fd0c0a269c87246058326067479f45fd99d2459a2bfd54f0afe16422fac9fd1de5160e349887284cf099cb1745818cae37a2175cc2505d6301a2bfc1112cc6044a176c2ed1f4915f617693fe8a9f380ca734549827e2ef227ac67f0cc512a6b8087268917143c45d446d8326268218fc2ad063d0ec62a48a1c83e713240f943818a564e2a1b9c6c10fd90c26348837285bf0abc23641e980da07a2025c511009509b6161896684c31b14947420792ae25ea100c54111b907ce6c487fc81bf13d444c40db866e081a059c5632b7901361838c74800f013400380b302725704059804d01b637cc2fa85fd0cde037c18380070d2e1a942be857f0d1e098437340df81b602cc026860901bd036e00380b30272013438d86a5009a001c059891701b60dec2fa858313be037c16d82df0dc60c249e540df93be17f42fa866f0166001c02680db06f61a5c30386a50afa15fc2c1868f03e64c144b78a310dce0d7c192870f1b3d02ce00380df283602cc34b868f04021d943d14201800e348c06f40b381be1a5c34780b30dce0c1c10040df800e1a5c351857f0b02037c2648ce51a5a1dac1c040df809a17f4136887d0f92390c06f426d809a17f4721826d01bd02ce1d8804d0d2e1a8c352868f1c325a3c02880b28763339400385fd1c86037c1e786e3009a1a5c35186a50d1e09b49ed84cb1a5a0b6c030807929ee34ca136d42f0f9234a46d98d5302ba363c3b583b084c302a4117896e8403506c003412d845e02a2003c6970d1e001c37440b3817e25840594007800e034618394e680ef1034068950d0401001e34b868f0dd201dc096806b00ae03540038e0e825b013434b868f2dde1ba203bc04d01b61a5c30286a31a5a01dc272875110021dac25680bf1aa239a46d78d7308f6153c2488c8e80ef3394696804d0d2e1a8c2bf858109161dac25680772ac6383a03bc6a30d2e1dac2568e5301b60deca798977285e31bc0968d4e809b036c1bd86970c0a1a8c35285f50d1e013403b82612a9234fcb47826d0ac61074a998e691ae606946c5426d8d4a1a3c351869700ee0984aa4968f009a036c1bd86050bea27842b0961684c3098403b86970afa15fc34786e50dd2241411a813326161134aa393ab01f909862b482610ae101de02680db06f6181435185f500ee139420e875104da131ca998cfb296239a44428c511a4909b602680770ea2036c1bd86050bea107435184e50d2e17f43478e430dd254cc06f8e6906be) (ReplayFast.packedGroup 6 0x12d4277831505d6326c1f38c90862b33041f38cd285d71b0c1758caf164a4dfc29a96c90ee50bae25a845d07ce0dc4595409b8f9201dc004948b0622133c26684c70a26062c06e935f05d6026c64881070c0e41f4aa48fd302e642da175c35506a22cea04dc0dd26be13bc04d8cc118ba117436481070c3e181c85f8d772a920c849c7928d1729026e35780dd0d86026c6258b250c3e501c423871d23525dec1758b7c8137037437a84b508ba0c54366811701362c241b8c643008d026e06e83150d9a1174361861f06e2179431886430f9a2ccc9c7809b15c10dc622e804701b90c5622e85bb008d023e18380f30fa10026004934f062a023c100c7130fd9023e18a87c900ee131c9af8009269e13bc389865b04020fccaa481550cc6144c2a0808e862b1f2403b8009269e131c06e8315185632ac45d8cc0862b1f2403b8009269e28bc263935f099e133410083f3027e55240aa86630a26150c0c583711922302c175cd5d157508069a7835a811f31ac357875e80131f2403b84cd099e080445084c726be002426a80d9175a207a004c7c900ee133c266820106b6131c9af88a1051613bc175857d0e261c9c32d857706e600242ce88be80131c4c3a483410012023c35793ad08ba20f441d875b1a82188c12d83150f3d15f603b84c706b64d7c2be859d8a2605541f9457d8f9201dc2b084c70402133c26682eb06b64d7c450962f0afa506c113457d860e0d6c26a87130afa320c4dd897e85d70d6c9af8a2f07e655241768662840308042898077098e4d7c17586f10d96045c0aa859108c750bc20342eb8402144c03b8155098e4d7c1ad83f284031f2403b851b099e1334263856126be048c8bd82011aba0bac9a0836d0dc611064bc893503322142175c4c70ac20bac06c80dd270a13bc23185b126da21042208b750b3a1bfa231cb0105c62fdc3c08c0c85d70bac1a18a2f06d61b8c4bc819f10a10baea0d84ef05d611063d2894885d7118c22088510b720baa220cb7508c60374351813f0b3a1bfc220883518564a842d8459d8c3e186462c4441a74a2dd437f92c10cf620ec606845d0881118e5ba82ed0e26196c2a0875e85d72dd430a86ff106a4a84389878d24660baa176c48708c508063e480770a36048c8bd84c709de2a8c10086b90c0a0da41a197111c8603642f980dd128e167437181d505da357c15683172df61e54357875b156a4a0461f460584222992100c7c9154601dc26384ef2e224f0406c834301ba080410893408403181437f883b26ea1f8c1718bf7180a080460647e39abe0ab454c46058d5e1ab4653446d9a3e552453443f387e618142364689864213842c440cbab1e1a2406547c980ee133c2668561112219cc3d2c6e306d91a2629e958e8163117405842eb85d62fba33cd24d248a11ec81f457f8e262fba247c71318d5111e84083bf2b364604234444196b230343f18c22850b028c97e8d5b2396195c142437d8a6e14ec62f404985520124058403382961abc15583330dfe00cc41a85ef2d550c2e36788ab0e050bfe3648688859b359c1b64009963a32ac55b8bbf0012301a14ac2ab01ea5422140cd59091e365a042c35927f901de2b8808525460a0428988390d96390c9d793c12e4a17cc301860102020b3414a84ed0d22567c03b86e4852b56fc8488294859b241c4004295a7820d649d7881f04e22992140c571010a4a8ca4581550b2234fc28d840d080d01de03b84068247594c1ef410b843a0a5417f40cb8a8a1f22043c66702ae4c840aa80872eea001a042c0850ae2112c2268b54810b13bc2b88281010a032c28983ff0816111c220812306161c4c0858c790a8a0df20e7c0e72122413496740cb8ae2021428d8185077e5a1cb9282cd1a7e42442034085850215c40428513088e110427780cb0e260b6464d8caf18f2037437685b90c82117445d87ad0f4a30544248ccf113219e45c187e31995032e16c8cd3118a226443940858ae20214389848701961d4435195bf10bd032e18380ca81a3089c3f7885e81971bb4483836c810b15c428d8085019601ac03783cd0222034437683070ef2073c2bf8406839f4b1c40f40cb9842114c03380cb022236841838779103d021647f84ef09c61384728814f029a2684035806f079a2e4c96380fb0dda073c04288d3174a0be415a9753114624924d0c4ef1842114c4d080cb05f20c1c49289a7039e228e3298c5d17be2e544a8861f067e228a4d3c4e10de6258419094b693431bb444c9505027a231c1b6465b992633045e38c0f09164d942d846078afe1a8caa68606800f001c32d499f800e2fd2078c00701e125de00389be92df001c6c34967800e4b424b0c007184d097e003825e92af001c5ea492d800e5b32482c00728cd23ee00388fa90d3001c4344533800e14ca1e5c0070795045e003811690fb001cb7b4753800e1d4a419c0072b5d2046003881085ab001c16a4703800e1c0a406c0072a791fa6003943e8f63001ca9d465f800e197a354c00728c9183e00394688b13001ca354401800e1002052c0070149039600380e48a9f001c96d44d9800e183a1cdc0070d510a062b884ef1066111c2208445081a0a041cd84d302aa16242a784d302aa162469f8dd909b1162629e8ad289b3136438984870fd113669db858887370a042b88833081a102c1ff84ef088a))) (q (q (ReplayFast.packedGroup 6 0x2fcc051884507550c2e365830b0b77036437486ab0b76181638b81288b7703642dd8717181116ee22e871715fa2d4c02483aa86172c0460e8c0d16b24e142dd86c90dce1ae418545bb820e1b242dc946f05c61214185cc0518460e0422e88230f9d00b641c86cb01620d741ac83610d764ebc37383cf0b7208cc016829b1aba370444b813501b20b5c60e8c0d180a07540f5838118465d743e9402d86ba1b2c35d86e701620d641b095ad005a00242b7402d86ba1b2c35d86e7107223bc2dc835906c20a2c1a18605005a1214171830b08ea16ea185c8070e4a16ec0fe830a8c0b1b2c37887b08b772bf42c2c71716010c2e31f8845061608e40518a8c89af1aec9d782b10dce04d4293446f912e01dc166889a87574d3c171439580ee15b2133c2250b0903c64bb80f104cd02c61ae8359072a22b448c81590da20b8c021803f0d961ba437684af275e1aac2dc896311ce02c44ae4395867200fc1b0803d103d0c5e1d583ef26960e52185c36706da0d0c6b7425b807e37da0b1d04d2ce904a60b18ab1062e2ffc12d87b30d361a4c5dd94c32536024c6528b1906a24ddc0948ca118c64b54b6f425b8126329418b835917fd058e0498ca5062e2ffc0b1933b1945058e1a0816316e60c5c5ff8093194a0d641268b190f6e524c63180a306161d8c38e87572ec246a412d8c3909de02fc20b817f02f220dcb0a846f1e190c2e58c8c6327ea0d445dd4163862e2ffc04983f91949024e58c83570f6e024c64a81430a7a058c5b980bf05ef46a4bb3883482c70c5c5ff82af012632540a18b1906ae1bd405f8875191e4a3436781172755024e60d816316320c5c5ff89dd05ee204465695f50c8e318c5dd942f0126398c65080a307f607f46478f69067e0c2c5b942f79562318c5dd8b190472221cb7082f682c72c6463180a30a8a1474ac08fb925aa502c0b1431789ae328c2dd82578d962eec1a382ad04ae2dcc35d830716321b9c11f85b906720c5c3ca936908ea1812303c0d9275d1796322930889af179465286491cda095c5b98c8f095217946528bbb020e1b241a382ad0c0e1edc19c81410b62135c82f879326da06f46df884105ea1bfc17c81792e120db4ae18ea08c0f27743568909193d179612b8b730d76179465085c70d9a1e8a2f2c63b0bca323c1a78937108e4a0c4388b188bcb0ce42f286bf08e6095c5b986bb0d9e1ba408b82db054e539463145e584ae0c1c5b942f78cda328212bc2f7194a095c64785430d820ccc24e8b1884af188c2f28ca10c0e328c32386d505ee32944ee89d913b622542e38c9f19ee318c55882571009188e17b8ca50d862eea303c2f70b75179617b8ca50d7e2c6463185451aa90bde2f28ca30c9239b45dd8c8f068e4d3c65085e519462eec15581070c0e2ac419782f71631181e5dd864919ee16e4a378b188bcb1794302d34f1941179658c837f177516ee3898ca489af0ab426b8543194a4d3c58c8ca110164e3441044d7868e041c0da87472506202c58c442d89ae1aca142c42d189a0a149d780d90bc90a163028be5085a31342dd8b6106660aac3038c4b0c2a03646178b07069608fc6a6800d0f2a13bc1428c431c8618042b6856909ca0714480957c8c0f10b462686cb085a3a746264605885a3134302933b189518162168c4d06b203646178b07014610b46269377189216ec4c78ba910ca0d440fe8f6b2546502c2f7c0770ae510b65d486c3085a2f94156833929ca30ba216c42d153a2c1c5d48713189630bc11c96e1110e19b4624442d8e26312c5d4829d0c5257d40ea8c2f160e4ec4425886f26d210b42dc84752bfa3124b618c46885b30bc9d8884b1ab6028c32085450ce219ac2198647085a31242f7941c828b05540a245bb988a16ec62687170bcb20e462545bd89e616f22ddc71518890c2e0f0830a8b3b15dc3628d3d29310a26403946f0e4a068414442f7847e1b140fe82f68a7f1324265853e8b0b398c2c2418395860364562417b830605ecb1e457d8e262c0a0a2c339028a3652123c6bb0d9e0c1c9d586e70996149a121c247048514d629a8ff51e1a06a47ea45358a6a3c6c0c78fe48a6b06740c98f0a88db05040a18c1687531a5c89090b7031a45721b9c7a50ce10dc626a881e85d714d4343409b80ee131c9af82eb0136002426784cd06e20dcc06c84b509de0ea464e83e719250ea630a80d9096a13bc1d4941b2e4e1abc2368b7f01ea5ad48d4446d8d92041c1f38b8501ea34bc9c743a98dea08444349597045650e445c859086e70dc4175809b0c2a01dc26380d9099e13342778bcd178e14dc5df88dd2d621c8c544883f1aba46a45a443718e26026a175c077098e4d7c289809b01b2002426784cd0ac20dc43898c93177e0bac58e437180ee00241b984cd099e144c04d8615098e03642b084b509de1c4c1d48371189a2c9c5bf833f2ec203d4154883d144a1d6c17c9627157a22841b6437189de12d406c837307524d7c22e8373096a13bc1b882eb86e6506c083835105d605c21b8cb0b06e22b8a0b8c66320e63f340ce81711e52553c75142eb86e6506c37a82eb0b221a2440f8935114229d21d4cbb1178e2d2422e837086e70c1c47f95490fa10dc635796b72ec10bae37a954f080e3d7c344846c8137026c3e480770012522c26382eb01b90c5622e83a9008e1f3c2f3930285d7) (ReplayFast.packedGroup 6 0x19fc14180cd0532018436b85cf088a003c04b960d053a180c6fd8ba5019a003c21e40c584b619fa030c061088a0dcc2b8828308060a640e180cd08e6175c2ec85cf1a0655146e580c52756315421ec80313010dce22280610ad1031632e825e80c30a0c14c84450c4e133c03083db2eaa144c51994b3019e0dca030c283053217642eb84cf0dba11cc1bb8445018a55ac0308372818b10f414182990bb2175c26780c5098e12d42dc8445044211cc00a801108e2032c2c482a708de158c279876909ad13ce06589cd124226d44d783151365135e56886f90dfa1bdc26b8a0913ea14344e844d789ae29144f38a11062a24f226bc7fb0b3a275a237c0c50ed216421d5c6cb00121c2a141c3ab08de19fc14c85cf0f0e111428983ab087a11bc00a8dfb04b6559414194611572032c3b4960d06c22e941948a651b2511be2228570887b1b2c324870b00125cc21d5c2990b9e1e1c2898473098e1b5c2b181171d3a0eaa21cca111382235431e82e28713013c407847b24b90df61718bfb17fa1fec5f84299853219fcb8584451a320df46b58627082a017400a83892b9a0e2a1c4c05900b601746954299ae16111468c837d1ad6189c20a8573099e133414c805b002a546c695805485335c2c222837d0ae6133c26682991a3235ac3138415019e225c11595cd0716006ca64437d871211141be4389888a189c334970b099e133414e867305420e2400a80131bf65e04a30838b00aa345c0f643ab8196217a1c4c4cd099e5c2c313866904621b84bc094610ce60c1c00a801319e255da1bed70b0ae20d8c954430b8026005402e83890b9e01546a186ed05a62e9212bc6ed06c615ca0c1c67f06da0a84151846e816318fc0fe85a280bf00b42af915320fa0ba48a2402da19e484417491ce801b157c83c40098d96003426a830b005a02c41ae835906c21bc400482570d76099c9d786e706ee0f3ca6a805f2a924d3c41c8e431e4a207c16b927f066e17240f5859528c2060c174837d14563d242af843886fb06540d791448307060c27f8765033a430c86783ef1d51060e5158f1f1e66154c21c405f801a017c1b084d50d7a060a12bc00d00be0d841ac80b100121354016835d04ae060c728881f0cb20bfe38b8ce084af002441c8e6d0d7a192c0e792cf03e6207c4508333066e31d438b8a728307164443184ec80bf180472140098d9600247218601072a15bc27284cf0d22017a006c6cb005a0c2c15680b106ba0d641b0828b06860bfc00683ab047e4fac3ca879325fa4e4412b800909aa060c21e8c5f06fa1b2408384650ce910f627c84d684af095c26e86c7269e31fa1d5c02d001a052c1a1835d01620c2c17f82ad0756095c4d886af0bd6036c5908a5b05360a5c5888dc1087a4ebcb7f43ab801a00b418580b106b20d8400481830ada036426784cd11222c945428b1a801b0d0c1b0835906ba02c4016830b05fe0ab40068b1716521abc0048183163e1b2422e83ab01b2133c266889116550eae587828b275e1bb4318857315ba16e414e843306662cacb4492ab0c6e0eaa0c1c4c70ad900361a1836106ba02c4016830b05fe0ab40c184ef0136095c35780db157e0a7414d8297198e18540068b810cb64eba0c1c34306c20d74058802d06160bfc380828b09e6198c06c866b099e133444888a118f2060c19b972e8cd720e46634663868602c4016830b06ba0bfc9d7830b005a0d8414583430cc513ce14584f3275e198e2b68c7717020cccb9744f38516131c26484cb18ee2284b57972e85ff142441c84f30cc60bfc38b8c9a85ff1abc3358717055a32bc22e859705fe15d46b0466b855a1abc06d828b0e2e2b0c63c829b052e5cbc6e08333275e2e0a331c717165513ce2a3828b09e626c429287b502960ab49b983330cc613743638717269e2cda331cadb14ae198c58d44f38a4a052c156823f27d61e543cb92fd0e464e4427993dd0e2e31a232cd341053a299226bc39526be27e2200c333066e293a1bbc6a91ec509ce317827286170c2c01680b106ba0d841a1837709ae03742dd865884e71004139465997922bb432c8333066e2d145418663a75e0a6c14b865b9b82036232cc23f0e562eea26bc29d05460a8448484d708de186c0948b4517922bb427c800c86ef1b2c38b93de861700b4058836106864d3c36588391c8603742dd830b01b2132c26486bd08ce073c45094d3027e12ccae18e5728c21c5c0948a8306ee2eaa185c28b275e1c5c5768bb32caa2d12016c0b106ba0d641b0802d06162b941458659053a0a8c1508a770472196c2778a771212135c5cf8b3d27420cf4af4465b8616196414e8a7705420a8c5ce8909173e2e6428184d7167a4a2c0ec833d232d135e48486cb09ad19665ce871717450c2e1858ba30b77188c1ca430b85460a74150846e805b02c41ae835906c20d0c41c802d061623bc2dd800909aa18c42638623022230345808a9516b22fdc083833d2ef118c616685728b7710dc14584d529a618c42dd86590e2e2a3a32cc6310e2e2bf463a812917e608e45d08c111cda1af432581cf103d18c65808a95183a2d645fb833d01463e3c2af8f4e8b771b2c2dd4623898e0362185c02d107202c41ae835906c20d0c14d82970616225c1ca43ab90361962185c29705360c2c6e086ed29aa0eac2c38c1c875716e4145871715fa)) (q (ReplayFast.packedGroup 6 0xfc255948b2b2e062438989148277010c01f8085095627444d789e70722028c45e40b18022003ca568151104e1a646fd851307b6010c01f80850956016402b8041002a00f402d805d0da216dc2da86ab0be6170cb2885a11b9604ec4fc873b03be02c40ba89d122d6124c83e413b8d4e1ecc097c35f2b3d02c6042803d007e11dc4fc4085810a02c402c805d091a1342058c0b102b202146fd83db00ae010c020800f007a00fc41385132bda1a64355812f0b6a170c2d0957f0ace27e40ef817520fa45a423e8926825f056404280b10a2657b402e80590312004400794ad02a2209c22d83db00ae005402d81952afe0dec1c5862b0836372c09793d9135e04ec478412f82b20214af68513008600f401f812f06e6143c493419582b2021405885130022003ca5681511bf60f6c0b88057007a00fc2b388b51106103c326854e825f05c4021803d007e27e409783d0831305c40218a4d140a27b424389c7147e0e4c287925e816302140b886d12cc203640c48a3e810b016402b8011001e00f401f81530b2206f40e381950da2021421c80b103110656007805700b200fc01e801102a616440e385630ace065410289cd0a76286a0cacdfb007e00f4007801102a6010c5688195225a44cc6d18f46832b010c01e814302d2203c4da418982e203640ca415980b2015c021803d02b206240e385670ac626243098982831305c40ac89a3001e015c04c8059002200f401f85910ed2123414280d91352150c34b4159807e00f40ac85910ed212340078057013205c402c805d08a606242684195940a236c33589c6831300fc01e85910ed21234008800f02a20c440b88dfb14e2217c17e818b0c4610d44e64159801e015c04c817100b2010c00a803f00ba071c2b385632b920e1c1f682fd03124f04311948b068628144f68945255a05620c4c03d0086273428883d082e3015c021800f002a00f402e8171032a018404c86630312159c2b183d1070e260c35983ec83131afc0ca81710b4a1acc02b8839001e018404c865d195a016c0098565061613f40f781e30d0e06f433186b7027e186c5ba86ff107e1d040c49237245648841f789310cd11afe0ca81710d66015c02c8087001e018404c865d195a016c009830b09fa07bc0f186870cc6186c35b8b750dfe20d43a2813f002203f40de8343036a216c49346b780ae01640ca800f00c2026432e8cad00b6004c18584fd03de078c343801101fa364c359c1951072021c355c2fd139a150450446a3807a00fc67785490f1e19ee0d690688cbb010c0ca803d02e2169441c80870aca1ccc008800f007e05441ad865d0a6a0bf467745a58022003c33d81510b4919ee00a805d032a01841c38dfb0cf6015c00780992b2e32b4614868786820cfc43345a5802a01740ca8061070e37ec33d8663001e015c04c803d007e35ec47b85a508f63f8c0d08fd08cf70654043866300861ccc01f89d1135e279c49383932189198e0ca80610a1e14444c446138a1e0f420cac05900ae071c0b8c6870ed205c427785090a1e14443098129131206546b5461382e2144428783db131110ae021803f22d641f48bb842b11250656030950c82e305c4343803d007e27e4309867b0d4656fc6fd81df0cc6010c01e803f06e610ac0ca81731f251a8e00880590d2f03ec42f467b8a6215144db461380ae010c0078513013237ec42f818505f917d6284850c82e320e44e68171144e00f40e0852f11c2028c7ad41718d0e20e402c805700860104008800f007a016c02e81710c4e11144e681510ed257b42898a092d26372c47088110146191c52283930c263dba0b8c839007a273402b800f013200fc4a5867b1bf623841a880a30bea05c4344c1991ea119ee02b8839001e026401e803f0cf622741a0881e8d0f00fc01e85908cf720e4656835a81271c540494675808600fc92390bf09264932336d329295119ae0518391808600f41c8466991c20d444a546638e2a26da32ec043008200f44be88e11296184c4e683451ed6470c21191c48cb7119c37986598d9e1302214c0ed14a605421e8c42907a118f63638b368c6f1aec46c839a8a3f062c28f8c148c63190c49b45eb815a1baa19bc33714c507e615686c303f111de39d847722d23e8c0ca90c28b4706ac0d290ac8b3b443c0d290a48aa70efca2745358e0a1fb2216c6b708be1b0c154842c894f164469f8534821343c4890817302ee3f9475a8d3f02110dde1bb84a726bd1436287812889ff4db4420848b025113ce0738bd689af04ac25ecd3f021a0acc16d41058d9e1ba4082959c88ff1aec35c8e1688df0f3444f444d838e144c0a9815501da1eca21ec23510f50bc608382f08807100c7c5921108464832201c4031f0e10847c44403884a23421b9c47f1e650bc6154946e8507484c161905684af07140e180728463199c2b940c58a164eb2043c4c70d9e021c35086910e521bb406286710896113416c40c5818a131c04386ed04621b3c35086910e520c3c03b88eb04ad031626380c484b72dd437f40878506018428d8373098e25cc2eb80b10b8e176433f93cd05e217bc04395d1089a23ac16c825b1a7e12f21b9c4c70162520c33f85ef06b613d2141c5d70162171c2638185073e57dc33f807684b712bc09e9625073d02c6263825a812f1b1c05840618532111403086d70ae2) (q (ReplayFast.packedGroup 6 0x10e42298580899310a4581871515f910a657a883915ee132441a87e1085259ac57d44c989922bf4580862308522bec36593ab15b2185427c91a888534f0441c8b0108521c5c57e4429899620e458080d90d961c249a786010a7e567c214957c8a7f2be457a82e30726150441384e515e6026c21a81230aca0e9492d44cb90722c042648afd0c460614b4386bd269e4c6c37681232acd132641c858485b314fc26484cb0dc6004ca5b82d889e3131c2c044db829e05c224ec33125c1109e0b3915c87f3060440f437fa1ca059c7f743358fd20af2141c2832479022e582842718820cd41428c2d01460fe430a949106860d645f18ba7047e4d3c61e863306fe07f4363809316be1c84045813f063d0cd61fc84271882122406c8b05185a4ebc5af833517c60d649bb8ba70f3630f219ac42718820fe424480d9275e2d7c6168541160a0d2c1998db10f2a4bf46ad833507264d3c61e44778d7213c424286a12c464bec18695591339109e38983f9987e11dc2138be3267631045d38b05187e021c61a83f9187a0fec6164427987e109c23b8c3f010e30d41fc8c3d069e150c22c8847250621c45824477987e04a438a8c4104ea30ec30c86ad0c92524c5f18b05047e3b141a18ba7055a5d7a1fccc3f07f2109e41c8c4087f31ce42e3864703ee33dc54d8ba7160a08e44438c2c81b710e4338857305460a8402b40939772024c64d83f90c09024e1378bfd067209bc5fe834701b60ab41fc8093193a3b1413a8b170012325c11f82110d5a186420b96fa87f32ee413780db0d762ff41568093193a1b2c9e693af060e2c5c3738c61191a188c479878119361ce464c409384de024c5dc80db07f21c4c64d843917350fe613780931772036c1838476868b31542ac87c684df0d141fc8307193a109c137812908ef060c26d4427868a0c1c157928d27b231f4aed954928724edc5cd8a92868b2dc419f8345193a57c41ac8b172926192c9fe8c6125aa32641058bb9014607f47b44345abe22dc458b8bb9067e1c543898129193610e4030809b19f254cc39c91bd03fa3262137c5470125036e5b88bfd0666036c64e86c301261c4c64d8087162e5d3c24e40db96e2036c1a382ab04de2abc310823b28f21e4c6df85bb290632349ae81f70e72018464c8c61162e4f4461b426f866617bc2db8c371936187ca4186492e5633dc64684330b721b2463083d30a8209bc64c85c1192e2c5c2ba85e481b72dc41568129068a2c5c9f6879526d21c5c64d864901b62abc14e862919ee16e423a8d651931036e09487171936192435880db189e189c36584770e1e325c00484272d8d0d161a28b168bdf5cb42ddcc9b0b6f2c5c1bf934f193116d611f872a8b4b0a8c1bd445b8ac201da214c45b06be026a007c00f0851168600786368307003c0c14581801e17ba12bc00f04ad15c600785ba872b003c1ca453f801e14fa123c00f048d090e00782428247003c091455d801e1f2204dc00f013501de007807687bf003c1ef4479801e11e22acc00f123d153e0078dc48a57003c5144527801e370227ac00f1aad056e007815a891b003c5b1402f801e00ba224c00f0891121e0078a0088ef003c44a445b801e248a229c00f09e910e6007867e8857003c6a3441b801e210a207c00f2ad50fbe00785f08723003c3a6437b801e149a16fc00f05bd0c2e007890e85fb003c48542d9801e19ca13ac00f1211081600788fe83df003c47e41ad801e23e20cac00f11e905d600788ea82e3003c4694153801e340a09dc00f04e902c600788cc810b003c4634073801e49c202ec00f1149016e00788a080b3003c44d4057801e225a021c00f11210106007888a807f003c444403d801e2202011c00f0045005600780728027003c16c400d801a15742ac400d801a432a008c6db06d9003e021803f010a12ac0b8805900ae017400781c708ae0044009858713ed004e2a0852b136d004602b805d02e2003c22b8059038e010c01f8085095610ac0e089f702a626da007c05900ae004400780b10132016c34b80b100ba05c402b845300b604ec0a98085008200f401f80130cea0054799909704fe22da00ac085008600f40d695988027015c09d805b001e02c404c8085008600f401f8281002605ac75481a11d01004e09d805b00ae0d8400a8013001e00440b8805d0162114c0a98e0902ea05440c4d1330cae442a0bac1bd002a004c007801102e238241ac892107ea56544e64153810a010c01e803f24ba0dcc24981071f56028c453413b80b601740b880570162114c021803f010a12ac01e898f1366281421a81891f65016e02e817100ae02c42298043007e0214255805b0d561b449e086cb0ae20d7c72d40b1808600fc04284ab016204ec0a985370a8226d20a9c9b30a7627d209dc03f007a003c00880b102a6010c04284ab027605d489c9069225a3d1c24989b30313028c4614175828605044b2413b801e00440588153032a1b3409d8085007e00f42c8817502e2004c02d85651bf6565c0c486a2832b016401f803d0b2202140b880110026016c9d580fd02ea22a4351856503130d8459a8d1b1b261e442c0417580ae016402d805d1b96375c94d815986560d7c2c140b18022003ca5681510a26010c01f8085095602c409d948b0d5504ee6fd813b02b2143c82c4159827603d40428dfb0086) (ReplayFast.packedGroup 6 0xa8416cd5910e6604e4489426786c60d848fd80b907de18aa0fbc40105ca02e41b183610516099c27d8659055a35343ca879325fa36fc342867f03ee398c96293170cf2190c31c8b9526ba2dfc16c95908cff034c33f468581a64ddc962867f99ea26f232cc65926ee4b1470f82e28cb3034c32c86790456398c4de91b7025650340fe82e30a4e14ac376465996a61c545ad426784ce02e41b0833907de0b0c5a987150e2e2d6c7628b588c572ed4670445186c60a742e789588803099c228862b07de0b0c22980b9080118ae17280b906c60d8470984fb0b5219e41158e63137a50345eb801d01d603a432c81f08b532b7c38a87170b522b8a228c2e506c60d848fd8d6d07df0d8c68b83ef1749100656f84010e2e0a7457042e586c20d8c05c82e50c5611443e8835506a219fc14e931115c60cf4530467f8cfe1a0e4f58b3a8cff4bb4173c6cb05ce0fda315c67f0c5626f233fd2f1258a530c9bb88770fd918ae06984f317ae443c00b80a7034e3e1227dc36306c2135c27d89bc8b97160c349869b05cf0fbc37342e585ce099c1b183610b960b0c17289931cc626f22e5c0b906c60d8422887d10ff20d445718adf0e2e16a67628ae088a30d1c1a88452885f14ac37684a52b9d099e13382e5825609ce05c871a84cf0d841b1845105ca172c13383611a8a0d8cb9f80b901a656f481d86ed0b060c945328ce1053a156c73192c5207216a4139842e8b970d841b182e506c2172ca6192f08b970d8496293770a6913ee1b1826688a3408481582e71f950b966d582e520120ba47e642e585ce0b947e242258f7a18aa100c7130ef103c65a08b4915ae2cfc36095708173070c22880d306c60d8421c93c10172095c67580570dda160c2e587b30a6a034c02b86ed0d063774a06940b02020dfc326815701e2080a05cc361278210e40e184510202034c1b18297044a08cc37680b30ace131ca068201272e19fc25f89bd01ba13ec0b680b90ff22d22100ca65137a03741008d0a8d070fbc042856886df0dbc910467fab0e239233ec327056e2f5a33cc9390eb919de88b81a9244105b60b68cb880c7018c4768dd102d911460e1836306c2135c2288f5f28720b5c2e487d105b61a6c3868535040713ec101817d1de639e40d78ea288a311441b0939d06c6135c29a940b06fd19d635d86f30c1e11e2339c2010f15197632e846c8cd71334328c5d30dd90dbe90e921b2056486490b812101060dbca6845a38b4642dc89081a32441168e2d18857222d12fe6f4871314e902e607c84bf298602e225fc0f9152e02e625f899b0ca202e2334c2b101f60074a0f82b28cc70ee46c68d27035239aa0f2c1e528ea183a32ec7131bd50ee6a1783b88c931c4c56546378cae28ba1dcc98b077218ce063956d28b518ae8e387bd217a0ba4903461b898e072a309c6f309ce1a6430743cf879e227a304c0c702624e74ab680fc87730ee465c8a3702d63a4a1dccfe31d6605f465c42fb84f252c479842c184260724160881d0e9e0bea1d7c6cd2e8d083e17283b9075e083a1c3c3c5070d0ace15980a88be70c0cb9480a88be308bc2ca95b48ad751142b544d18aca5702261c0cd016511ae36784d086ef1aec1bb40f7a07e3f940d18fd2813f027c0d7922106fe11acb6b81c72dde56f41018115241249340be818105863bcc92796d52b7e104492592450cf2130c3ed80f688d70334779817d08d640fa27dd221215a06bc7c6447788ee13ec0cc819d1d4650bc79444fb990650bc7794477a2ce41cc75d81af285e3d42235d5db02c311dc0b0419182624bac9d786cb12dd05860c88161285e0dfa0b0c16104173f7c758817d222d06460c88161281a2f5c235841700a2449a0c8c161032234fc1054191a1ca13aca178eb102ee445a0b0c5f109f61d8469f819102d6058475d44fb8be217cc69f940d02562f5c0e3846b018e105c27d8051249d17ce2f980c72dae182474581671a1918260b58d0c8c0b3f340b28ea28be717cc0b589e48be71dd475145f1a85e17c4982934502a604ac1bf45f1a85e17c4105c20b1b7917c669f860909d513ee0d48f150963059473c44779a7e0fccb6b80c706ff33bc11ec23d03520694794423d9e7e06bc830420b86fe05840b98fde815b02b41aa96f4815b2bb41ab8bd28107575490b40639de223dc65c81a71d6605f47f1403180621af441c84670da64d3ca458123039e12cc0f9839e806320e401881430416331a018c23d0c2a11dc09486ef0a2e082c280948b02aa2fcc051877d00623d14671843300c602b4a1780831385082e30a8477017e04a428b86ef18220d649bb96131792082c662423d88ee331c27d93c129160d0c6408c1d0a7608fc19c823c8417082c550447788ee520c597447788ee12c42294477867205049e0834315da13fc9bc4393890a170c183847684c31e0408385410726098202cc05700ee01622f7c489020e39444cb8fc905823f0a02dc6e70dd208bc267825700b60db22f2c34b07ae14ec0a5975b0d0619dc33e8685265d17062b280768b77032c6c945b7a836542c2c04585837a026a019c4f9006515f6bb793a0885b14f421645398a7248fa29fcf051ae2415a28fc53d0a62331a265c51f181913260a185011239114e2648af709962c040438af908ba10a4581974515ca011c1ad84b508a5132e214857c88a7))))) (q (q (q (ReplayFast.packedGroup 6 0xb840e6847f259216bc97d40ffaa921642054c109094e0574213404180160daa014c125008235d405480ff005208943d9849720f61a4c34d87531b9103fe0548043142d02a60ba80a9008608b2054c17500820c840a690b5023a3a9c2e4835d015203fa0bac02902ea3f4402090b51b9241ec11482fc82eb05d4020826dabb620941b6417582ea1f441af822d9b9241ea0bac0412bb641ec0ba822d159e4b32116c0412bc650ca0bacce72169049602090b5285e3a9c08ec17d02ee3f44aed907a8053010484f90b50052094c753958720f6093c8438acf1b9100a6020814f216a08b483d8029024a047486995491fa100a685a909f0082053c116907b02ea00a4020814f216a0db4116d5db2ab60bf47e84029a16a37240bb88091d4e421cb0e8029042e433432b94fd076e55248694229a13e3cc4013824d019a0d7cb6a90a9023e08a411681fb1b524252116c3a7081e434c1db83b3219a102486042298c5e03cc85a909f260a263411682fb212a08a440b970b1bda4362116d0b5213e3cc405a824d04d9089685a824d213e3cc405a95db1fa242f413d8317019a5b54189862f045a42a408f82c3043a0a3c3b6935725ae08940e892f9102e35b2116d0b5217a3cc413d824d016a04dc6f3829129d608d411690d9210e194c1638ae08523151c1f28153035a0e9c8668291087d0c4eaed8fd1062e125cb298313002e03bc2438137092e0554b6a88270d390c5e17e90b4862742d415e82fd82fa3a9a151c20301a621fc13b42a1ab8e4c4a14ed197248248ec85a9229245e30a41c14175806e264206dc439061e0c3406d81750dc6160206dc30f02ea036a144c5110a1e022a124d0b10cae42620b0c6150bc901be9a194a880db01b4037885d0f4104d61a4816081fb143c04940bb817602d4abc40bb9eee02ec73b40aba376476c13c8f8e813b0c1c005836d01a621ac21c883906b61f4415781310656570462a40838dde04a203dc00b0421017e156823f0c7e07f423a828919850136198829480170eac026800b00730d6c069400b854200e409a800b041201ec02182a3009a020c14e80ab013a092402f8aa701fa1bb42d2813d1ca229bc8ae8f93031e448207ed35f14de207a02fc0ab0fe203f49af805f0a5e299a02fcf2503be017c16187151691092604e82a30072010c150804d010602ac03d829d2a9a207c2c895490b0e29ba04ec473026a00e402182a305420134041800b013a0a74ad6840507fe110c688865f0746092412583d902e2145a060c6931a2501ee09a82a1053a0134060804d0072010c15182a10106027414e82fd00f655cc6b342fd893e1bb4acf85cf0bae17c4028838b03c6594a03dc627013a010c15182a1009a020c14e84730a2e0f6c03d8419133e1e841dd41918de20642172c0bd062d0b360ab892c85630ee45104273877223da123c4a3075d08c601f84da844f15842e040d381a60d9210dc26b10b1081e135877083ef0cc4520404b867e012a09ac04305460a8402680830a3a027207ec2cd0b0d027615182a1013a010c026808300720a7407e8135093e0b94a0d40fd80860a7410340c18562173c68b409d80860a8c150804d010600e4017408380ae01dc11886ec809b0a8415180430182016415180130bae03043fe8d19061e0d7401c8043009a530c19283290d261a6c35380ed27ee123450f8023272e053c28b80bf142d013606082a3061e0c1c1ae8039053a010c02681f7013a11cca1780830db61b8448295c309d5020e0178a650822386c094834901064872026c30f060e03f400b80a7009907de14e8043040e0a8c00985d701823464183835d053a010c28e862708320f1c5328e1b0692089a060c30f00720a8402181750836112428e802e809b2094521403985420a741518043010e091c367852704e6004c187848d007211241df85570e3e07da01cc6cf05460a842938273061e1234349801307324b142eb957d06ba381c14e824710a6021c24480430ffa0c9417e80390aaa1f0c70d8d21066e0c4c1a9845280730d24026921b22aa48748c991b7244604940608029043600e4b4642fda63612b2139c04306ce0a8c15085270dda56442eb8667053a091c04384730086161c69a959d020a04a438f835b04e60bf449f8a6f10b509ce1ba899e83ef147410340d380860d9a05cc6270829010e1b082731d8a0a7402181f70172034c1b196d72b7a1bb42dc84510b9e15f45a280ad0cf115f638a850917b22d242be8a8885cf2d1438b8b4684e70d841b185cb26ee0b9c35c827302722a4a2e5c1f701720fba200c71517290fbe50180dc8087172c150829d06c60fbc09884010085172e35d81f701720d8c1738b8703ee02e41b182e714050cde19b833d066629da19bc337167913ee19f87f88803169437683c705cb13f43344085810a106c37641f783ee04c413941f786c6172c1b081f701721ecc172930519d50b9617281f706c61f441b083250f660c9c13380b92e7e26f4ac380d32b7a29bc3768667135a15443aa426789e619f20fbc40105ca0d8c1b081f704ce4ddc96291b103fa0b8c762836126ee0d8c8fd84fb06661c5c1f78b9089f702e419983ef1711099e172836306c207dc8fd84010172099c96291b103fa13ec14e863999ae18ae38b871319b113ee05c83ef18ea1c54690426785ca0d8c0fb80d304ce) (ReplayFast.packedGroup 6 0x14e012835f1f1a4b2c90d9223253a487481586a5006a087c0294099817614fc8f09221206a490c7c9821f0242371a03ed4b100c7018ca178063019a0d7c4728043013201f4a48870f0c064c4c4c08a65002e043c2d1407d80860d7c08a8063019a01f421e8559018223940929341069a35b45a6813523ce47942118f78826b195c7cb8279238904962ac835f0dbe19cc70992cb243621f432b8158822b018c066804303a2075a04cc06300fa0c340a9809904460b840e6859304d2171472f409980c6033403e843d08560304186813b0ab2054c1af88e51bce010c08a809929ce19cc1b7409994ca0d346b682690ba607c400c80992eaa197408ecae7220504561af93c080fb018c060830d06be379c021807d278250bc066835f11ca045452e8a2f0cee3e3208ad4e7268225340b3885480fb054c06688e5008613440d683c5281e026400c807d09d254cc08a93130e1e197488f834d224d04564a481f08183018c21c8de680c70d7c02194e700c603c41a2832914ca05b426886711b4e1b8c6dd84391d8a156c09a406380c60354063830d06be010c0608da71b02049432b945d2536099c03980dd19e226946b494bb04a2297a060c0c12536099c2d68de8818329946b6826b1396398c387834d1a11018e186835f0086071c02b80c1023a539c08a806313964a6c3878d6d069a502c6844115861a539c0e3805706be010c08a816d09a20492060c30d038e015c021826b00c60454060835f29ce04966c08d0d1b4e195c3c5411586be5174133812506520c9c9fe820504961a6c45885ba80c70d7c021811514ca1344092939700c505ee52e80dd1ad252ec0b8825114be254c0bf971e82e3476484c82ef234d05663c589e4822b29946f48267272e16b2060c4d1018103c64e596fd0ab25832060d4e702d902366c08d0d0c6e369a039c35f29864be202dc969231e0b1c8ff404fae3e013c0b98f59228609e48a5404fa036403c13c8f1880270044122802300b60334aa596d5009e530c24b80d31c2e0e14009404f80220914011805b019a552c1af86ed045e0c84aed928d2b3e398c27981cb2daa50bc09f948b00e6341c02784e50d3a2434adf8115011a2a9c2a8854d219606bc7d7408d8dda072c6e181bd049a023416c944d018203c4016815902520e245b441598ab635fc60190d481830a0c06081590ab60cfc91b415982520e245d940c1850600b42ad8129067e216a046c3ef005a0234141855b076e04a407a8f1b202207ec80e408d990a10042ad865723e501ce1af86ed045e0c84aed928d1cc613cc06681cb29164c84af8943503e213f42e982570a2e206420b923f062e012c173405b82b20ca2027c1c3035a144c2b440238272004406682452916008c192832b06be13cc96396d52a96576c34e8d0f0166018473184c7099a015c509822f03ba079ca8d8231073a032c42880dd009625c40278373101e041c23e8c908097435c8e982e92429008e00880cd048a008c371801306be0f1c94d8dfd2a95008e15a82b70d4e1a6c349948b00220334122802303de012c26384cd2d06016ca1795f32a9618bc065953315a1012e48b80108047130c008c245146a012c17e802300e600442b185188023091451a948504d6004404680c1287a0b44038805b0a31030612286f506560e6c3f4851d098e1334238805b0042385a046c6e106d901ce046802305fa5214039826a811b023401182fd2be24c143c8408d804609aca4282fd05c2012c0bd82452d6628d44e584c7099e1334b4b80730ace095c0e2805d045e153ca9980c111ae0cac2b3932107424b1c1e880cb07da30c2039c36d2be2385a011c2fd0096091451a89cf04d60814a5c807309ca008c0b884cd03ba095c4e44073840a0bf40258245146a521413586f52d2e1384039856306da163436d86e30dc2256a039c24504d6273c51a8022809701cc0258245290a0cdc1354073848a5214135804b05a20cac404928d048a08b4a42826b0096385c2c08a35139e008caf8404b86da09142c1832b027e0cc4116856909de09ac376822f0b72151c0bd96b3146a5214188824d05fa070c12b81c509e60b8407c81f1296201cc43d83a703e657c44cc802500960234201827b0a82062c3898c9284f72664407925d0f820a4417d82c301761cba046c48f18d1012e1a9804b10b60e2419f8b6b0e262db2025c18b04f6012c1e98435011a1c4c65e404b96ca012c638427b850215042a1827a86a70a1414083530a820e221a9c33f16b90cc612296b31396521413586ed0b0608bc19582fd09e60b840f88d350042557c9a293bc845b08b4376826b290a0914198833785a23832198c2452d6628d4198856d089d0cc61228a3500ee1472116c2452d6628d4227826b139e091451a96b3290a08bc1e685db0d9a08b41ca4317a0b20b0c90a422d879a56ac2ac82270dd2567c11687ae8627336c0c5851e85fb084463e95db2b2d0bee14887df21aa47447db91f3023207ea148c21d042646b2147c94f02fa253213dc33f16d908b627295f08453062c1754171a53e05c427095f6844b576c1b641e1a40242940d78f8482f7272c418417593f205ec40f415d9f822554784819903bd04be66087151969008e102814d253e1bd428e95f709ca008c348869908ce0784a618753139250640974125904a4bbc0718326823b)) (q (ReplayFast.packedGroup 6 0x158c00a80d3001e0b4c09083c72e860b9a00ac13106be010c07285630ace0794173801528b6542c0f482b285cf0eec54841e580ae010c011835f06b61bc4a8586bb03c9039630595bd0166553468783cb026250e4a2d84e7003e54cc33183b901ca1b5c123867109060f4463c8c730a6e2b42170c30701a50b7e163949084ff06bc344420f84fe083a16ec6e90ab21b920ccc2af268e0b7a0c9c63f0d8e58220c6c77f031a064c0cc418d9d52063475a42d192f60cd44e442cf859e067c0d590e2859f45540c99116859b17f4a178e0b07e50b1e263934f0da6070c1af90811a6a1bb424c8bd682f30b3485f82c707e655240bc42cd9f9a42f40c090ac82f342f485f81790ada0b1eaed945b00fa005ca314179882e11dc0bc9072856b04e41e74217843a085c8c842b18bfa0af4347405b80b620aa153c1570cc50a8ea5883b884d31f9c3f58d5b0e96472c0db8433037a15ca072c5b728b61aec072406180c2143c53e4061854e2a240308713150d086e335826880c30a9c5448a510c860a8c541821b15020d5c030808714f229fc27b8a7c84370a8c541843914a20a8c5418a7b0146026c15a82b104350ad61518a83011a026c72892d513f10a9ea458a7710722a1c30a8a7d0dde2942151c7170e2a2a1c41c8a88853b48fc148cf91035e42d201bc037023225b20e8c1d112f50a3e3ee8aa6839b1dbc180411d839a047212dc25b10720a3a12dc71506220a443bc834b06220d6c147825b00160da4069932b2816373a14acd0f0dd9096e188871505221e341a58d4d26da210414786470016171c6b296c32e721844283825a85230274147c7170e2a0a0c5ef92bf19150a0e14182f90e2e0374148833905e50a0e1a5871701ba0a0c2dc805f269e0a3a148d34f0e2e0374147d2bf19110a0e36586e70d721c5c06e83390a1208fc9b3936d10821e1495f8c8683b30764b6340d986720d2c11f85010bfd020e41c80dd0912181c0418b45167a0ce406c40839072037430a8489067e036457680831739036606c8571278250341ac934f02460e94140423b85560d3c18c41d983b2187435a823b065e0aac3ca879310de1d6c3bb927d1c025d2c1f582cf076a08744a0427b8cde515c2e04277898a1dca01ec01d002e1fa401e42698baa095a133d2d50771097628081431f4e2472128c395030b010c009404584c60112046c25104b2131c0c284671c5613b411380770a6617e430086bd008619bc4e78bad0d9e4f346cd835b0086023212cc20504a3092cb434089811211da0c2d6870c9e57b42338d3f04a2089c12584ed07c209645eb955d008603a44ba812b08ce13b4379818512c254c41e1882d038a10ba12cc64f04a2089c2784251abda38ac279952d04b24242125c4f32a5a0e5211ec3cd01aa005211cc8a90a4635ec2a58a22846b15241bf867b1e8d08b60d281a91e61087e7c581a12155086e1dc8f58840f089c6fc4203879601420fdc2cd064620cc3ac84d883e7003c06941f197ae41341b641e78686034a0ccc1991d310776a85875083af028c5fb41d1880e10344e941cd95ce43dc13f8f3a82f73e2c78d82c51ecd05c60a0829482b3131c1ca406980e201a416e812d802a0e4409641378dae045a09ac3cb1c29025e11c8096824b08bc00a4121860a0c0c00a41158a2e00ba087c37b0ce103c60a1810881bf03d406f400f826e003a060c7030246168205dc4190aca107204fc64f1785026668d8657166901f611e81b1036606ac78e40739e8a06bc833406b867e061a031c539206a05fc776405d9eee195c7c7400f86be018c00795872daa1a740668079089a0174021830d02a618bc0098a070ad10176031800f0d3a5b5418681ac801f01f403180f906be010c00780f100ba343cae084d101aa112c2228a131d8a0e1c27980bb18520a8c1018ae906aa2c7202ec00f00fa010c1af8ec50ce208d42dc834501e2018c07c82f909e61b8c21c96a50b8e175c36c80bb041211a4a26828100d6017419282a700e609dc10140738b5229643fb8b2280bb594c1c5400f80fa018c07c835f09e64f0400786730405003e1af93c100c613cc186800f00fa03e402194c3002633c405d805d1a1e570426880d50ab206b412e8a13053a08c4a99405d86be018c07c807d061a13cc9e08043002602eca618cf100e6003c04c805d09560a0404f80c100a60714215409f964a31cc3758cc080bb0d7c9e080bb01321b8c36d83c7061201742598718813301ac37186e10b36081c029817b043609dc59d8563295d01ae255828106de09dc593835515d5014e4a6894f02fa2972012c38d0461003e186806302ae010c012806b00a609ac4e5801302aa2a5cb298ef5073a0e7c0f886d50c5a20cc00784c080a7009406a81c5061a01f4031835f0086014c54b809f2782299427992f90131027e0298baf00c6009406a81c500fa03e41af84f30f163e3490d8755215a154404f4053804a0714186806306be010ca61931119e2043c039805309e603740b894bb1ad20944564871515a9043e01280d5038a0c34060c35f262201f403180f9008601cc27980990177080c27d8a74813327ac5018277026a05c2029cde92682530c3c84025861a01f40318043038e005448983bd10f60e9c1df854701f200941478de900264d02012c02506be02ec52e809900a606cc0d884f31e4d) (ReplayFast.packedGroup 6 0x10c18080a70e3e101c6cc942f1b3a01142c78117031e0b147ee40a780a204540218197019250bc0538ddf1bdd014602881151ca23d7c021881e80a30454021837106ba002c00480430e3e12840908051098e16042c186ed01ae08cc152894306b50146028897a82433d7c1ae871f022a002c00480430242056438f83010b1e070409480f51e2606742e8412186ba002c0e7848501ce055c0218beb12b209944e4812103f504be4f58b2e822f3d840c790f2822b05dca17812f04c6054c122829b052e002c004835d0086045c0c685830dda0cac4608515027a021443d8581095e04520c6c05703c9045e0bb942f025e098c0a9824505360a5c005800906ba010c0c681e50b061bb408b832b10f6424425781da83cb0fbc180852726be506c085858f0bde05cc4b541178016010c1ae812f0536054c12281770dea341c12f85830656045c090813c83b70fbc180810b282617ba0c6c05900ae081412c80851ca2504c09e4177825e054c0bb800b0012094419f830082ef04bc0a9824505360a5c005800906ba010c293805726be0c04a0983d51e4a0b0c0ae415380120d6a097c00b001212fa090ce512a5a1bb40e785a72b39045e1ae85c900f203840a887f52a0901161158044821704bc05ec7130e2e32da056c25b27c60aea048cb2b0506331a01ec03d07de0d44341403d807a1c04056403d86aa0d5c380810a803f105c01e812b038e031c048801f04d2493c7dc81a72275024601e812b022200f41af80912b3e34dc0288d3f174a4d14982812b02a6237c082841f060a05b411c8ce08123024401e835f0256071c0639345260a054c46f8d3f082e0464aee846b094a261471582db07a224fc1ac870900622d3414a4091807a0d7c9a293050256054c69f8417012204644c281e48123567c0288538807b02441af803d00a22614348869902321ba2048c01f007b105c1dc8072803f261428b820500a21a4434f869911f6046428e83db007a0f7c021940b01220354066801f0b46257c6714091adde034a00fc24314690046a1783a9080e000e319942f0006262c03f80e102a23d7c00895cb0ade076c1088a6e80074b54001863308b6048400f40038c6650bc15388cb031a05dc875942f0c6605dc49d829d000601dc00fc0510d320b54acf4003817a05dca1792a7022e007c12390e9092a108417290e722f60f94aa087bb0f721e7439a955500060244126825304aa10ec11580c9053d063669f818c854f18cc69f942f02d60632151d603014d0a763198d3f285e3754af192c6851b14c453a415b82b65624060415f9b6a36440af8cfe841f031c053801717ad07fe60f8717185507a638a8cfc83b70ec416341c98c922b220c0c51f03d104e617d80d282330054a0c410b8e2a2bc207ed05f05d243e2025c043203a3b7c0be91e0804744a47f2911521fa43d44648f47023e083a00ac01b038a158c0218023098e10e402b80fd030208bc00a82ed1c8604e49898bac802b131c011856303024d7c0e28057045e0ad408c80fd002a159c17d9263242a41648d2804b0186047c085824f247d060607e84390046158c00d84c703021b2c1768a2f06b6493a0c0c7a9268204e6a0682a30539046607e84390036131c0118563008647d408c82ed0d96010c3d4934123bd046602185630046131c17d91d701fa071421c82a7056a1b5c36e91ab11f6427c17480dc81fb071402b80230ac6131c15380150ace010c17d88d7056a1b5c36e822f11f603f48fa909f034a06bc88494b11efd03f632b90cd23464734907892b02320ba40e481ff051a076a011c01b0ac6159c01180fd099a0a2441380ef02a20af41ee40fda95a0a22011c50101f9006e26385630086008c00a813905f6159c0e2831129161f44a0684cd04ae06f4087801b02d204fc963818100c608a412481af00b9060653a8de90e6218d402985432b2a08bc43c806082d305b44548a750a861cc200dd40d002a158c2b395852ab650bc102801b073a032c0c0923f206a05a4890418194ce01cc0c0880e852b28f46278519247e154491a41f590720bec069835b195a07d42e782952d490c161ac945d260a010c3c8816d14ea29bc29888a88607261c180c2b319090bf63e8835f27390bee183800e85e72dbc6498c5f0a8a1742177c25707290b9e35e934f039d049637688530ca204920cbc92f07e2065a169c0c703950b1e1f491790abe498a137c50f0a0209ba159c71708010a7e00582a484d308b47a281ab1f3508b60d981a9224d01ce568822d00e5098613090ef1eb206a48bc426193e60a7a043d3c1098e021a101c6cd0a561b9a01bc213006d027637686e9079a3dea045ccaf165631e40fe8cce80df028c2a0846507ae137c037858504d1021e163839480932e5c04e8bed04062f9c04582e317c201245f78087050a0fec229420380921c545f7409d809215fa045c04917de022c3898bec811701245f7808b0e2a2f9a045c6470b8e0e4c04e808719ee022c5ba8be916961eac1428a8b08ba15d4a4a833d2d7d07f60fe863f04c10126024883917d9012638b8be70c464f041ca82c7050a022c22e808b0afe1abc31186cb27562d2c22993c1269e0d0c5cb804905c507a6669852519b5005600a81c50f4d079691f913b02d63c1a090d5490405005600a96d681cb1c5c38a8b3a802b04c402180e50ace))) (q (q (ReplayFast.packedGroup 6 0x1b409f81870e7e1ddc042866505f2034a042c3230b7d01b601485472dc5019636784670e06001401487152735016600280290a8e0142002c02927820d0c004835901ba016402f8005085230342658bf703ae11741c086c9020e07f43e787d705c61d2c2d981b9184606f4411821116b1017e9e083590d960b9c2338397269e12cc09183c0800b00a49e08343000a0a0c5924005855a140c35784b707021b242cb81070f9e1f5c2f685770af215ec94187c50f060c7c57f935d05ea051c0a482830426001202cd3c101ba0d641a18029159a01642148c1517ee075cb3586451be21fac3a5855f24d501669e0834300520ab402c8547015a024202cd3c106861b2c01487a90b724d3c02c84dd050618f202ccb2b00be333a023c7150053143c06280a701ba01b40328087008e0bac0148059062a12d41ca81bd0286021202ccb83060e016400a93b70115031603680dd00ca00a4360845d010e011c17586af085a0aa49dd8ccf0bbe1f545ed80c5199501b606e808700ca00a40238caf09f20bac22f8b250ee611549a44047810e011c592845d00ca00a4043806d062208a402380a70d5e143c0648ae101af565c18382052bb60162064c0dd0d820aa49dd85df166e1f545ed8b33018b15d430c8d4880db011c229806500521abc1a7806d0a1e0ce40a08c13108e24dc2f485dd2df2591a036c087164a011e032808705da011c0328029028207e406e4047810e011c6068065045200a4321806d106a49d495880dc80db021c28786af2ef62aec1228205029a01b40648b7c80db06649ec959700da03ea023c06500520d5c31888470e3a1b0422e80870452190c05386af018a04fc96a80d901ae142c072977b01ba2aac02384b504a103660328087045200a40538bf70a1e039206bd2d5027e019401480a7029e035c190850f01ca30c428980d9104d039605195710b0a3ee206cc6990d224b5491f8fb9014604d419f928d16d5035e032802906ae029c2f58c310a1e144c92740c580ca00a41ab8631108e1c7405394ad018a08145f640c580ca0314102934100d70d6c1704065a916021c06b80a700d632bc9a78cbf0a1e4f041a186af181a0ce4605814118262aec3b18b25047e1bbc308861f0c320a1465d851307b652b44138267105e2a5c077869118e6397c0a882bd01464e447b9841d1f520a2c2cf80650b2a3eea06bd48b01ba22ec229934f17ee07f4171406ba916035c29b93c10686050c26487eb0e461d2c41f806b08a6037408381d7037501ae27c86af067201aa06bd3c10686021ca458c0d164a0ce42da406ba7ce1caa014c02919a613e404382eb1982291c525806b01b2050cb5884c915aa1f9c3f5886f0e9612a406b82af092e31f49ec95f101ba0d0c004871119be0b24bb6810707ce06d484f81d5212a12e425d81bf211608542c540d799a60514615406b8052334c27c808705d6330405382270136158cb6781bd02865ac42648ad50fd61c8c3a1883f01ae2e544a8806a81af010c5e2801319be1a046154029810e330405386f301ae0c4411480d9055e143c59d80dd095208149a38351020e00a404d84e1217e0d7caed815a81b3035c5ca80f50a1e021c18882291982117405386af01ba1b2415485df0f96120425a80d904a22b5206cc50f08ba0aa436485df0faa188419d8d4919be15dca0a40d7810e330461588bb01b900ce0a5803306660aac2f185e1063a1e64b0c405986da01640694087814e023406e80870a1e035c669835501b230540ac93cd067206f40b88b8281b3029c04680d701ba021c66986c30a1e1abc63c85452762211c38e977b1586091459580d9027e31f40648b8281b355c40de815881af143c06e808708be035c93c83d70a761fac391874b26da21349d881430b6230ac59d835101462d5cbac81b7071e040c0de8933095603c4b029549103e05cc0ef40d78a1e037404380a7191610b49e68b6a810f021c053c50f014e331c22f8cc70286035c60e8bd1165e522c1a88cc719b60604b6c86c32e31035e19c827719b600c465a80d9165d029e053833917a25c8c45d936d196a213c0188cdb0d86201464040a7814e3074122818b01ae389c183959718fa002411240d7814e09145c580c9a8264a92053cb2f15920d0431086af0dde029c66396b104ba0c4c0188cb4814f2b2431086ef183a4ffc41a927503162f449a4948b19b501a6034823c812f170c97d962d1a761d9c11187d8810b150c94395950e8e179c3364057810a015c7c9819b244102168aa8f4f0366457202bc19f2d8900260058008801b096c094400986ba0024022809d00b2029c02b843711de0d0c021828b07de0d6c25e82af0be6021406493b50dda4edc08585b90c72041c04b800d03910326064846b0f51032637a813680b3054c02b804506ba010c3e882af11de10dc69f85f3010a22e407f858080af016414d8297008a00241ae804300ad016614b804500120d7402180a700b24ed49d58ba50b061bb49db810b28ea55341f788e30b72535c0ea80850c7218fc23a87ff26321fcc42495fd020e1eb40068cd480b30024022835d00b202763e8835a80b3002402280c906b5015e27a805900ae0d6c04e8085174a4f6403640c9aa9231f2053c0e5025d01460f481fe808b010c08a80510752011402880430e3e026c4bd404580a20454005800906ba) (ReplayFast.packedGroup 6 0x23c03b8227006201143718046808b00c4041802b00ee506c11380970ca900c6015806f008a0b3c0184097811e020c01586e300ed023e0158058806300ac037915d005600c4203942f015100c60e080830056506c03b8030810700ac037898b12f61c7ca1781968057010c037808f0056003c0418035035206bc887910120be087405a871f02563f742688027023e446c21285510cae1e241db80a72239020e037808f010600ac79e81a51e4e1c7c0958f1309a2059402e8e77008e0334090408f80de4484041802b00de3e4c0d090b70e3e04ac6c9804309a203348f09237038e195c04740938c66364a041c0830056031c059800f00de1bb4a1780fb0242036406e812b02620b4c6dd8d930b3a27c4a94854d034a124407e82ef1781020e015942f00de007c2b280430c66020a015d40b001e029cacf84e7012e010c00780a70dda01bc00f85470ad2071411e846f041a36e4a85816d141a15ac6e68c290126050c890911d1e7a440488c8537016a00aa053c015003d025e0e1801e8107369c32b8d808073040c01c406f8106003c037800b14ca2d340698d6d2816028c04b80850d3203fc1ad40979bc22d4429d8f4680df01bc041c0551bc22d445a6853b021101be17f8a650402025c5a88de1278235b41a182df0386071400a8043001e06443768b4d281616e429588cf02c201bc041837d01ea2d3a04bc0150086003cacf8085831613b2041cfd91e1609e47eb406585d20322024c339009101560ee80552dc6118c2c8948f00b101560ee8463295a026c144826080670934ac381ed10f100c602a8031006601946088bf318122d4c081808308a618540fe82e30c96025c60c85750252143c22e8d4880cb0154081814100aa00c403293c1068602145bd8b69168a1f9456f408589fe127202acce100ca02140538c1f00a2037c3bd8861173a04a45f9850f03064ec40ea884700aa1c743c28c1881bf2e7442796e8814f338403280850556029c07280df0f264db43bb88410252204c0c1878503aa015466a40e599c2019404280a70c2a0aac094881301ea122c512883505f24a8452480d2814f0504358834f0e2608ec9b68841109e5d8422c81150d86029c07280f101e6314c4ca81d9153d029e0538bce822b1c1c2ee850d0dfd02165a98b8d02822d140fc8ade80cb14340328031010a04545c6854516d104560a0812901ea07dc0de819f093a1e4c9b6877710820b2c24582f906b60102042c0312da2307a032d70319c20194042828e81bf0ff459840858a8233845b493c10686050424e86b126da210437f8615020501965bd86b100ca4db442087850dfe32cc30a8115051d01961fe8b20806700cc042803100ca14ec29b8c6e80cb02146708064810b00cc38b810280cb134c0aa8143224100ce0198715006617dc29e850102862d4c5ce8349010a0bda019c03316b61de460f80df180d00ce3bc850100662e342928065068e2d22019c7790a02050c35880330a4a4ae45778d4b0b7900ce01981288317139c29989ce830f143c6354183867e5d9202fc64f00bd06063278302800b07d400240518c9e0142005c00b000900f6327803c817302e400240a7814e00120bbc27b0009023e047800481b7036c00240418082001203dc07b0009043e087800482e30b6400241538c9e0c020a8c2990009053e32785528297060c002414984420012003c0070009051e3278206828b3154002413d8c9e278a09bcac7000904d69b88004825f10e4002405580aa0012091c86b000904861bd8004822f5cc4002411584ea0012085d60d0009040e41c8004816302c400240ff9d3a001207dc5c7000903ce314800481e3189c00240e58c4a001206ec5d9000903662eb800481af193c32640918c9e115a043c4450009011e33880048037428488581a11f01001600d8005012214ec02380870bca1bec37c93f2808f522c023406582960192064c24f058103160d8827e815b09bc24d40a780163592047c4390ab9022e38080ca800b00146344065a5720c6c2f18286805700acb3d404780ca011a043c0051809021629e85dd0bc2223a032c0dd06aa006c29e80050a02050c38a9767025220d468e8c0500ca006c2808005279a131c5bb825114d5019600283550036324443a8b1a80b301940694047800a32aa00dc005010a522c5548085010e08140028085010e037402c8c9101ae522c6558107027e3944a82801b013631a43208dc90b31006e002948b195606f400d81c50386003c2cc86ed0a56011a042c08b01ba01640028091010a023a048c005163502166348e4303fa0212045c0dd000a3014655808b18d1023e0028c9081171dac9d84059800a024c02f808d00b1021e0028092810b192c6544059800a2aa2023c63b195100a603682e0800b01640a08029038202140238059000a00a428186af0672021c0798bdf27265c8c1838ad526da210416b86ff03d60b22043c059067200a428181870e7a4a842d880dc810b011c02c80050052140c5ca8951038205040fb405980b20372032c00906d9016602c806480db00241084065800a00a42a38181008e334c0e0850502861fac3a58b3b06a206dc0518c8a80b3016400280290316019438a80290a061abc66083810d92041c3e7933d0f8a0acc047941080cb0014014850308ce1b3c38180650e2a2e544a881c10552)) (q (ReplayFast.packedGroup 6 0x488200dc01d000234fc04b81671f25000600e800100fa50bc00d801102ca18cc07b401b9d52068c7794001803a000485b81a11f2650bc04980108007502c008400180220d7c021801f038a070c0408023096a00742a380030036087c09786ed0cae14ac0008027219e089c032c16f00e5009e09381a1004e08f4237822f1eea01947b34027843a049c0d08fb3076e030c9ac81071c99000e00e816b014e50bc00e816700063a52011c01d0022007c00a802321aa068491e8fb7285e05ac78240239a7e007c0088015116500760118027003a01f401bc6330021008e013801d00fa50bc1058027003a01f4a17802303623a647df817d0b45008e013801d00fa50bc75a80f702fa448200ec037003e009c00881c50386005469f8085003a0034007929b281a02242fd860d1bae1bb409281051bea02eca9980230a3608b47a2401d8022029c69f82fd0d760214013940d17ae1aa436a8bd7003a4f0402184d7299a047429a936108a502161078010806f009c185801f001a023400884a9281601f2013c0110086007c0e281c3002a0d7c0138205001a1aec0ca84790cea51d4309945b0d32089c00e84ed010a04dc42a812d0ca25daa013c0270022010c00f8037001a0d6409786cf010e089c0658188810f007c0088027006e1a6c006832b0c06071405385fb014a00540e1835f0d16080c43e86cf008601241ac80732a6620bc065912d20d244e489084930e6100de013869b00220d7c00f81c3002a00dc03486ec806f009c008835f0d16007c00a83f7006e004400f80270d360d7c16d8d3f008606246ec80ca806f004400f80150161009e008801f002a4eac00f8087044e00440218015004e441c01b912e804f00440218087003e089c00a80272236440401bc6570161009e008835f008600340248359010e007c0e18101044e005453a80b3004e442c87f80371fb102ce8998fe1222200de29e82c3068229b2013d45d01860edc32b8145008e0cac1208da5056e2f5ca12808b1fca41a487e91151192009c01b40878022007c00a856906be010c0e180a7016606b404382dd27561bb42e692eb001a111c1ac804901ae255c0b440b38022007ca9980150ad20d7c02181c3223e44dc889910905ba4eac0978cc925d600348958fe3009211ec16188e8814f029c008801f0d2a1a3400a835f0dd1029e37a86f30de2029c71b8d9108da05041ab8452814f1bd400686f30de2007c053846d279a022a053c0111b0a06cca058d048023007c0088a2d0de61bc40ac80cb285e057a008c01f072a00442c8801f02b24d7a008c4631a7e004200fc01f014e145c05f83b904c102ae1af84d68153280c32b802c814f029c00f85910de60042053c0a701d634da053d6e30225028608186072916003204bd03f1fca069c78d403180620314794819d20e501f603e8234809b0134641405180a20572044c4f3065a2f5a037d04f02e645ba02ac9c90e3e05d2028c3f913f101362188b428093004c02c4045801a0d64022804900a22c52024c00d06b2011402480090072013402c801323c248047c99035260a087405082930eda4d5c40a919903da0014ac3945c809b0034004804c80a3002438a8b11009b0164009814a80930124a5785450a8614f458782591619012658a85410a5e14ec5938b31011a2cb2022c00d06b2002401c80450092016400980510a82028c2978f13009a015407a8b8d04b22dfa02acc93011a04a2028c1bd16da2ab4028813f030e4e8441f8741179631aa028c205009b04bc49f4049801a0d64004803919da3e4c73180a30ba22db2022c00d06b2002401c976900b201146768e630ba21c540978b68808b14c42a1853d008a012407a8f13035206bc7ee84f31f9501260978531025101165b28b67011a2da201cc00d00b2004c53a8715025e29ba015c33f0682293a006c045001e00e4022806f009200ac0268119068606f40aa813f00be0032026c04500924d14982800f0056594c54b8155009a1bb402f83f72abe1ae4aec8cdc809b01140378049068606f4015813f001b27ac0a98051082e01340064049808a0054007802b02aa071402a80492b3e1bb42b4805d879a209cadd404980aa0124022802b296203e454b815500ba015402281c5008600ac54b81552b0e5b546838117010e054415080b880bb022404b4055808a01bc02481c50386010c01594b1002a03e40078a9702aa144c11396d500aa04bc01ac05300ba369429580352cda029c32b90151daa47748ea9185023e0edc10c827d1029029e8ed80ab13360f8c52740559396390c1ad4049808a010c01594b101f205545328d6d00aa144c11396d50092272c0858b4d014610d478b817d1cf90156532804500860054015800f152e055c05389cf015217ec02a86ec81530114015815500de299402180a704e224441ad40a7808a00ac0aa96d5057a03bc413409780c6023e148808f035e569a047cf1302fe39da044c88501ce119c0f7406f83e6011602293c1008a0da4015804500de3d7c1a6950505621a3c07380888107002c1b4406f80ae554495d942f01c2034202ac9cb04d6246ca7a4045801200ac02c931b008a040c1ad404580560164412804500aa0ae4a1789c480ab05540ab89610dbe1b6427082d0808b4b7c0154031818a067c0d98f1e805700c401580550a2e020a018c02b0106) (q (ReplayFast.packedGroup 6 0x142003c0050002007caa49596800b001c00280290019001600380590062522c37a800505f20c1c099882525de203407186cf0d9a27ac0a98a03007a0cac31582a90ca608dc0c94007800a04e4001835b02624bac37886cb0c1d001600282fb01a60014001800d05f6005c003809c800b004c002851d2bc200644e48a3900de50cc06780672a9e424432b964a800b00640118013002e004400295bf09c20072002c00d2916217c00d8323001228d400240118026008c00b8011004a006427095970041009620584131051008637983072ca60b6c010815b01da5c041bb8163106651642304023802e0094013802f08ce0094013802f13920064011814f013e42442944027800e005a012c9c9285e0064a968050804700640098017003b1bcc02c8307001a006c190800912c2008a00cc97b002e147400881d0802f004c00b804300064c1417d800d02aa0b6c2c18d171a1e04ec05f8517137226aa00bcde5291657c400d8009017e145c4e4942f19f2013c4f540138026005c00d806d1bc6145c4e4942f0049005e00980030039004e0098017004e101ca17819709525c0400c89430019009e00b8013000e394440f942f1b6e280c08380bc802f004c0018119004d004e00380130d9e1bcc01680170066006c0a6800903e22724a1785f52c5100ce00686bb05a1005e01684670d9e005c0088ddb2b96207c04f9090802f1bcc03c942f002e015c40f814d001207c2016c97b080e051c00889d2804b01544608050804725e40b9894c803f003c00e4019aa9a044c0888929080d004600880190866006c00f800d00464c6c02c4023803e0c8427086f300b200244b08441008d004600c80112b2e007cb1d805880230044035402182b601e403f886c80330044009c00306b604e2008c103000f017c0504005851a29ba001c001000607140e1801b06be0054376812f004a52c4279813f037a0024a45800f0026186caf595872ed6078c07c8005044e00d41fa80cb0cc229d4398959500c100160028037011d001629c887900c627a497b85ef0e61000e00d835f00124c149a2800503c603e4008813d0006014c20786ec8007006c004835f064252c4001800503c6001c36784f32916315c37a8417260a4be49a2840f0b121e44233803b0a2e1482008c01b000a078c1af80f929620112003c01b000a078c07c811929160d7c14780090026561c00c86ed268a000c19186f50a2e00fc00880d50122001a008c01b000a078c07c948b06be0a3c0048003260a4be4279801101520602008c01b2962002400995870232522c1af828f260a00140f180030066018427992f9005a02dc07c853f023600e402581e119da17440084019882e14e2002d3050006006c1af80092916576c04e801303d9000eaed8021003652c4279832106be0024a4586f5013a00140e99305268a57c410484850716105c00c84e10a3a004cac380232b7a1bb43df80030b5600ec42d828105e500ee53a871514dd008e1f286cd07363ffc05780d50292060402994530b1214b401d828f10f214fc10b811b075a1cb439b8153115e01d40bd401980b6006406a802302a603ea00cc15302e1001600c801b001257c400280132ab50016982801b06be522c04e8321001200c40028185260a240c32d848502321bb42dc803d8c56280c0a980bd05e227aa00dc13906d2000426a80d32636006a018c0490686020c018948b007901261a181388063079c1a18031272e0714446403185f60b3400d8159260d009600a82fb04361bb2011c8d7008d003e007812f0045003e011808d0002070c0e281192bb6009cacb8251001e1bb4acf812500ba14ac4138569289a138c0188257113e17540e9802480635134000807107920de4118820903a5009e5d2800c8047023400092d501360e5401185912a920144011c0012a720e5200ec1550001006e018804c802f03040064011843a0732001c1cb051d0006008801f025e004400b800d003602ac008801b06be005c0068043003e070c00a801d000206940d480030dda160c03480228037005c0088043003a00040d581a5014e007c00d909b02f2089c32b90b88037003435d81c310f9005e008801f038a007400081ab0352005c94d801b00fa34fc0448f15057e12c200dc0170022007400081ab034a50bc10786090c09005e00f948b0022081402181c50386005400e8001034a0d7c024801b044e009c3e8801705460adc0868249284a00de0458a74802f00441af80270fa2007c00d822728ba010c0248205038a070c00a801d000206940d4802317ae005caad81430c2e00d2013c01f0036089c0088043003a00040d281a91a7e00dc011cf2d0cae3c8a00dc011003e07140e1801d000206940d480a7003634fc01182a30d261a6c1578966803700441af80430092007ca4581c5002a007400081a503521f4400d8023285e0a8ca12816880470194793401b80220d7c0218049040a0c4400e800103522f5c00b955b015a09ca000c011003e008c25a80011a7e04ac021801b06be009c0e287d1040a0124a45940d17ae005c074955b065617ec3068073024a041443c80bb25ee54cc28d83170ba101ce30185fb02ee045c01c9533247d009e00d8001002202ac006401b8022000409580431a7e007c00d942f018e22a41138099021d006e0008d3f003a025c0b3801b034e) (ReplayFast.packedGroup 3 0x4001948b000d000e0018001800a040c004800d00020014183812301a50026003835b0012001c183800c80130014020400780120014000801b00f60c8c0038059001609b496a813526360c3c0288001000a56fc08780950a3900260048005000201ec02c800b04da4c6c003881f02ba29bc146802b02e63d6c0518a6680134b5400040078136001400580db06d90016003801f0009001e0038005000601dc37a800f0002006c190805902b21b6c37093f90735001e00280070ade00542b44007800a001c001801e800f00141ca8005044e00041258009000e52e2004c9c9285e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32942 : (runProg 6 (evenMask 217) (s32942,get4 s32942 0) p32942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32942 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7088,(R u1 Z7 1)⟩,⟨Z940,Z4605,(R (R Z7694 u94 94) u111 111),Z940⟩,⟨Z1954,(R Z5545 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z6484 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4158,Z7202,(R u65 Z213 65)⟩,⟨Z1150,(R Z5094 u91 91),Z1150,Z1150⟩,⟨Z2159,(R Z5734 u103 103),Z2159,Z2159⟩,⟨(R u57 Z2922 57),(R Z6728 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4289,(R Z7333 u94 94),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5231 u87 87),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6034,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3211,Z6872,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z671 14),(R Z4470 u103 103),Z7494,(R u14 Z671 14)⟩,⟨Z1735,Z5390,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6246,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R Z6979 u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7118 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4653,(R (R Z7738 u94 94) u111 111),(R u4 Z990 4)⟩,⟨Z1982,Z5572,Z1982,Z1982⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6550 u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4190 u87 87),(R Z7235 u111 111),(R u15 Z290 15)⟩,⟨(R u96 Z1226 96),Z5132,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,(R Z5769 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2941 121),(R Z6754 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4328 u91 91) u103 103),(R (R Z7359 u94 94) u111 111),(R u4 Z561 4)⟩,⟨Z1485,(R Z5278 u87 87),Z1485,Z1485⟩,⟨Z2403,Z6076,Z2403,Z2403⟩,⟨Z3335,Z6904,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z716 15),Z4499,Z7546,(R u15 Z716 15)⟩,⟨Z1815,(R Z5426 u91 91),Z1815,Z1815⟩,⟨Z2634,(R Z6310 u94 94),Z2634,Z2634⟩,⟨Z3639,Z7010,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,Z7145,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1039 53),Z4705,(R Z7764 u94 94),(R u53 Z1039 53)⟩,⟨Z2067,(R Z5671 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z6614,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4218 u87 87),Z7268,(R u4 Z352 4)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨(R Z2267 u60 60),Z5813,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3011 57),(R Z6790 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4354 u91 91),(R Z7401 u94 94),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5318 u91 91),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u15 Z2419 15),(R Z6132 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3456,Z6926,Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4536 u103 103),Z7597,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1853 68),(R Z5474 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z6366,Z2693,Z2693⟩,⟨Z3696,Z7038,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3970,Z7179,(R u68 Z165 68)⟩,⟨Z1108,(R Z5072 u87 87),(R Z7834 u111 111),Z1108⟩,⟨(R u57 Z2091 57),(R (R Z5709 u103 103) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z6674,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),(R Z4252 u87 87),Z7296,(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),(R Z5204 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨(R u124 Z3094 124),Z6827,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u14 Z655 14),Z4386,Z7455,(R u14 Z655 14)⟩,⟨(R u96 Z1640 96),Z5354,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2491,Z6188,Z2491,Z2491⟩,⟨Z3536,(R Z6949 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z895,(R Z4566 u106 106),(R (R Z7649 u94 94) u111 111),Z895⟩,⟨(R u117 Z1917 117),(R Z5521 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6424,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3733,Z7062,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7098,(R u65 Z21 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4620,(R Z7702 u111 111),(R (R Z968 u87 87) u91 91)⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨(R u117 Z2749 117),Z6508,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z4166,(R Z7212 u111 111),Z228⟩,⟨Z1155,(R Z5101 u91 91),Z1155,Z1155⟩,⟨Z2189,(R Z5743 u103 103),Z2189,Z2189⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6738 u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z517,Z4294,Z7339,Z517⟩,⟨(R u124 Z1435 124),(R Z5254 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6044,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6884,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4476 u106 106),(R Z7512 u94 94),(R u14 Z676 14)⟩,⟨Z1761,Z5398,Z1761,Z1761⟩,⟨Z2581,Z6270,Z2581,Z2581⟩,⟨Z3583,Z6986,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,Z7126,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4673,(R Z7744 u94 94),(R u68 Z1006 68)⟩,⟨Z1995,Z5580,Z1995,Z1995⟩,⟨(R u117 Z2783 117),(R Z6562 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4197 u87 87),Z7244,(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5142 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u111 111),(R Z5779 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2945 121),(R Z6761 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4333 u91 91),(R Z7367 u111 111),(R u68 Z574 68)⟩,⟨(R Z1497 u94 94),(R Z5285 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2407,(R Z6090 u111 111),Z2407,Z2407⟩,⟨Z3351,Z6908,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z720 15),Z4512,Z7571,(R u15 Z720 15)⟩,⟨(R u4 Z1822 4),(R Z5445 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6322,Z2646,Z2646⟩,⟨Z3649,Z7018,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,Z7150,(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z4718,Z7782,(R u117 Z1067 117)⟩,⟨Z2072,Z5675,Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4228 u87 87),Z7276,(R u68 Z366 68)⟩,⟨Z1310,Z5174,Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z5822,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3015 57),Z6800,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4366 u91 91),Z7428,(R u15 Z613 15)⟩,⟨Z1566,(R Z5326 u91 91),Z1566,Z1566⟩,⟨(R u64 Z2457 64),Z6140,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3465,Z6933,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z814 1),(R Z4549 u103 103),Z7606,(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z5481 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6374,Z2698,Z2698⟩,⟨Z3712,Z7042,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4129 u91 91),(R Z7185 u111 111),(R u68 Z169 68)⟩,⟨Z1121,(R Z5078 u106 106),(R Z7843 u111 111),Z1121⟩,⟨(R u121 Z2123 121),(R (R Z5713 u103 103) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2906 u128 128),(R Z6690 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4265,Z7300,(R u65 Z427 65)⟩,⟨Z1349,(R (R (R Z5212 u87 87) u91 91) u106 106),Z1349,Z1349⟩,⟨(R Z2345 u111 111),Z5966,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6843 u94 94),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u14 Z659 14),Z4396,(R Z7465 u111 111),(R u14 Z659 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5366 u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6206,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3543,(R Z6961 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z905,(R Z4573 u106 106),Z7661,Z905⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R u53 Z2729 53),Z6436,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,Z7070,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R Z7104 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4632,(R Z7720 u111 111),(R u4 Z976 4)⟩,⟨Z1968,Z5559,Z1968,Z1968⟩,⟨Z2753,(R Z6534 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z251,Z4170,Z7220,Z251⟩,⟨(R Z1206 u32 32),Z5109,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,(R Z5757 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z6742,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4309,Z7347,(R (R Z544 u79 79) u91 91)⟩,⟨Z1447,(R (R Z5261 u87 87) u103 103),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6054,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R Z3263 u111 111),Z6889,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u15 Z708 15),Z4482,(R Z7519 u111 111),(R u15 Z708 15)⟩,⟨Z1779,Z5408,Z1779,Z1779⟩,⟨Z2599,(R Z6284 u111 111),Z2599,Z2599⟩,⟨Z3591,(R Z6997 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R Z7132 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4678,(R (R Z7751 u94 94) u111 111),(R u68 Z1013 68)⟩,⟨Z2003,(R Z5659 u103 103),Z2003,Z2003⟩,⟨Z2806,Z6578,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R Z4206 u87 87),(R Z7251 u94 94),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5150 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),Z5795,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6770,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4342 u91 91),Z7384,(R u68 Z583 68)⟩,⟨(R u14 Z1506 14),(R Z5297 u87 87),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2411 15),Z6106,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3357,Z6913,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z724 15),(R Z4517 u103 103),Z7579,(R u15 Z724 15)⟩,⟨(R u4 Z1831 4),(R Z5453 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6336,Z2660,Z2660⟩,⟨Z3677,Z7023,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3906 u87 87),(R Z7160 u111 111),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5058 u87 87) u91 91),Z7797,Z1088⟩,⟨(R Z2078 u103 103),Z5686,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u64 Z2876 64),(R Z6644 u111 111),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4233 u87 87),Z7281,(R u68 Z373 68)⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨(R Z2290 u106 106),Z5831,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6810,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4376,(R Z7434 u94 94),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1570 15),Z5332,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2462 64),Z6154,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3503,Z6937,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4556 u106 106),(R Z7624 u111 111),(R u65 Z849 65)⟩,⟨Z1871,(R Z5490 u91 91),Z1871,Z1871⟩,⟨Z2704,Z6394,Z2704,Z2704⟩,⟨Z3719,Z7049,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4141,(R Z7192 u94 94),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),Z5082,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u106 106),(R Z5719 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2910 u128 128),Z6716,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z436,(R Z4272 u103 103),(R Z7304 u111 111),Z436⟩,⟨Z1361,(R (R Z5221 u87 87) u91 91),Z1361,Z1361⟩,⟨Z2349,Z5986,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6852,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4402,(R Z7476 u111 111),(R u14 Z663 14)⟩,⟨(R u65 Z1689 65),(R Z5374 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6214,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3550,Z6965,Z3550,Z3550⟩⟩,⟨⟨Z914,(R Z4586 u106 106),(R Z7675 u111 111),Z914⟩,⟨Z1939,(R (R Z5532 u103 103) u106 106),Z1939,Z1939⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6456 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3775,Z7076,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,Z7112,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4647,(R Z7734 u94 94),(R u4 Z984 4)⟩,⟨Z1973,Z5566,Z1973,Z1973⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6542 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z276 u78 78),Z4185,(R Z7228 u94 94),(R Z276 u78 78)⟩,⟨Z1221,(R Z5127 u103 103),Z1221,Z1221⟩,⟨Z2212,(R Z5763 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z6748,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4316 u91 91),(R Z7354 u94 94),(R u4 Z554 4)⟩,⟨(R Z1470 u61 61),(R (R Z5270 u87 87) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6066,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z712 15),Z4491,(R (R Z7528 u94 94) u111 111),(R u15 Z712 15)⟩,⟨Z1799,(R (R Z5421 u91 91) u106 106),Z1799,Z1799⟩,⟨Z2608,Z6298,Z2608,Z2608⟩,⟨Z3596,Z7004,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,Z7139,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4692,(R Z7757 u94 94),(R u53 Z1027 53)⟩,⟨Z2044,(R Z5665 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2810 53),Z6596,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4213 u87 87) u106 106),Z7259,(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),Z5159,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2244,Z5802,Z2244,Z2244⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6783 u94 94),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4349 u91 91),(R Z7389 u111 111),(R u68 Z590 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5306 u87 87),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2415,Z6118,Z2415,Z2415⟩,⟨Z3413,Z6919,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z730 15),(R Z4529 u103 103),(R Z7589 u94 94),(R u15 Z730 15)⟩,⟨(R u4 Z1837 4),(R (R Z5465 u91 91) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3690,(R Z7031 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3938,(R Z7167 u111 111),(R u68 Z161 68)⟩,⟨Z1099,(R Z5064 u87 87),Z7819,Z1099⟩,⟨Z2082,Z5694,Z2082,Z2082⟩,⟨Z2882,(R Z6662 u111 111),Z2882,Z2882⟩⟩,⟨⟨Z384,(R Z4238 u87 87),Z7288,Z384⟩,⟨(R Z1336 u94 94),(R Z5194 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2318 u61 61),Z5846,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u124 Z3087 124),Z6821,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4381 u106 106),(R Z7448 u94 94),(R Z650 u78 78)⟩,⟨(R u96 Z1583 96),Z5336,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u64 Z2470 64),Z6176,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3530,Z6942,Z3530,Z3530⟩⟩,⟨⟨Z882,(R Z4561 u106 106),(R Z7643 u94 94),Z882⟩,⟨(R u117 Z1903 117),(R Z5498 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2710 124),Z6414,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3725,Z7056,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4149 u106 106),Z7197,(R u65 Z206 65)⟩,⟨Z1135,(R Z5090 u91 91),Z1135,Z1135⟩,⟨Z2149,(R Z5728 u103 103),Z2149,Z2149⟩,⟨(R u57 Z2917 57),Z6722,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4278,(R Z7322 u94 94),(R Z487 u78 78)⟩,⟨Z1394,(R Z5226 u87 87),Z1394,Z1394⟩,⟨(R u62 Z2354 62),Z6006,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u64 (R u62 Z3172 62) 64),Z6863,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R u14 Z667 14),Z4417,(R Z7483 u111 111),(R u14 Z667 14)⟩,⟨Z1706,(R Z5381 u106 106),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6222 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,Z6973,Z3568,Z3568⟩⟩,⟨⟨Z924,Z4597,(R Z7685 u111 111),Z924⟩,⟨Z1947,(R Z5541 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z6470,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3782,Z7083,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z7089,(R u1 Z14 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4606,(R Z7695 u94 94),(R (R Z964 u87 87) u91 91)⟩,⟨Z1959,(R Z5546 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z6486,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4162,Z7204,(R u65 Z214 65)⟩,⟨Z1151,(R Z5095 u91 91),Z1151,Z1151⟩,⟨Z2160,(R Z5737 u103 103),Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z6732,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4290,Z7334,Z493⟩,⟨(R u96 Z1431 96),(R Z5234 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u62 Z2360 62),Z6036,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u64 Z3216 64),Z6874,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4472 u103 103),Z7501,(R u14 Z672 14)⟩,⟨Z1736,Z5393,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6254 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,Z6980,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7119,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4654,(R Z7739 u94 94),(R u68 Z999 68)⟩,⟨Z1984,Z5573,Z1984,Z1984⟩,⟨(R u53 Z2763 53),(R Z6552 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4193 u87 87) u91 91),Z7236,(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),Z5134,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,(R Z5770 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6755,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4329 u91 91) u106 106),Z7364,(R u4 Z563 4)⟩,⟨Z1487,(R Z5279 u87 87),Z1487,Z1487⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z717 15),Z4500,Z7553,(R u15 Z717 15)⟩,⟨(R Z1816 u103 103),(R Z5427 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2635,(R Z6312 u94 94),Z2635,Z2635⟩,⟨Z3642,(R Z7013 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,Z7146,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4706,(R (R Z7766 u94 94) u111 111),(R u117 Z1056 117)⟩,⟨Z2068,Z5672,Z2068,Z2068⟩,⟨(R u53 Z2821 53),Z6616,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4220 u87 87),(R Z7269 u111 111),(R u4 Z353 4)⟩,⟨Z1300,Z5168,Z1300,Z1300⟩,⟨(R Z2268 u60 60),Z5817,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3012 57),Z6791,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4355 u91 91),Z7419,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1553,(R Z5319 u91 91),Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6133,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3458,Z6927,Z3458,Z3458⟩⟩,⟨⟨(R u96 Z803 96),(R Z4537 u103 103),Z7598,(R u96 Z803 96)⟩,⟨(R u68 Z1854 68),(R Z5476 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2694 124),Z6368,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3707,Z7039,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4122 u87 87),Z7182,(R u68 Z166 68)⟩,⟨Z1114,(R Z5073 u91 91),(R Z7837 u111 111),Z1114⟩,⟨(R u57 Z2093 57),(R (R Z5710 u103 103) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2898,Z6676,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z421 65),(R Z4254 u91 91),(R Z7297 u94 94),(R u65 Z421 65)⟩,⟨Z1343,(R Z5207 u87 87),Z1343,Z1343⟩,⟨Z2330,Z5954,Z2330,Z2330⟩,⟨(R u124 Z3098 124),(R Z6836 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u14 Z656 14),Z4388,Z7456,(R u14 Z656 14)⟩,⟨(R u96 Z1649 96),Z5356,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z6194 u94 94),Z2493,Z2493⟩,⟨Z3538,Z6950,Z3538,Z3538⟩⟩,⟨⟨Z899,(R Z4569 u106 106),(R Z7650 u94 94),Z899⟩,⟨(R Z1919 u103 103),(R Z5522 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2725 53),Z6426,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3735,Z7064,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,Z7099,(R u65 Z22 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4625,Z7712,(R (R Z969 u87 87) u91 91)⟩,⟨Z1964,Z5554,Z1964,Z1964⟩,⟨(R u117 Z2750 117),Z6510,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z237 14),Z4167,Z7216,(R u14 Z237 14)⟩,⟨Z1182,Z5103,Z1182,Z1182⟩,⟨Z2191,(R Z5749 u103 103),Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z6739,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,Z4296,(R Z7340 u111 111),Z523⟩,⟨(R u124 Z1436 124),(R Z5257 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u62 Z2365 62),Z6046,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3259 u128 128),Z6885,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u14 Z677 14),Z4477,Z7513,(R u14 Z677 14)⟩,⟨(R Z1762 u106 106),Z5399,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z6278,Z2582,Z2582⟩,⟨Z3585,(R Z6989 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R Z7128 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4674,(R (R Z7745 u94 94) u111 111),(R u68 Z1008 68)⟩,⟨Z1998,Z5583,Z1998,Z1998⟩,⟨(R u117 Z2785 117),(R Z6564 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4198 u87 87),(R Z7245 u111 111),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5144 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u111 111),(R Z5785 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2946,Z6764,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),(R Z4334 u91 91),Z7373,(R u68 Z577 68)⟩,⟨(R Z1498 u94 94),(R Z5288 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2408 15),(R Z6092 u111 111),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3352,Z6910,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4513 u103 103) u106 106),Z7574,(R u15 Z721 15)⟩,⟨(R u4 Z1825 4),(R Z5447 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6326,Z2649,Z2649⟩,⟨Z3671,(R Z7019 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3884,Z7152,(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z4719,(R Z7784 u111 111),(R u117 Z1069 117)⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4229 u87 87),Z7278,(R u68 Z367 68)⟩,⟨Z1311,Z5177,Z1311,Z1311⟩,⟨(R u124 Z2278 124),Z5824,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6803 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4368 u91 91),Z7430,(R u15 Z615 15)⟩,⟨(R u15 Z1567 15),Z5328,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2459,Z6144,Z2459,Z2459⟩,⟨Z3467,Z6934,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z825 1),(R Z4550 u103 103),Z7614,(R u1 Z825 1)⟩,⟨(R u68 Z1862 68),(R Z5484 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2700 124),Z6380,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3713,(R Z7043 u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4130 u91 91),Z7186,(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),Z5079,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5716 u103 103) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2907 u128 128),(R Z6692 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4266,Z7301,(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5213 u87 87) u91 91),Z1352,Z1352⟩,⟨Z2346,Z5970,Z2346,Z2346⟩,⟨(R u124 Z3102 124),(R Z6844 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u14 Z660 14),Z4397,(R Z7471 u111 111),(R u14 Z660 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5369 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2502 u111 111),Z6208,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3546,Z6962,Z3546,Z3546⟩⟩,⟨⟨Z908,(R Z4574 u106 106),Z7663,Z908⟩,⟨Z1933,Z5527,Z1933,Z1933⟩,⟨(R u53 Z2731 53),(R Z6440 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,Z7071,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,Z7107,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4634,(R Z7724 u111 111),(R u4 Z978 4)⟩,⟨Z1970,Z5561,Z1970,Z1970⟩,⟨(R u53 Z2754 53),(R Z6536 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z264,Z4172,Z7221,Z264⟩,⟨(R Z1207 u32 32),Z5110,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R Z5760 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z6744,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4310,Z7349,(R (R Z545 u79 79) u91 91)⟩,⟨Z1450,(R (R Z5264 u87 87) u103 103),Z1450,Z1450⟩,⟨Z2376,Z6058,Z2376,Z2376⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6891 u94 94),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4486,(R Z7522 u94 94),(R u15 Z709 15)⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨Z2601,Z6286,Z2601,Z2601⟩,⟨Z3593,(R (R Z6998 u94 94) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R Z7133 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4679,(R Z7754 u94 94),(R u68 Z1015 68)⟩,⟨Z2030,(R Z5662 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z6582,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4209 u87 87) u103 103),(R Z7252 u94 94),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z5151 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),Z5796,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2954 57),Z6775,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4345 u91 91),(R Z7385 u111 111),(R u68 Z586 68)⟩,⟨(R u62 Z1507 62),(R Z5299 u87 87),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨Z3359,(R Z6914 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z725 15),(R Z4520 u103 103),Z7582,(R u15 Z725 15)⟩,⟨(R u4 Z1833 4),(R (R Z5457 u91 91) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R Z6338 u111 111),Z2661,Z2661⟩,⟨Z3683,(R Z7024 u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3914 u91 91),Z7161,(R u4 Z158 4)⟩,⟨Z1090,(R Z5059 u87 87),(R Z7800 u111 111),Z1090⟩,⟨(R Z2079 u103 103),Z5687,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u64 Z2877 64),Z6654,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4234 u87 87),Z7283,(R u68 Z377 68)⟩,⟨Z1328,Z5186,Z1328,Z1328⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z6814,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4377 u103 103),(R Z7441 u111 111),(R (R Z647 u78 78) u79 79)⟩,⟨Z1571,Z5333,Z1571,Z1571⟩,⟨(R u64 Z2464 64),(R Z6158 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3505,Z6939,Z3505,Z3505⟩⟩,⟨⟨Z859,(R Z4557 u106 106),(R Z7627 u111 111),Z859⟩,⟨(R u53 Z1874 53),(R Z5493 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2706 124),Z6402,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3721,(R Z7050 u111 111),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4142,Z7193,(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),Z5084,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,(R Z5721 u103 103),Z2138,Z2138⟩,⟨(R Z2911 u128 128),Z6718,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z440,(R Z4273 u106 106),(R Z7310 u94 94),Z440⟩,⟨Z1363,(R Z5223 u87 87),Z1363,Z1363⟩,⟨(R u62 Z2351 62),(R Z5990 u94 94),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6853 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4404,Z7477,(R u14 Z664 14)⟩,⟨(R u65 Z1694 65),(R Z5375 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u128 128),Z6218,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3563,Z6967,Z3563,Z3563⟩⟩,⟨⟨Z915,Z4589,(R Z7679 u111 111),Z915⟩,⟨Z1942,(R Z5535 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6458,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3776,Z7078,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,Z7114,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4648,(R Z7735 u94 94),(R u4 Z986 4)⟩,⟨Z1974,Z5567,Z1974,Z1974⟩,⟨(R u53 Z2759 53),(R Z6544 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4186,Z7229,(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5128 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2213,(R Z5764 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2938 121),Z6749,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4322 u91 91),(R Z7356 u94 94),(R u4 Z555 4)⟩,⟨(R Z1471 u61 61),(R (R Z5273 u87 87) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6069,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3325,(R Z6898 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z713 15),Z4493,(R Z7529 u94 94),(R u15 Z713 15)⟩,⟨Z1805,(R Z5423 u91 91),Z1805,Z1805⟩,⟨Z2610,Z6302,Z2610,Z2610⟩,⟨Z3613,Z7005,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,Z7140,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4693,(R Z7759 u94 94),(R u53 Z1032 53)⟩,⟨Z2052,(R Z5666 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2817 53),Z6602,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4214 u87 87) u106 106),Z7260,(R u4 Z346 4)⟩,⟨Z1288,Z5161,Z1288,Z1288⟩,⟨Z2246,Z5803,Z2246,Z2246⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6784,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4350 u91 91),(R Z7392 u111 111),(R u68 Z592 68)⟩,⟨(R u14 Z1517 14),(R Z5309 u87 87),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2416 15),Z6122,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z731 15),(R Z4530 u103 103),(R Z7591 u94 94),(R u15 Z731 15)⟩,⟨(R u4 Z1838 4),(R (R Z5466 u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3691,Z7032,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3942,Z7173,(R u68 Z162 68)⟩,⟨Z1100,(R Z5066 u87 87),(R Z7820 u111 111),Z1100⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨Z2891,(R Z6664 u111 111),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z389 1),(R Z4240 u87 87),(R Z7290 u111 111),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R (R Z5198 u87 87) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2319 u61 61),Z5849,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u124 Z3088 124),Z6823,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4382 u106 106),(R Z7449 u94 94),(R Z651 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5339,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u64 Z2471 64),Z6180,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3531,(R Z6943 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z885,(R Z4563 u106 106),(R Z7646 u94 94),Z885⟩,⟨(R u117 Z1905 117),(R Z5499 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2715,Z6416,Z2715,Z2715⟩,⟨Z3726,Z7057,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4150 u106 106),Z7198,(R u65 Z207 65)⟩,⟨Z1137,(R (R Z5091 u91 91) u103 103),Z1137,Z1137⟩,⟨Z2151,(R Z5731 u103 103),Z2151,Z2151⟩,⟨(R u57 Z2918 57),Z6724,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4281,Z7323,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),(R Z5227 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u14 Z2355 14),Z6014,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z6866 u111 111),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u14 Z668 14),Z4418,(R Z7486 u111 111),(R u14 Z668 14)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6224 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩,⟨⟨Z926,Z4598,(R Z7688 u94 94),Z926⟩,⟨Z1949,(R Z5542 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2741 117),Z6474,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3783,(R Z7085 u94 94),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3791,Z7091,(R u1 Z18 1)⟩,⟨(R Z966 u87 87),Z4608,Z7699,(R Z966 u87 87)⟩,⟨Z1961,(R Z5547 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2747 117),(R Z6494 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4163,(R Z7205 u94 94),(R u65 Z218 65)⟩,⟨Z1153,(R Z5096 u91 91),Z1153,Z1153⟩,⟨Z2161,(R Z5738 u103 103),Z2161,Z2161⟩,⟨(R u57 Z2927 57),Z6733,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4292,Z7337,(R u15 Z500 15)⟩,⟨(R u96 Z1432 96),(R (R Z5248 u87 87) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u14 Z2361 14),Z6040,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3221 64),(R Z6875 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4473 u106 106),(R Z7502 u94 94),(R u14 Z674 14)⟩,⟨Z1750,Z5396,Z1750,Z1750⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3581,(R Z6982 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,Z7122,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4670,(R Z7742 u94 94),(R u68 Z1002 68)⟩,⟨Z1986,Z5576,Z1986,Z1986⟩,⟨(R u117 Z2780 117),(R Z6554 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4194 u87 87) u91 91),(R Z7238 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1231 u87 87),Z5137,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2224,(R Z5773 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6758,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4330 u91 91) u106 106),Z7365,(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),(R Z5281 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2405 15),Z6086,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z718 15),Z4509,(R Z7561 u111 111),(R u15 Z718 15)⟩,⟨(R Z1817 u103 103),(R Z5430 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,Z6314,Z2639,Z2639⟩,⟨Z3645,Z7016,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3881,Z7148,(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z4708,(R Z7773 u111 111),(R u117 Z1058 117)⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨(R u53 Z2822 53),(R Z6618 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4221 u87 87),Z7274,(R u68 Z361 68)⟩,⟨Z1302,Z5171,Z1302,Z1302⟩,⟨Z2273,Z5818,Z2273,Z2273⟩,⟨(R u57 Z3013 57),Z6793,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4356 u91 91),(R Z7420 u111 111),(R u14 Z609 14)⟩,⟨Z1564,(R Z5320 u91 91),Z1564,Z1564⟩,⟨(R u15 Z2421 15),Z6136,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3460,Z6928,Z3460,Z3460⟩⟩,⟨⟨(R u96 Z804 96),(R Z4538 u103 103),Z7599,(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),(R Z5477 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,Z6370,Z2695,Z2695⟩,⟨Z3708,Z7040,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,Z7183,(R u68 Z167 68)⟩,⟨Z1115,Z5074,Z7838,Z1115⟩,⟨(R u57 Z2095 57),(R (R Z5711 u103 103) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,(R Z6678 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),Z4258,Z7298,(R u65 Z422 65)⟩,⟨Z1346,(R (R Z5208 u87 87) u91 91),Z1346,Z1346⟩,⟨(R Z2342 u111 111),Z5958,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6839 u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4392,Z7457,(R u14 Z657 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5364 u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2495,(R Z6196 u94 94),Z2495,Z2495⟩,⟨Z3539,Z6953,Z3539,Z3539⟩⟩,⟨⟨Z901,(R Z4570 u106 106),Z7653,Z901⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6430,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3737,(R Z7065 u111 111),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7100,(R u65 Z23 65)⟩,⟨Z970,Z4626,(R Z7715 u111 111),Z970⟩,⟨Z1965,Z5555,Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z6520,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4168,(R Z7217 u94 94),(R u14 Z243 14)⟩,⟨Z1186,(R Z5104 u103 103),Z1186,Z1186⟩,⟨Z2193,(R Z5753 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2931 121),Z6740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4297,Z7341,(R (R Z540 u79 79) u91 91)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5259 u87 87) u103 103),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u14 Z2366 14),Z6050,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6886,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4478,Z7516,(R u15 Z706 15)⟩,⟨(R Z1764 u106 106),Z5402,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6280,Z2585,Z2585⟩,⟨Z3586,(R Z6992 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R Z7129 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4676,(R Z7749 u94 94),(R u68 Z1010 68)⟩,⟨Z2001,(R (R Z5653 u103 103) u106 106),Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z6570,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4200 u87 87),(R Z7248 u94 94),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1248 57),(R Z5147 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u111 111),Z5789,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6767,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4336 u91 91),(R Z7380 u111 111),(R u68 Z580 68)⟩,⟨Z1499,(R Z5291 u87 87),Z1499,Z1499⟩,⟨Z2409,Z6094,Z2409,Z2409⟩,⟨Z3353,Z6911,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4514 u103 103) u106 106),(R Z7575 u111 111),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),(R Z5449 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6330,Z2658,Z2658⟩,⟨Z3674,Z7020,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R Z7155 u111 111),(R u4 Z152 4)⟩,⟨Z1076,Z4720,(R Z7788 u111 111),Z1076⟩,⟨Z2076,Z5679,Z2076,Z2076⟩,⟨(R (R Z2857 u87 87) u103 103),Z6640,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4230 u87 87),Z7279,(R u68 Z371 68)⟩,⟨Z1312,Z5178,Z1312,Z1312⟩,⟨(R u124 Z2285 124),Z5827,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6808 u94 94),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z644,Z4373,(R Z7431 u111 111),Z644⟩,⟨Z1568,(R Z5329 u103 103),Z1568,Z1568⟩,⟨(R u64 Z2460 64),Z6148,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3489,Z6935,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4552 u103 103),Z7619,(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z5487 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2701 124),Z6382,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3716,Z7044,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4134,Z7190,(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),Z5080,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5717 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R Z6704 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4269 u103 103),Z7302,(R u65 Z430 65)⟩,⟨Z1355,(R (R Z5215 u87 87) u91 91),Z1355,Z1355⟩,⟨(R Z2347 u111 111),Z5978,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6845 u94 94) u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u14 Z661 14),Z4398,Z7474,(R u14 Z661 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5372 u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6210,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3547,Z6963,Z3547,Z3547⟩⟩,⟨⟨Z911,(R Z4576 u106 106),Z7667,Z911⟩,⟨Z1935,Z5528,Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z6442,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3756,(R Z7072 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3808,(R Z7108 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4645,(R Z7727 u111 111),(R u4 Z980 4)⟩,⟨Z1971,Z5562,Z1971,Z1971⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6538 u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z270,Z4174,Z7223,Z270⟩,⟨(R Z1208 u32 32),Z5111,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z6745 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,Z4312,(R Z7350 u111 111),Z546⟩,⟨Z1458,(R (R Z5267 u87 87) u103 103),Z1458,Z1458⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6062 u94 94),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6892,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4487,(R Z7525 u94 94),(R u15 Z710 15)⟩,⟨Z1787,Z5414,Z1787,Z1787⟩,⟨Z2602,Z6294,Z2602,Z2602⟩,⟨Z3594,Z7001,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R (R Z7134 u94 94) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4689,(R Z7755 u94 94),(R u68 Z1016 68)⟩,⟨Z2033,(R Z5663 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2808 53),Z6586,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4210 u87 87) u103 103),(R Z7253 u94 94),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5153 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5798,Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z6776 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4346 u91 91),Z7386,(R u68 Z587 68)⟩,⟨(R u14 Z1508 14),(R Z5302 u87 87),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2413,Z6112,Z2413,Z2413⟩,⟨Z3373,Z6915,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z728 15),(R Z4524 u103 103),Z7584,(R u15 Z728 15)⟩,⟨(R u4 Z1834 4),(R (R Z5460 u91 91) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R Z6340 u111 111),Z2663,Z2663⟩,⟨Z3684,Z7025,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3930 u103 103),Z7163,(R u68 Z159 68)⟩,⟨Z1093,(R Z5061 u87 87),(R Z7805 u111 111),Z1093⟩,⟨(R Z2080 u103 103),Z5688,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),(R Z4236 u87 87),(R Z7284 u111 111),(R u68 Z378 68)⟩,⟨Z1330,Z5189,Z1330,Z1330⟩,⟨Z2300,Z5842,Z2300,Z2300⟩,⟨(R u121 Z3039 121),(R Z6819 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4378 u103 103),(R Z7444 u94 94),(R (R Z648 u78 78) u79 79)⟩,⟨(R u15 Z1572 15),Z5334,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2466 64),Z6162,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3527,Z6940,Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z4558 u106 106),(R Z7633 u94 94),Z864⟩,⟨(R u53 Z1879 53),(R Z5494 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2707 124),(R Z6410 u94 94),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3722,Z7053,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4143,Z7194,(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),Z5087,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2141,(R Z5724 u103 103),Z2141,Z2141⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4274 u106 106),(R Z7317 u111 111),(R u14 Z459 14)⟩,⟨Z1364,(R (R Z5224 u87 87) u103 103),Z1364,Z1364⟩,⟨(R u14 Z2352 14),Z5998,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6859,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4406,Z7479,(R u14 Z665 14)⟩,⟨(R u65 Z1698 65),(R Z5376 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6220,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3564,(R Z6968 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z916,Z4592,(R Z7682 u111 111),Z916⟩,⟨Z1945,(R Z5537 u103 103),Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6462,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3778,(R Z7079 u111 111),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7115 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4650,(R Z7736 u94 94),(R u4 Z987 4)⟩,⟨Z1975,Z5568,Z1975,Z1975⟩,⟨(R u53 Z2760 53),(R Z6546 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4188,Z7232,(R Z280 u78 78)⟩,⟨(R u96 Z1223 96),Z5129,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2214,(R Z5767 u106 106),Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z6751,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4325 u91 91) u103 103),(R Z7357 u94 94),(R u4 Z557 4)⟩,⟨(R Z1472 u61 61),(R (R Z5276 u87 87) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6070,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3331,Z6901,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z714 15),Z4494,Z7540,(R u15 Z714 15)⟩,⟨(R Z1813 u103 103),(R Z5424 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2611,Z6306,Z2611,Z2611⟩,⟨Z3620,(R Z7006 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,Z7141,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1036 53),Z4694,(R (R Z7760 u94 94) u111 111),(R u53 Z1036 53)⟩,⟨Z2055,(R Z5667 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6606,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4216 u87 87) u106 106),Z7261,(R u4 Z347 4)⟩,⟨Z1291,Z5164,Z1291,Z1291⟩,⟨Z2264,Z5806,Z2264,Z2264⟩,⟨(R u121 Z2981 121),Z6787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z595,(R Z4352 u91 91),(R Z7395 u111 111),Z595⟩,⟨(R u62 Z1518 62),(R Z5313 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u15 Z2417 15),Z6126,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3451,(R Z6922 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z758,(R Z4533 u103 103),(R Z7593 u94 94),Z758⟩,⟨(R u68 Z1848 68),(R (R Z5469 u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u60 60),(R Z6362 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3692,(R Z7034 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3954,Z7176,(R u68 Z163 68)⟩,⟨Z1101,(R Z5067 u87 87),(R Z7824 u111 111),Z1101⟩,⟨(R u57 Z2086 57),Z5704,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,Z6666,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z401 1),(R Z4249 u87 87),Z7293,(R u1 Z401 1)⟩,⟨Z1338,(R Z5200 u87 87),Z1338,Z1338⟩,⟨(R Z2320 u61 61),Z5856,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u124 Z3092 124),Z6825,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4384 u106 106),(R (R Z7450 u94 94) u111 111),(R u14 Z653 14)⟩,⟨(R u96 Z1637 96),(R Z5352 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2473 64),Z6182,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3533,Z6944,Z3533,Z3533⟩⟩,⟨⟨Z891,(R Z4564 u106 106),(R Z7647 u94 94),Z891⟩,⟨(R u117 Z1907 117),(R Z5502 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6418,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,(R Z7058 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4153,(R Z7199 u111 111),(R u65 Z208 65)⟩,⟨Z1141,(R (R Z5092 u91 91) u106 106),Z1141,Z1141⟩,⟨Z2154,(R Z5732 u103 103),Z2154,Z2154⟩,⟨(R u57 Z2920 57),Z6725,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4282,(R Z7329 u111 111),(R Z490 u106 106)⟩,⟨(R Z1418 u60 60),(R Z5228 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u62 Z2356 62),(R Z6018 u111 111),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z6870,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u14 Z669 14),Z4420,(R Z7491 u94 94),(R u14 Z669 14)⟩,⟨Z1726,Z5386,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6234,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩,⟨⟨Z935,Z4600,(R Z7691 u94 94),Z935⟩,⟨Z1950,(R Z5543 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2742 117),Z6478,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3784,Z7086,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3792,Z7096,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),Z4617,Z7701,(R Z967 u91 91)⟩,⟨Z1962,(R Z5550 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2748 117),(R Z6496 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4164,Z7211,(R u65 Z219 65)⟩,⟨Z1154,(R Z5098 u91 91),Z1154,Z1154⟩,⟨Z2162,(R Z5739 u103 103),Z2162,Z2162⟩,⟨(R u57 Z2928 57),Z6736,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4293,Z7338,(R u15 Z512 15)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5249 u87 87),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u62 Z2362 62),Z6042,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3237 u61 61),(R Z6878 u111 111),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4474 u106 106),(R Z7509 u111 111),(R u14 Z675 14)⟩,⟨(R Z1760 u106 106),Z5397,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z6262,Z2576,Z2576⟩,⟨Z3582,Z6985,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,Z7124,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4672,(R Z7743 u94 94),(R u68 Z1004 68)⟩,⟨Z1990,Z5577,Z1990,Z1990⟩,⟨(R u117 Z2782 117),(R (R Z6560 u94 94) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4196 u87 87) u91 91),Z7242,(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,(R Z5141 u103 103),Z1235,Z1235⟩,⟨Z2225,(R Z5775 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z6760,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4332 u91 91) u106 106),Z7366,(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),(R Z5284 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,Z6088,Z2406,Z2406⟩,⟨Z3341,(R Z6907 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z719 15),Z4510,(R Z7568 u94 94),(R u15 Z719 15)⟩,⟨Z1818,(R (R Z5444 u91 91) u106 106),Z1818,Z1818⟩,⟨Z2645,Z6318,Z2645,Z2645⟩,⟨Z3647,Z7017,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3882,(R Z7149 u111 111),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),Z4717,(R Z7779 u111 111),(R u117 Z1059 117)⟩,⟨Z2071,Z5674,Z2071,Z2071⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4226 u87 87),(R Z7275 u111 111),(R u68 Z365 68)⟩,⟨Z1305,Z5172,Z1305,Z1305⟩,⟨(R u124 Z2274 124),Z5819,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),(R Z6796 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4365 u91 91),(R Z7424 u94 94),(R u15 Z611 15)⟩,⟨(R u15 Z1565 15),(R Z5323 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨Z3462,(R Z6929 u111 111),Z3462,Z3462⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4540 u103 103),Z7601,(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1859 68),(R Z5480 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2697 124),Z6372,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3710,Z7041,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4128,Z7184,(R u68 Z168 68)⟩,⟨Z1118,(R Z5077 u103 103),(R Z7840 u111 111),Z1118⟩,⟨(R u121 Z2121 121),(R (R Z5712 u103 103) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,Z6682,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z424 65),Z4260,Z7299,(R u65 Z424 65)⟩,⟨Z1347,(R (R Z5210 u87 87) u91 91),Z1347,Z1347⟩,⟨(R Z2344 u111 111),Z5962,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6842 u94 94),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u14 Z658 14),Z4394,(R Z7458 u111 111),(R u14 Z658 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5365 u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2498,Z6202,Z2498,Z2498⟩,⟨Z3540,(R Z6956 u111 111),Z3540,Z3540⟩⟩,⟨⟨Z903,(R Z4572 u106 106),Z7654,Z903⟩,⟨Z1929,Z5525,Z1929,Z1929⟩,⟨(R u53 Z2728 53),Z6434,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,Z7068,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,Z7103,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4628,Z7719,(R u4 Z973 4)⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨(R u117 Z2752 117),(R Z6524 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4169,Z7219,(R u14 Z248 14)⟩,⟨(R Z1203 u32 32),Z5108,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2194,(R Z5754 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z6741,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4298,(R Z7343 u94 94),(R Z543 u91 91)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5260 u87 87) u103 103),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6052,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6888,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4480,Z7518,(R u15 Z707 15)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨Z2598,(R Z6282 u111 111),Z2598,Z2598⟩,⟨Z3589,(R Z6995 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R Z7131 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4677,(R Z7750 u94 94),(R u68 Z1012 68)⟩,⟨Z2002,(R Z5654 u103 103),Z2002,Z2002⟩,⟨(R u117 Z2789 117),Z6576,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z334,(R Z4205 u87 87),(R Z7250 u94 94),Z334⟩,⟨(R u121 Z1268 121),(R Z5149 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z5792,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6769 u94 94),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4337 u91 91),Z7383,(R u68 Z581 68)⟩,⟨Z1505,(R Z5294 u87 87),Z1505,Z1505⟩,⟨(R u15 Z2410 15),Z6101,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3355,Z6912,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4516 u103 103) u106 106),(R Z7578 u94 94),(R u15 Z723 15)⟩,⟨(R u4 Z1828 4),(R Z5450 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6334,Z2659,Z2659⟩,⟨Z3675,Z7022,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,Z7159,(R u4 Z153 4)⟩,⟨Z1087,(R Z5057 u87 87),(R Z7791 u111 111),Z1087⟩,⟨(R Z2077 u103 103),Z5680,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2859,(R Z6642 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),(R Z4232 u87 87),(R Z7280 u111 111),(R u68 Z372 68)⟩,⟨Z1313,Z5179,Z1313,Z1313⟩,⟨(R u124 Z2287 124),Z5828,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6809,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z645,Z4374,Z7432,Z645⟩,⟨(R u15 Z1569 15),Z5331,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2461,Z6150,Z2461,Z2461⟩,⟨Z3493,(R Z6936 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z845 65),(R Z4553 u106 106),(R Z7620 u111 111),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R Z5489 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2703 124),(R Z6392 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3718,Z7047,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4136,Z7191,(R u68 Z172 68)⟩,⟨Z1125,Z5081,Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5718 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2909 u128 128),Z6713,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4270 u103 103),Z7303,(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5218 u87 87) u91 91),Z1358,Z1358⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6846 u94 94),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u14 Z662 14),Z4400,Z7475,(R u14 Z662 14)⟩,⟨(R u1 Z1663 1),(R Z5373 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6212,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3548,Z6964,Z3548,Z3548⟩⟩,⟨⟨Z913,(R Z4585 u106 106),Z7674,Z913⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R Z6454 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3763,Z7073,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3809,Z7109,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4646,(R Z7733 u94 94),(R u4 Z982 4)⟩,⟨Z1972,Z5565,Z1972,Z1972⟩,⟨(R u53 Z2757 53),(R Z6540 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4175,(R Z7224 u111 111),(R Z275 u78 78)⟩,⟨(R u96 Z1219 96),Z5114,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2210,(R Z5762 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z6746,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4314 u91 91),(R Z7353 u94 94),(R u4 Z548 4)⟩,⟨(R Z1469 u61 61),(R (R Z5269 u87 87) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6064 u94 94),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6895,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4490,(R Z7527 u94 94),(R u15 Z711 15)⟩,⟨Z1789,(R Z5419 u91 91),Z1789,Z1789⟩,⟨Z2607,Z6296,Z2607,Z2607⟩,⟨Z3595,Z7003,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R Z7135 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4690,(R (R Z7756 u94 94) u111 111),Z1023⟩,⟨Z2038,(R Z5664 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2809 53),(R Z6592 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4212 u87 87) u103 103),(R (R Z7254 u94 94) u111 111),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5156 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z5801,Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z6781,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4348 u91 91),Z7388,(R u68 Z589 68)⟩,⟨(R u62 Z1509 62),(R Z5303 u87 87),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u15 Z2414 15),Z6114,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3375,Z6917,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z729 15),(R Z4528 u103 103),(R Z7588 u94 94),(R u15 Z729 15)⟩,⟨(R u4 Z1836 4),(R (R Z5463 u91 91) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3686,(R Z7028 u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3934 u106 106),(R Z7164 u111 111),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z5063 u87 87) u106 106),(R Z7812 u111 111),Z1098⟩,⟨(R Z2081 u103 103),Z5692,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u64 Z2879 64),Z6660,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4237 u87 87),(R Z7287 u111 111),(R u68 Z379 68)⟩,⟨(R Z1335 u94 94),(R (R Z5193 u87 87) u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2316 u61 61),Z5843,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u124 Z3086 124),Z6820,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4380 u103 103),(R Z7447 u94 94),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1573 15),Z5335,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2468 64),Z6174,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3528,Z6941,Z3528,Z3528⟩⟩,⟨⟨Z873,(R Z4560 u106 106),Z7639,Z873⟩,⟨(R u53 Z1885 53),(R Z5495 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2709 124),(R Z6412 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3724,Z7055,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4145 u103 103),Z7196,(R u65 Z202 65)⟩,⟨Z1134,(R Z5088 u91 91),Z1134,Z1134⟩,⟨Z2147,(R Z5725 u103 103),Z2147,Z2147⟩,⟨(R u57 Z2916 57),(R Z6721 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,Z4277,Z7320,Z464⟩,⟨Z1367,(R (R Z5225 u87 87) u106 106),Z1367,Z1367⟩,⟨Z2353,Z6000,Z2353,Z2353⟩,⟨(R u64 (R u62 Z3170 62) 64),(R Z6860 u111 111),(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4408,(R Z7480 u111 111),(R u14 Z666 14)⟩,⟨(R u65 Z1700 65),(R Z5378 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6221 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R Z6972 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z917,Z4596,Z7683,Z917⟩,⟨Z1946,(R Z5538 u103 103),Z1946,Z1946⟩,⟨(R u117 Z2739 117),Z6468,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3780,Z7080,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,Z7116,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4652,(R Z7737 u94 94),(R u4 Z989 4)⟩,⟨Z1976,Z5571,Z1976,Z1976⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6548 u94 94),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z281,(R Z4189 u87 87),Z7234,Z281⟩,⟨Z1224,Z5131,Z1224,Z1224⟩,⟨Z2215,(R Z5768 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4326 u91 91) u103 103),(R Z7358 u94 94),(R u4 Z560 4)⟩,⟨(R Z1473 u61 61),(R Z5277 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3333,Z6902,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z715 15),Z4498,Z7544,(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),(R Z5425 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,Z6308,Z2623,Z2623⟩,⟨Z3637,Z7009,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R Z7142 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z4696,(R (R Z7763 u94 94) u111 111),(R u53 Z1038 53)⟩,⟨Z2056,(R Z5668 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z6610,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4217 u87 87),(R Z7262 u111 111),(R u4 Z351 4)⟩,⟨Z1294,Z5165,Z1294,Z1294⟩,⟨(R Z2266 u60 60),Z5807,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3010 57),Z6789,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4353 u91 91),Z7400,Z599⟩,⟨(R u62 (R u14 Z1519 14) 62),(R (R Z5316 u91 91) u103 103),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2418,(R Z6130 u94 94),Z2418,Z2418⟩,⟨Z3454,Z6923,Z3454,Z3454⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4534 u103 103),(R (R Z7594 u94 94) u111 111),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1851 68),(R (R Z5472 u91 91) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2692 u60 60),(R Z6364 u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3694,Z7037,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3958,(R Z7178 u94 94),(R u68 Z164 68)⟩,⟨Z1105,(R Z5069 u87 87),(R Z7827 u111 111),Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5708 u103 103) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,Z6668,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R Z4250 u87 87),Z7295,(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5201 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2321 u61 61),Z5859,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u124 Z3093 124),(R Z6826 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u14 Z654 14),Z4385,(R Z7451 u94 94),(R u14 Z654 14)⟩,⟨(R u96 Z1638 96),(R Z5353 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2474 64),Z6184,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,Z6946,Z3534,Z3534⟩⟩,⟨⟨Z892,(R Z4565 u106 106),(R Z7648 u94 94),Z892⟩,⟨(R u117 Z1914 117),(R Z5505 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z6422,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3730,Z7059,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4154,Z7200,(R u65 Z212 65)⟩,⟨Z1146,(R Z5093 u91 91),Z1146,Z1146⟩,⟨Z2157,(R Z5733 u103 103),Z2157,Z2157⟩,⟨(R u57 Z2921 57),Z6727,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4286,Z7332,(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5230 u87 87),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u14 Z2357 14),(R Z6020 u111 111),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6871 u111 111),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4469 u103 103),Z7492,(R u14 Z670 14)⟩,⟨Z1729,Z5389,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6236,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z6978,Z3575,Z3575⟩⟩,⟨⟨Z938,Z4602,(R Z7693 u94 94),Z938⟩,⟨Z1952,(R Z5544 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2743 117),(R Z6482 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3786,Z7087,Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32942 ok32942)
