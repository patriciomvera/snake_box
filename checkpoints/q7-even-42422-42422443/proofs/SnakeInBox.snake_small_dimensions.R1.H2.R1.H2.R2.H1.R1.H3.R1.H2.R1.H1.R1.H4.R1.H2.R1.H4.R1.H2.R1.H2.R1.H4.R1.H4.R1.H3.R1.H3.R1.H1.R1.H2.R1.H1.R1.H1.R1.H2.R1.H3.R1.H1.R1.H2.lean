import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154228576284) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 1135002771930923054) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551661581) (lf 15571116136) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 14765309990) (lf 17114718383) (lf 17114718383))) (node (node (lf 1384601) (lf 918836587491065914) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 8265060181606887161914) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322158224) (lf 7305586271203111387150) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2072701) (lf 127557308317776) (lf 2072701) (lf 2072701))) (node (node (lf 14026940559) (lf 112155286732828) (lf 14026940559) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 1022431474018287628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101321423) (lf 9932619796) (lf 15101321423) (lf 15101321423)) (lf 3522845)) (node (node (lf 3959676955) (lf 102265185058846) (lf 3959676955) (lf 3959676955)) (node (lf 13624729795) (lf 15235022880) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 14765211674) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145))) (node (node (node (lf 1138823) (lf 918821194462494750) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 9372062977818008420398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306960629901) (lf 6936651388628737638412) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 127555160834096) (lf 2023651) (lf 2023651))) (node (node (lf 11476885643) (lf 1117005966212005966) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 9371873843126332932172) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184308372) (lf 91268994875406) (lf 134155184308372) (lf 134155184308372)) (lf 210015244697662)) (node (node (lf 10403111059) (lf 1026933971449659420) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 15234875406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585320401054597152) (lf 90170020102166) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457325)) (node (node (lf 33537319477269) (lf 9298275992726942973982) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630151028807) (lf 1022431475763118118) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150634525732254580904) (lf 7969876233336327274528) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424613))) (node (node (node (lf 1220741) (lf 125353251864620) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 1144037459110920244) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131406606508239) (lf 7674584201973245181964) (lf 131406606508239) (lf 131406606508239)) (node (lf 2072821) (lf 7969876248729490063420) (lf 2072821) (lf 2072821))) (node (node (lf 25840603766799) (lf 1117019160351539302) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071953480082833550) (lf 125359358771296) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135254427353238) (lf 5903633724897170210836) (lf 135254427353238) (lf 135254427353238)) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 1144052852273938460) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 15234924564) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 7969885235038023893014) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 34636696838159) (lf 138546787041324) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 1022425979412856888) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 846766894060372004) (lf 1941675) (lf 1941675)) (lf 3408249))) (node (node (node (lf 598033) (lf 425989) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 1026932871938015286) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 9395748876) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306077785) (lf 8560226106682844512324) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842271574581174406) (lf 10603446300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 102266595197074) (lf 139654620758136) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711950553) (lf 738671706910261268) (lf 16711950553) (lf 16711950553)) (lf 3178773)) (node (node (lf 5973155865) (lf 9371729702649489375262) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672799) (lf 1022431474957811738) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229092) (lf 91269800181786) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260743)) (node (node (lf 999887088878043286) (lf 1144040757645852716) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14564335817) (lf 124809469542470) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 828753595062485030) (lf 7315497005) (lf 7315497005)) (lf 3473791)))) (node (node (node (node (lf 155655) (lf 1089564) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301387) (lf 7969633027961332547596) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 846773491130138672) (lf 958563) (lf 958563))) (node (node (lf 1138699) (lf 1116994970222804997) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 113262180548666) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832836805) (lf 693632412101591054) (lf 14832836805) (lf 14832836805)) (node (lf 208915598770236) (lf 127558248792168) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 11879587985) (lf 112155286749212) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 15234859020) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025097375) (lf 122060555845652) (lf 123710025097375) (lf 123710025097375)) (lf 3522847)) (node (node (lf 837756402512576650) (lf 112160789856286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953832472922519257092) (lf 1022420480512458788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498665) (lf 747685503234785312) (lf 57731273498665) (lf 57731273498665)) (lf 3391835))) (node (node (node (lf 1335435) (lf 10604290078) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 138546787041332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132620) (lf 6936669403027247153164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126035163149254834) (lf 122058139222072) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 24740957888523) (lf 1144037459715145824) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 9371972922318135263308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577716441) (lf 990895281644470286) (lf 16577716441) (lf 16577716441)) (lf 140204511772894)) (node (node (lf 1220629) (lf 1026943867054456860) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1022405086275698708) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025179345) (lf 91269531746326) (lf 123710025179345) (lf 123710025179345)) (lf 3178801)) (node (node (lf 10478020867438799962124) (lf 95661135872044) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12027736546106405347334) (lf 1022418282294476848) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 893027) (lf 114359947362336) (lf 893027) (lf 893027)) (lf 3424615))) (node (node (node (lf 188423) (lf 95666571755566) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 16643981364) (lf 3288670247) (lf 3288670247)) (node (lf 122609439694991) (lf 7674593209172499939340) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147495) (lf 118759872987196) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370651179753903570950) (lf 16912449541) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1369121227842879528) (lf 138553498501216) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 66526963769369) (lf 82473304375316) (lf 66526963769369) (lf 66526963769369)) (lf 3326217)) (node (node (lf 10671546515) (lf 837756396002181150) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 1130494776001740822) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 122060555862038) (lf 1859779) (lf 1859779)) (lf 3309887)) (node (node (lf 88521357615255) (lf 12482723884) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286981) (lf 15235219512) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 11006361636) (lf 1958059) (lf 1958059)) (lf 3187075))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594548) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1135030259721961526) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502259728) (lf 118756651761676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466033208) (lf 14765555780) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214731791) (lf 3624239132) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 1022398488668962828) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930329) (lf 91269397528596) (lf 136904298930329) (lf 136904298930329)) (lf 3293461)) (node (node (lf 14563877015) (lf 10603626526) (lf 14563877015) (lf 14563877015)) (node (lf 12685090977) (lf 1022407286104293408) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 990893083426488346) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 1318945) (lf 1144052852273938476) (lf 1318945) (lf 1318945)) (node (lf 5302231115) (lf 124809335406672) (lf 5302231115) (lf 5302231115)) (node (lf 138554371768524) (lf 101166210285606) (lf 138554371768524) (lf 138554371768524)) (lf 1105925)))) (node (node (node (node (lf 548875) (lf 136347495137287) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 123156980039726) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 5903624713299868942348) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7674728336952530599984) (lf 974899) (lf 974899))) (node (node (lf 1812062219) (lf 1026932874152804428) (lf 1812062219) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 9371972912422530613306) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564237461) (lf 6493974567954688507918) (lf 14564237461) (lf 14564237461)) (lf 1139548161054703836)) (node (node (lf 1204243) (lf 138546787041308) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 1022408384407977998) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114587295) (lf 693636810148102166) (lf 17114587295) (lf 17114587295)) (lf 3277089)) (node (node (lf 102264984453258) (lf 9371873817837565493278) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490495683) (lf 1044959919126413348) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 828750296527601696) (lf 136904835916005) (lf 136904835916005)) (lf 3539291))) (node (node (node (lf 1597603) (lf 1144001175831429150) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 12482723892) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535523106831) (lf 6936696424625011425292) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131061) (lf 122060556140600) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000833945388945089052676) (lf 1117018059967332357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 16577667223) (lf 7674728318260832927758) (lf 16577667223) (lf 16577667223)) (lf 3195139)) (node (node (lf 10182836929063844724740) (lf 15301640220) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 1022418280415428628) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890961569) (lf 7674674279463350894614) (lf 123709890961569) (lf 123709890961569)) (lf 3424565)) (node (node (lf 18144022454287) (lf 1144009971319816236) (lf 18144022454287) (lf 18144022454287)) (node (lf 15503794375) (lf 1022431476434206768) (lf 15503794375) (lf 15503794375)) (node (lf 909387) (lf 127554087092256) (lf 909387) (lf 909387)) (lf 3391851))) (node (node (node (lf 1237127) (lf 102258474123269) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1144052852273938484) (lf 3825541157) (lf 3825541157)) (node (lf 131406606491791) (lf 7674674273965792755724) (lf 131406606491791) (lf 131406606491791)) (node (lf 7986798647) (lf 13153894462) (lf 7986798647) (lf 7986798647))) (node (node (lf 113810124972175) (lf 17046741118) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 136354743648356) (lf 11879702673) (lf 11879702673)) (node (lf 1843417) (lf 999883789603913748) (lf 1843417) (lf 1843417)) (lf 3260685)) (node (node (lf 2214797335) (lf 1144001175226777630) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148527) (lf 1022425977131155478) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 6936696432321592819738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 122606352326807) (lf 1144026463994478636) (lf 122606352326807) (lf 122606352326807)) (node (lf 7047159881) (lf 15235252284) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 14765293604) (lf 1663147) (lf 1663147)) (lf 3416479))) (node (node (node (lf 1646727) (lf 126452763508790) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 1144039658134208566) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 127552744914956) (lf 123709085573321) (lf 123709085573321)) (node (lf 1121531563521933496) (lf 118760544075846) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473613) (lf 360476) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 1022407284762116108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 23220273178) (lf 828743699457835028) (lf 23220273178) (lf 23220273178)) (lf 3227927)) (node (node (lf 12416458905) (lf 918821190502891550) (lf 12416458905) (lf 12416458905)) (node (lf 12617973936) (lf 1022420480244023328) (lf 12617973936) (lf 12617973936)) (node (lf 108203214782563297027211302) (lf 990895282449776666) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178833)) (node (node (lf 87046200935750735069642768) (lf 11677368366) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 614411) (lf 124809469689944) (lf 614411) (lf 614411)) (node (lf 7449927727) (lf 8560136018197622521894) (lf 7449927727) (lf 7449927727)) (lf 8925904924)))) (node (node (node (node (lf 1138821) (lf 139647037456412) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 126455514972206) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 114361021104176) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 1026933973664432206) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 139650460008506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443482261) (lf 990879888481452046) (lf 16443482261) (lf 16443482261)) (lf 9335178535360133824700)) (node (node (lf 5570224147) (lf 12482723868) (lf 5570224147) (lf 5570224147)) (node (lf 136351858360472) (lf 1022431474152505358) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287299617) (lf 7969714098252183502870) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 15944730714125) (lf 126454441230366) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963909) (lf 1130506871703568422) (lf 13758963909) (lf 13758963909)) (node (lf 136904835899561) (lf 103364830920736) (lf 136904835899561) (lf 136904835899561)) (lf 3490145))) (node (node (node (lf 172037) (lf 8925921324) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 1035940071326974004) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300615) (lf 87970325725196) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582645) (lf 127555697705016) (lf 16980582645) (lf 16980582645))) (node (node (lf 918813498284261508) (lf 15435874309) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792729753094504590) (lf 126457662455886) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16577519767) (lf 118756785979406) (lf 16577519767) (lf 16577519767)) (lf 3514795)) (node (node (lf 30238650343447) (lf 16912449564) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064504365) (lf 1022425976996937748) (lf 33539064504365) (lf 33539064504365)) (node (lf 8302034753247350751392) (lf 936831191234363414) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522871)) (node (node (lf 34636831121423) (lf 139646432870444) (lf 34636831121423) (lf 34636831121423)) (node (lf 15503843527) (lf 1022420481854636088) (lf 15503843527) (lf 15503843527)) (node (lf 1958125) (lf 96768029491236) (lf 1958125) (lf 1958125)) (lf 3482023))) (node (node (node (lf 335879) (lf 113258623778868) (lf 335879) (lf 335879)) (node (lf 7046897705) (lf 12482723894) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 990895281510252556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 1802302) (lf 17114783975) (lf 17114783975))) (node (node (lf 113811198828687) (lf 86864371630108) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959857203) (lf 136354877866086) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 720657308400746516) (lf 15101272265) (lf 15101272265)) (lf 3211535)) (node (node (lf 3825410069) (lf 7527055295275178770462) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 15234940950) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 999889287564787738) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 122606218076303) (lf 1144037459110920236) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638012103) (lf 1022425980218163268) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 6936768496512700645414) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 1646725) (lf 442375) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 16643981366) (lf 3959808043) (lf 3959808043)) (node (lf 1008921229322191048) (lf 81373390077966) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1121530463204868280) (lf 8560262142076933308496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5436219409) (lf 927837185984806940) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1022420478901846028) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 990895282047123476) (lf 16980386013) (lf 16980386013)) (lf 3162395)) (node (node (lf 1269787) (lf 1134993975837900830) (lf 1269787) (lf 1269787)) (node (lf 103366442483872) (lf 1022435873407041568) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608413863) (lf 10335272986) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 10805829777) (lf 927837185984872494) (lf 10805829777) (lf 10805829777)) (node (lf 13893198019) (lf 1859804) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 11140579366) (lf 17114718439) (lf 17114718439)) (lf 112155286536197))))) (node (node (node (node (node (lf 155653) (lf 123151744991239) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1144009971319881774) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386436) (lf 5903597691702104670220) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 14899527718) (lf 16040714415) (lf 16040714415))) (node (node (lf 1646745) (lf 918836587625283642) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 8412634134196832010298) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229187940496) (lf 990874390923231246) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 208915598835820) (lf 14765719640) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805715085) (lf 426012) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 1022435872064864268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603743) (lf 107762072190996) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 85231410240267290920763402) (lf 9297996769550045495326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1017924579749298371) (lf 1022408385884373028) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9076870067985174806694) (lf 14899429402) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293529))) (node (node (node (lf 1204359) (lf 927828393717252126) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 102258474139700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8707854109071898132676) (lf 82472767504396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 846777889176649784) (lf 2023603) (lf 2023603))) (node (node (lf 13624369291) (lf 1135020364721520718) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 8412724216084984234060) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154915709076) (lf 7674638246268285353998) (lf 134154915709076) (lf 134154915709076)) (lf 210015244632126)) (node (node (lf 12013723795) (lf 1035941170838618140) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455803985946) (lf 16845488142) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025212121) (lf 6936723451720333836310) (lf 123710025212121) (lf 123710025212121)) (lf 3522861)) (node (node (lf 33537319477261) (lf 9372062969021915398174) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027628456416746422278) (lf 1022435873809694758) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129196200) (lf 107762877497376) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457381))) (node (node (node (lf 1351813) (lf 1089580) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 15301640244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945487) (lf 990882087370522636) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007269) (lf 107764756545596) (lf 2007269) (lf 2007269))) (node (node (lf 25840603750411) (lf 1117019159478976519) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 9371972933313251541088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135254830006422) (lf 6789077440436839301140) (lf 135254830006422) (lf 135254830006422)) (lf 3227913)) (node (node (lf 10256632915856673923078) (lf 783713199668428830) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 68723570860061) (lf 1022405086409916438) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 108861718052886) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 10551681742394114621454) (lf 139646432886828) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 103365099356196) (lf 1958115) (lf 1958115)) (lf 3424633))) (node (node (node (lf 335897) (lf 1089588) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 13690830902) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412361) (lf 107761535320076) (lf 53331750412361) (lf 53331750412361)) (node (lf 66527500640313) (lf 114362363281476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842271574514024582) (lf 1116979577059786780) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538930286629) (lf 139654889193596) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 7231862348601457147924) (lf 16711885001) (lf 16711885001)) (lf 3195157)) (node (node (lf 10268893333) (lf 86865042898974) (lf 10268893333) (lf 10268893333)) (node (lf 69823216607263) (lf 1022435873004388378) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 990888685379911706) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3342663)) (node (node (lf 999887088878043278) (lf 16643981356) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15638077641) (lf 1044959921408114758) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 7674674288259443916838) (lf 16980484325) (lf 16980484325)) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 1105948) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 9150422825756193669166) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 990869992742436876) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 990895283926171696) (lf 958547) (lf 958547))) (node (node (lf 1006739467) (lf 1116994971229945914) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 8412724206189379584058) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482329) (lf 990876589946519566) (lf 16443482329) (lf 16443482329)) (node (lf 1711436585663037500) (lf 1818844) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14027071633) (lf 113254932594716) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 1022398488803180558) (lf 66524279136297) (lf 66524279136297)) (node (lf 140202833862815) (lf 14765162516) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 86871821664394) (lf 113260301500446) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 124805576114212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 91270202834976) (lf 66527500754985) (lf 66527500754985)) (lf 3440987))) (node (node (node (lf 1597579) (lf 10603446279) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 139646432886836) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 990876589812301836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 12348538936) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 1035953267547095140) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 126457528238156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14967054487) (lf 103363622961166) (lf 14967054487) (lf 14967054487)) (lf 140204511707358)) (node (node (lf 29139004497941) (lf 1035951066443415580) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 1022407285298987028) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179297) (lf 6936768487716607623190) (lf 123710025179297) (lf 123710025179297)) (lf 3244337)) (node (node (lf 10478020865789331144716) (lf 837765192095219756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127007083520195) (lf 124806381420592) (lf 127007083520195) (lf 127007083520195)) (node (lf 893003) (lf 118757993938976) (lf 893003) (lf 893003)) (lf 3457383))) (node (node (node (lf 319495) (lf 837765197128482862) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 16912449588) (lf 3825541159) (lf 3825541159)) (node (lf 131406606491847) (lf 7674638245168773726220) (lf 131406606491847) (lf 131406606491847)) (node (lf 8121147447) (lf 14765490236) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723237347941498886) (lf 16912523388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369121227842846736) (lf 139653010145376) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1549291054346862616) (lf 5903651739295679725588) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3178765)) (node (node (lf 711652314142883974) (lf 10603560990) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570745373) (lf 1022413882503069718) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 14765178902) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 88521357615247) (lf 1135009369000722476) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028805) (lf 1130511271226540092) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 114360215797796) (lf 1859787) (lf 1859787)) (lf 3219847))) (node (node (node (lf 1187975) (lf 102263507337270) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 1144037459110920246) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632368042000) (lf 122060555780108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905775456441) (lf 127556503011396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473615) (lf 102258474057756) (lf 3288473615) (lf 3288473615)) (node (lf 64324987297813) (lf 1022399588180606988) (lf 64324987297813) (lf 64324987297813)) (node (lf 5570650139) (lf 7674638249566820237332) (lf 5570650139) (lf 5570650139)) (lf 3326229)) (node (node (lf 10805780629) (lf 1134993975837884446) (lf 10805780629) (lf 10805780629)) (node (lf 12685025441) (lf 1022408385615937568) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 999900282681229338) (lf 57731273252903) (lf 57731273252903)) (lf 3408207)) (node (node (lf 53328528793629) (lf 95661135921198) (lf 53328528793629) (lf 53328528793629)) (node (lf 630859) (lf 124809469624400) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 846767993571999782) (lf 1957999) (lf 1957999)) (lf 86870344319004)))) (node (node (node (node (lf 286739) (lf 136348502523932) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 9371954891426951331886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7969876242132420296752) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 13691297868) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443449493) (lf 720654009865863182) (lf 16443449493) (lf 16443449493)) (lf 1139548161054703804)) (node (node (lf 1543675923) (lf 139646432886812) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 1022413881966198798) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699514015) (lf 84672461881366) (lf 140202699514015) (lf 140202699514015)) (lf 3260709)) (node (node (lf 18143888236565) (lf 123155906297886) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 15235055652) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915977) (lf 101165807632416) (lf 136904835915977) (lf 136904835915977)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 95666437472300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1144016568389681204) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758551622) (lf 720652910354235404) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389566565) (lf 1044956072177893432) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017446539126980612) (lf 1117018060839911524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 9372062994310682837068) (lf 131403519221927) (lf 131403519221927)) (node (lf 16577716423) (lf 107761669537806) (lf 16577716423) (lf 16577716423)) (lf 3227907)) (node (node (lf 10182836931263069331460) (lf 1144039658134208540) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224218816401005428890) (lf 1022420479438716948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890896033) (lf 101165136543766) (lf 123709890896033) (lf 123709890896033)) (lf 3473717)) (node (node (lf 34636831121435) (lf 3624304684) (lf 34636831121435) (lf 34636831121435)) (node (lf 13893165251) (lf 124809469362224) (lf 13893165251) (lf 13893165251)) (node (lf 909355) (lf 6936723459416915230756) (lf 909355) (lf 909355)) (lf 3457387))) (node (node (node (lf 1368199) (lf 102263507337268) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 918836583665713206) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 990893082486964236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114800375) (lf 972886377069330494) (lf 17114800375) (lf 17114800375))) (node (node (lf 113811198713999) (lf 17046683655) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457376912) (lf 138553766936676) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777865) (lf 84672327663636) (lf 1777865) (lf 1777865)) (lf 3293453)) (node (node (lf 3825410071) (lf 783713200071098398) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148511) (lf 1022431474689376278) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280612) (lf 720660606935629850) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 122606352326799) (lf 1135020364117164076) (lf 122606352326799) (lf 122606352326799)) (node (lf 13490512069) (lf 16845865020) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 14899511332) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441021))) (node (node (node (lf 1187973) (lf 126452897726518) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 15435874358) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573265) (lf 7674512145478718750734) (lf 123709085573265) (lf 123709085573265)) (node (lf 1121531563521802424) (lf 14765572166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 136347495268380) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 1022408384273760268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 190221015138330) (lf 990893083023835156) (lf 190221015138330) (lf 190221015138330)) (lf 3277079)) (node (node (lf 14563942553) (lf 927828389891850270) (lf 14563942553) (lf 14563942553)) (node (lf 12617973920) (lf 1130506871300915232) (lf 12617973920) (lf 12617973920)) (node (lf 131407277777095) (lf 103364428267546) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 10625756950164884619280) (lf 1144009971319865390) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893214411) (lf 1044959922616074328) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 103365233573926) (lf 8523735119) (lf 8523735119)) (lf 9060122652)))) (node (node (node (node (lf 1204357) (lf 86870344515614) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 136351119769646) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306960629957) (lf 7674512144379207122956) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056437) (lf 118759067680816) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 13825064965) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 9372062984415078187066) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 87970459942926) (lf 16443285653) (lf 16443285653)) (lf 2089087)) (node (node (lf 10134659219) (lf 1135009369000722460) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1022435872199081998) (lf 1531963) (lf 1531963)) (node (lf 193520556769360) (lf 990879889018322966) (lf 193520556769360) (lf 193520556769360)) (lf 3309863)) (node (node (lf 33537051025429) (lf 136350046027806) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369609413) (lf 124805710331942) (lf 15369609413) (lf 15369609413)) (node (lf 1117020816129425608) (lf 122056528609312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 303109) (lf 102263507337260) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 13690830900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945543) (lf 6789140486433576091660) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712114405) (lf 122058407657532) (lf 16712114405) (lf 16712114405))) (node (node (lf 112159649513604) (lf 15436128358) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071953480082866342) (lf 136353267253326) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135254830153926) (lf 14765113358) (lf 135254830153926) (lf 135254830153926)) (lf 3547567)) (node (node (lf 30238650327059) (lf 17046683676) (lf 30238650327059) (lf 30238650327059)) (node (lf 33539064504349) (lf 1022431474555158548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714764448) (lf 122055857520662) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309881)) (node (node (lf 17044242358287) (lf 102258474139692) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486430125394151096454) (lf 1130506872911527992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 828752495550857252) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 598023) (lf 125353251864628) (lf 598023) (lf 598023)) (node (lf 11342766245) (lf 1116994970222805046) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125265038) (lf 103363488743436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089207) (lf 1818686) (lf 2089207) (lf 2089207))) (node (node (lf 6420178585566483398790) (lf 86864908501020) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 7969714097152671875092) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 5972893717) (lf 95668115193886) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705567) (lf 1022405086678351898) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 90170288537626) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 122606218043535) (lf 15301640236) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399365) (lf 15235317828) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 8560081975002093977638) (lf 7315693613) (lf 7315693613)) (lf 3383707))) (node (node (node (lf 1253521) (lf 1105974) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 16912449590) (lf 11745452195) (lf 11745452195)) (node (lf 8265082710607389065360) (lf 5682272792713718054926) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2072827) (lf 118761215164496) (lf 2072827) (lf 2072827))) (node (node (lf 9731956877) (lf 11677319196) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 1130506869958737932) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103322218701) (lf 103364025614356) (lf 139103322218701) (lf 139103322218701)) (lf 3375389)) (node (node (lf 32437673631771) (lf 1144001175226859550) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 124809335013408) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 107762474844186) (lf 135805189808295) (lf 135805189808295)) (lf 3178841)) (node (node (lf 15100813471) (lf 1008901980485500974) (lf 15100813471) (lf 15100813471)) (node (lf 13893197963) (lf 2056412) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 114360350015526) (lf 16040911055) (lf 16040911055)) (lf 112159246352412))))) (node (node (node (node (node (lf 548869) (lf 123154362794012) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8264979110216524578862) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 6493893502061884063756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144045712428351662) (lf 8560118009296671146032) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1646761) (lf 927843786745823290) (lf 1646761) (lf 1646761)) (node (lf 837765199679471754) (lf 112162668904506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 680003) (lf 82472901722126) (lf 680003) (lf 680003)) (node (lf 1711436585663037500) (lf 14899937368) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11879456909) (lf 139646432870428) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 124809469067276) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 108861583835156) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 102815008776339) (lf 8412634118803669221406) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 1022413883442593828) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 127553684439066) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 1335431) (lf 1035914784774340638) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 112155286749236) (lf 92370051022980) (lf 92370051022980)) (node (lf 8117504253868195217548) (lf 5903651734897633214476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 103366441533496) (lf 2056419) (lf 2056419))) (node (node (lf 7453250302387237781643) (lf 15033475168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 123158993305676) (lf 34637770711055) (lf 34637770711055)) (node (lf 134155184144532) (lf 96766553096206) (lf 134155184144532) (lf 134155184144532)) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 13825064988) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 1022399588717477908) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025212113) (lf 7305658333195195957270) (lf 123710025212113) (lf 123710025212113)) (lf 3457327)) (node (node (lf 33537050976269) (lf 9372080983420424912926) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 1044959919260631078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020815994978472) (lf 108862389141536) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539301))) (node (node (node (lf 1613957) (lf 136347495268357) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15435874356) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 90169349013516) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 108864268189756) (lf 2023543) (lf 2023543))) (node (node (lf 43433863667727) (lf 16644087928) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 6936651393026784149524) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 10268893331) (lf 86864908615710) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 1022407285433204758) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876195) (lf 114359276273686) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 10551816850933027127318) (lf 918836583665713196) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 7047028807) (lf 1022435875017654328) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 936838887815757860) (lf 2056431) (lf 2056431)) (lf 3449251))) (node (node (node (lf 598041) (lf 136347495333893) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 13825065014) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 108861046964236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466164312) (lf 8560262135479863541828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 1144001175226662940) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 9372081032898448162936) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711884953) (lf 990882087907393556) (lf 16711884953) (lf 16711884953)) (lf 3227925)) (node (node (lf 10805780631) (lf 837756396002246686) (lf 10805780631) (lf 10805780631)) (node (lf 11732412989545260630046) (lf 15234973722) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003056068993060733092) (lf 96767358402586) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440973)) (node (node (lf 999887088878010510) (lf 16912449580) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15638143177) (lf 15235334214) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 990893084231794726) (lf 15906676941) (lf 15906676941)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 136347495137285) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 9371783754641110941742) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849485) (lf 78074720927756) (lf 121509793849485) (lf 121509793849485)) (node (lf 958515) (lf 103365904662576) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 1135009369605242938) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 123157785346106) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832836757) (lf 84671925010446) (lf 14832836757) (lf 14832836757)) (node (lf 139104664395965) (lf 15571058792) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14027202705) (lf 126450682740764) (lf 14027202705) (lf 14027202705)) (node (lf 66524279119897) (lf 1022399588314824718) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587343) (lf 14899380244) (lf 17114587343) (lf 17114587343)) (lf 3211553)) (node (node (lf 102265185853586) (lf 9150512888952648220702) (lf 102265185853586) (lf 102265185853586)) (node (lf 11953940559313576148996) (lf 1022425978070679588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 7674638256163890004000) (lf 66527500738601) (lf 66527500738601)) (lf 3473755))) (node (node (node (lf 1335443) (lf 10604306462) (lf 1335443) (lf 1335443)) (node (lf 125355601207428) (lf 918836583665713204) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854109071898083468) (lf 84671790792716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389599349) (lf 114361557975096) (lf 8389599349) (lf 8389599349))) (node (node (lf 42334217805837) (lf 15301640197) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 136353133035596) (lf 97318524510375) (lf 97318524510375)) (node (lf 16577667271) (lf 122055320649742) (lf 16577667271) (lf 16577667271)) (lf 1148555360443678942)) (node (node (lf 83417800140907063963435012) (lf 15033171996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450858) (lf 1022408384810631188) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025113761) (lf 96767089967126) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 1302559) (lf 918829986595848236) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 1022425978875985968) (lf 13893181639) (lf 13893181639)) (node (lf 892971) (lf 14765260832) (lf 892971) (lf 892971)) (lf 3260777))) (node (node (node (lf 581639) (lf 11678031918) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 17046683700) (lf 7046766631) (lf 7046766631)) (node (lf 122609439662223) (lf 990888684440387596) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800679) (lf 14899707964) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590043142) (lf 16912449543) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1369121227708629008) (lf 9372081019704308629600) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1549304248486395928) (lf 6936669407425293664276) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3195149)) (node (node (lf 1253401) (lf 1116979577059901470) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1022418280549646358) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 14899396630) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 122606352326811) (lf 1144016568389681196) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973352521) (lf 1130517868296405052) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 122060555976740) (lf 1859755) (lf 1859755)) (lf 3375485))) (node (node (node (lf 1253511) (lf 102263641554998) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 1035953265466703926) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 14765096972) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 114362497499206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957263) (lf 112155286667292) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1022401787203895308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23220338762) (lf 990888684977258516) (lf 23220338762) (lf 23220338762)) (lf 3162391)) (node (node (lf 12416393365) (lf 1144001175226843166) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 1022413883174158368) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 101165404979226) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 53328528793625) (lf 837765192095268910) (lf 53328528793625) (lf 53328528793625)) (node (lf 647243) (lf 1044959922079203408) (lf 647243) (lf 647243)) (node (lf 8523735143) (lf 990895283255083046) (lf 8523735143) (lf 8523735143)) (lf 95666437472284)))) (node (node (node (node (lf 548883) (lf 138547391594524) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 125356003328046) (lf 1351717) (lf 1351717)) (node (lf 130306960662733) (lf 6936642381429482881036) (lf 130306960662733) (lf 130306960662733)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 10403029131) (lf 1117004865827602437) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 136351925076026) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443482309) (lf 7674566188674247294990) (lf 16443482309) (lf 16443482309)) (lf 1139548161054572732)) (node (node (lf 1812111379) (lf 918836583665713180) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 1022418280012775438) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621381278) (lf 6789122477532624715798) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309861)) (node (node (lf 18143888236557) (lf 8486529181489698734110) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1022413883576811558) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915945) (lf 846764695037116448) (lf 136904835915945) (lf 136904835915945)) (lf 3375457))) (node (node (node (lf 1089541) (lf 95666571690028) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1008918473160097844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920481182758551566) (lf 7674566187574735667212) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566517) (lf 14765457464) (lf 8389566517) (lf 8389566517))) (node (node (lf 112709673787531) (lf 1117018059967332359) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221903) (lf 123159127523406) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907031) (lf 108861181181966) (lf 14966907031) (lf 14966907031)) (lf 3260675)) (node (node (lf 83572884127876) (lf 15435874332) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126002723126591642) (lf 1130506870495608852) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 846759197478977558) (lf 123709622460577) (lf 123709622460577)) (lf 3408183)) (node (node (lf 18144022421519) (lf 112155286732844) (lf 18144022421519) (lf 18144022421519)) (node (lf 127007486173379) (lf 15235153968) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 91270471270436) (lf 614443) (lf 614443)) (lf 3539307))) (node (node (node (lf 1630343) (lf 112155286732805) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 1008908577555300406) (lf 3825606697) (lf 3825606697)) (node (lf 8191291231262545068174) (lf 101164465455116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130791) (lf 13959299134) (lf 16712130791) (lf 16712130791))) (node (node (lf 96217938911371) (lf 1135043453861691397) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (node (lf 2040025) (lf 6789122476433113088020) (lf 2040025) (lf 2040025)) (lf 3326221)) (node (node (lf 5972893719) (lf 783713200205316126) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 1022435872735952918) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 990879889286758426) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260741)) (node (node (lf 87421577519247) (lf 15033172012) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399367) (lf 124809065988158) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 1253509) (lf 442373) (lf 1253509) (lf 1253509)) (node (lf 3020251171) (lf 1117019159478976566) (lf 3020251171) (lf 3020251171)) (node (lf 123709085556937) (lf 7969660050658608447502) (lf 123709085556937) (lf 123709085556937)) (node (lf 9187586568371679461560) (lf 14899789894) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288604689) (lf 138546786959388) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1022413881831981068) (lf 34638441930791) (lf 34638441930791)) (node (lf 190221015138330) (lf 101165002326036) (lf 190221015138330) (lf 190221015138330)) (lf 3293463)) (node (node (lf 14564139161) (lf 10603642910) (lf 14564139161) (lf 14564139161)) (node (lf 12617908384) (lf 1022425977802244128) (lf 12617908384) (lf 12617908384)) (node (lf 131407277777063) (lf 120956614328346) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 10625756950164750401552) (lf 837765192095285294) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980291) (lf 15235481688) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 936839987327385638) (lf 8523735087) (lf 8523735087)) (lf 8925921308)))) (node (node (node (node (lf 1335429) (lf 86870478733342) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 138550143057966) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 990873291277369356) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 14765391920) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 13825515598) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 9372080998813587701818) (lf 26941189349415) (lf 26941189349415)) (node (lf 134155184308420) (lf 7674584203072756809742) (lf 134155184308420) (lf 134155184308420)) (lf 210015244697710)) (node (node (lf 10403094675) (lf 1144016568389681180) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 124809334865934) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556769312) (lf 87970996813846) (lf 193520556769312) (lf 193520556769312)) (lf 3375405)) (node (node (lf 33537051025421) (lf 138549069316126) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 1022424878693253158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425576) (lf 10737926176) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375461))) (node (node (node (lf 565253) (lf 112155286667269) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 13825065012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 6936714439023520940044) (lf 131405666967751) (lf 131405666967751)) (node (lf 2040053) (lf 1044938474622795836) (lf 2040053) (lf 2040053))) (node (node (lf 112159850864772) (lf 15436144742) (lf 112159850864772) (lf 112159850864772)) (node (lf 8781442908838841073806) (lf 138552290541646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122060287819926) (lf 14899331086) (lf 122060287819926) (lf 122060287819926)) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 1135043453861691420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570860085) (lf 1022435872601735188) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976446263456) (lf 10066837526) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359035)) (node (node (lf 34636696870935) (lf 112155286749228) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 124806918291512) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 990893084097576996) (lf 2056429) (lf 2056429)) (lf 3252619))) (node (node (node (lf 335877) (lf 125351036878855) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 1135009369000722486) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092016033906830) (lf 120955674804236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023655) (lf 15570108478) (lf 2023655) (lf 2023655))) (node (node (lf 7600770206283894702214) (lf 86865042718748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 990879888884105236) (lf 16711885001) (lf 16711885001)) (lf 3260687)) (node (node (lf 3825475609) (lf 9150368773764572102686) (lf 3825475609) (lf 3825475609)) (node (lf 34638307647519) (lf 1022420479841370138) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307497435301) (lf 747682204699901978) (lf 130307497435301) (lf 130307497435301)) (lf 3211591)) (node (node (lf 720663361889681550) (lf 15435874348) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564270277) (lf 1022431477910601798) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 96768163708966) (lf 8389501005) (lf 8389501005)) (lf 3408255))) (node (node (node (lf 1384593) (lf 138547391594550) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 17046683702) (lf 12550791339) (lf 12550791339)) (node (lf 941365585509941392) (lf 5903633721598635327502) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089211) (lf 14765654096) (lf 2089211) (lf 2089211))) (node (node (lf 10805715087) (lf 3624304668) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 124803965501452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 120956211675156) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 2080612379) (lf 7527109338470707314718) (lf 2080612379) (lf 2080612379)) (node (lf 4765294659) (lf 124809469231136) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 114359544709146) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 15100813465) (lf 11677384750) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 1859806) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 118758396592166) (lf 16040911023) (lf 16040911023)) (lf 113258623778844))))) (node (node (node (node (node (lf 90119) (lf 125353251864604) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 8412553062806469427246) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 7674485122781442850828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 101166881374256) (lf 974965) (lf 974965))) (node (node (lf 7379454317793767374980) (lf 1026922978548154426) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124898341) (lf 9371864826031473524794) (lf 33538124898341) (lf 33538124898341)) (node (lf 679955) (lf 6125012664882062114830) (lf 679955) (lf 679955)) (node (lf 208915598835772) (lf 127557845188696) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 14026940557) (lf 102258474139676) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813353) (lf 1044959917515800588) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202833862863) (lf 114359142055956) (lf 140202833862863) (lf 140202833862863)) (lf 3490079)) (node (node (lf 102815008776331) (lf 8486421095098641645598) (lf 102815008776331) (lf 102815008776331)) (node (lf 55530505150531) (lf 1022418281489170468) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 90170691190816) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 1204363) (lf 10603446277) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 442420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 6051225687487578062860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 936849882932035640) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 125358016593996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14967054535) (lf 101164599672846) (lf 14967054535) (lf 14967054535)) (lf 140204511772910)) (node (node (lf 801725406134829203) (lf 1135020364117164060) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11584834533905444192282) (lf 1022401787740766228) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025212065) (lf 7674593214670058078230) (lf 123710025212065) (lf 123710025212065)) (lf 3522863)) (node (node (lf 10478020867438799962132) (lf 95661001654316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027736542807803314182) (lf 15235072038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 7969930276531855818784) (lf 909421) (lf 909421)) (lf 3359079))) (node (node (node (lf 122887) (lf 138547391594540) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 1144040757645852724) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 6936723446222775697420) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523817079) (lf 114361826410556) (lf 8523817079) (lf 8523817079))) (node (node (lf 81604190059559036492267526) (lf 16644104312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 136354475212896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 7969669061156398088212) (lf 66526963769417) (lf 66526963769417)) (lf 3293449)) (node (node (lf 10671562903) (lf 86865042833438) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 1022408384944848918) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 118757322850326) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 10551816850933027127310) (lf 927843783054671916) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5436416069) (lf 1044959920468590648) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 1044925280483262500) (lf 1958091) (lf 1958091)) (lf 3506553))) (node (node (node (lf 598057) (lf 136347495333895) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 15033172022) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 114358605185036) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164280) (lf 122060556238916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973581) (lf 3490021404) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1022395190134030348) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 90169885884436) (lf 136904298930377) (lf 136904298930377)) (lf 3277077)) (node (node (lf 12416393367) (lf 918821190502875166) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 16845586458) (lf 12685090993) (lf 12685090993)) (node (lf 9003074083391570215076) (lf 828746997992718362) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 999886538786652302) (lf 17046683692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443769540) (lf 1022435876628267088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484301) (lf 8560118003799113007142) (lf 16980484301) (lf 16980484301)) (lf 8925708295)))) (node (node (node (node (lf 286731) (lf 136348368306204) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 112161863598126) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 5682263784414951669772) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 11811668016) (lf 974931) (lf 974931))) (node (node (lf 2885787659) (lf 1135009369739460666) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 9371954898024021098554) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 6125039686479826386958) (lf 16443449541) (lf 16443449541)) (node (lf 139104127525053) (lf 15571075176) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7674638256168252850316) (lf 442396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 1022407284896333838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14966972575) (lf 127553281785876) (lf 14966972575) (lf 14966972575)) (lf 3244321)) (node (node (lf 102265185853578) (lf 9298086841542593069086) (lf 102265185853578) (lf 102265185853578)) (node (lf 11953940561512800755716) (lf 1022435873675477028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751456828358694338600) (lf 96767761055776) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139))) (node (node (node (lf 1597587) (lf 1134993976576671774) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1026922976333217844) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 118759604551736) (lf 8121131109) (lf 8121131109))) (node (node (lf 80999653353768227677749252) (lf 15301910628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 138552156323916) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564253847) (lf 9529966606) (lf 14564253847) (lf 14564253847)) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 1117015860944044060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486450842) (lf 1022413882368851988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890961617) (lf 6936804516513626652694) (lf 123709890961617) (lf 123709890961617)) (lf 3375413)) (node (node (lf 18144022454295) (lf 11677319212) (lf 18144022454295) (lf 18144022454295)) (node (lf 127007486189767) (lf 936845486160740400) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 14899478560) (lf 909411) (lf 909411)) (lf 3359083))) (node (node (node (lf 1171591) (lf 8925921332) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 1144050653250650164) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 96766418878476) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800631) (lf 127555966140476) (lf 8523800631) (lf 8523800631))) (node (node (lf 87420906365067) (lf 17046683653) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702697) (lf 9371981942711529554020) (lf 11879702697) (lf 11879702697)) (node (lf 12691900407449987383320) (lf 990876590349172756) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244301)) (node (node (lf 1677910037) (lf 1134993975837818910) (lf 1677910037) (lf 1677910037)) (node (lf 16912982202) (lf 1130506870629826582) (lf 16912982202) (lf 16912982202)) (node (lf 57731139018789) (lf 127553416003606) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 88521357582479) (lf 13690830892) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047094345) (lf 1130522266342981692) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1044956070835716132) (lf 2056395) (lf 2056395)) (lf 3391869))) (node (node (node (lf 1384583) (lf 113258623778870) (lf 1384583) (lf 1384583)) (node (lf 8560118009301034123428) (lf 15301640246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858316945) (lf 14899314700) (lf 114912858316945) (lf 114912858316945)) (node (lf 1121531563521933528) (lf 990910678565584966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731789) (lf 113254932512796) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1022405085738827788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23220338714) (lf 96766955749396) (lf 23220338714) (lf 23220338714)) (lf 3211543)) (node (node (lf 14563877013) (lf 837756396002263070) (lf 14563877013) (lf 14563877013)) (node (lf 103366442483872) (lf 1022418281220735008) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798886) (lf 846761396502233114) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490127)) (node (node (lf 10625473221738958618640) (lf 918829986595897390) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 614467) (lf 15235416144) (lf 614467) (lf 614467)) (node (lf 7449927759) (lf 999902482509824038) (lf 7449927759) (lf 7449927759)) (lf 95666571690012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 9371972905825460846638) (lf 29139809902627) (lf 29139809902627)) (node (lf 121510062301325) (lf 666609714825691148) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 108863462883376) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11476770955) (lf 1135019265344110668) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 138550948364346) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832672917) (lf 7969714093854136991758) (lf 14832672917) (lf 14832672917)) (lf 1139548160517701820)) (node (node (lf 1812127763) (lf 1026922976333217820) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1022425976594284558) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 720658407912374294) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 33537319477275) (lf 125354929586206) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369543875) (lf 1022418281623388198) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 990895282852429856) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 106501) (lf 8925904940) (lf 106501) (lf 106501)) (node (lf 88859811084653856798556166) (lf 1026932871938015284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920480632667160590) (lf 990879888347234316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852564533) (lf 14899675192) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174300680324) (lf 1135032459349426276) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 125358150811726) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577716375) (lf 114358739402766) (lf 16577716375) (lf 16577716375)) (lf 3416479)) (node (node (lf 1237015) (lf 16643981340) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 124804502372372) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 103364159832086) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567)) (node (node (lf 34636831121431) (lf 426028) (lf 34636831121431) (lf 34636831121431)) (node (lf 15503777987) (lf 16845766704) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164704931299370) (lf 7674638258362913259556) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3285391))) (node (node (node (lf 204807) (lf 112159112134708) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 1026922976333217846) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 846753699920838668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040055) (lf 14496235582) (lf 2040055) (lf 2040055))) (node (node (lf 113811198697611) (lf 1135043454465704056) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 9372081021903331885156) (lf 3691421747) (lf 3691421747)) (node (lf 1777817) (lf 6936696429023057936404) (lf 1777817) (lf 1777817)) (lf 3162383)) (node (node (lf 2214797333) (lf 6862972508620426952734) (lf 2214797333) (lf 2214797333)) (node (lf 34638576082975) (lf 1044959918186889238) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307766132933) (lf 87971265249306) (lf 130307766132933) (lf 130307766132933)) (lf 3293509)) (node (node (lf 122606218076311) (lf 1135030259721961516) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564270279) (lf 1859646) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 6789194543922755797030) (lf 8389501029) (lf 8389501029)) (lf 3506557))) (node (node (node (lf 1384581) (lf 1089590) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 1144040757645852726) (lf 3959791659) (lf 3959791659)) (node (lf 123709085556881) (lf 990873291411587086) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531562716496056) (lf 127556637229126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5436088337) (lf 139646432804892) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1022418279878557708) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305037) (lf 846758097967349780) (lf 15101305037) (lf 15101305037)) (lf 3326231)) (node (node (lf 7969822190145161576596) (lf 1116979577059983390) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 1022431475360464928) (lf 12349472928) (lf 12349472928)) (node (lf 135805324288167) (lf 122056125956122) (lf 135805324288167) (lf 135805324288167)) (lf 3260753)) (node (node (lf 10805829785) (lf 918829986595913774) (lf 10805829785) (lf 10805829785)) (node (lf 13758980235) (lf 15235530972) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 120957419634726) (lf 7449731119) (lf 7449731119)) (lf 102263507337244)))) (node (node (node (node (lf 1597573) (lf 837756401035460638) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 139649654702126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 81373255860236) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 14899609648) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 13825531982) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 113263388508236) (lf 34637904994343) (lf 34637904994343)) (node (lf 120960776175764) (lf 90169483231246) (lf 120960776175764) (lf 120960776175764)) (lf 1720444884563640382)) (node (node (lf 12013707411) (lf 13690830876) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051498) (lf 1044959917650018318) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 193520556703776) (lf 6936714444521079078934) (lf 193520556703776) (lf 193520556703776)) (lf 3440941)) (node (node (lf 18143888187405) (lf 139648580960286) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1022425978204897318) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 7674728328156437577760) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391845))) (node (node (node (lf 1155205) (lf 112159112134700) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 15033172020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 7231862344203410636812) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549861) (lf 12616974396) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1117019159478976517) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 139651802185806) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135254830153878) (lf 127552879132686) (lf 135254830153878) (lf 135254830153878)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 1144050653250650140) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33539064438813) (lf 1044959918052671508) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013430876934635680) (lf 107762206408726) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391803)) (node (node (lf 34636696870927) (lf 442412) (lf 34636696870927) (lf 34636696870927)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 101166076067876) (lf 1941707) (lf 1941707)) (lf 3375481))) (node (node (node (lf 335889) (lf 126452763508788) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 1144016568389681206) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 122055186432012) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 837756396002066460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 87970862596116) (lf 16711884953) (lf 16711884953)) (lf 3326223)) (node (node (lf 5972959257) (lf 9297942726354516951070) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 1130506870898262042) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 999890387076431898) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227975)) (node (node (lf 8191075032088930599054) (lf 1135033558256893996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15638012101) (lf 1022435875957178438) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 6936804525309719674918) (lf 8389500973) (lf 8389500973)) (lf 3441023))) (node (node (node (lf 1646737) (lf 918836583665713157) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 1144050653250650166) (lf 11745452171) (lf 11745452171)) (node (lf 1008921229322190992) (lf 675618013592076302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056379) (lf 14899871824) (lf 2056379) (lf 2056379))) (node (node (lf 11879456911) (lf 102258474123292) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1022425976460066828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295948) (lf 122055723302932) (lf 138553499295948) (lf 138553499295948)) (lf 3490077)) (node (node (lf 3959660571) (lf 7600896314765679738910) (lf 3959660571) (lf 3959660571)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 118757591285786) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 15100813457) (lf 1116988373153005614) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 2056414) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 122060555993126) (lf 17114718415) (lf 17114718415)) (lf 113258757996572))))))
set_option maxRecDepth 524288 in
private def p28501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2e38781f49e0b044c09f47bb82d2052a366cf050d991cde3e287368c2f1f143dd86169f931ef43bf4fc78e161b5e3e486d69f8b1dfc7e1c7bd0e1d3f0632685ed08ae0e7c35287a90ad93efe3d587429f7b1f2c3664fbb82e63ee608480869f6f0f843374fb58216021a7d9c5ed0c9a3df27d8c4e50ce51cd675e87349f5f133c362c0690d8a1e027d5cfab0d853eb63bf8fab8f7a1dd27d4c101010d1d1e0ba8086831f135425f418d831e009c0c644f586461d1c27a4fa783d6147a7d2c2df05ba0fd2770c67d1dc11d1e3a3874d0f213e8e33e86590bf21a9a3cac3551ec11e1e3ca87869e2319ec7884fa18b8216f42dc8f7b9ef61a9a7cfc79b0edd3e763a687468f571ee43d54f1786aa3c5a7cdc7d90e7a3e6634f8f978c220c7a7caceaf0f993e4e0c084f09f2319342f6869c9e6f1e6479b4f8f83b2026c0c54f8d8bc202b455c4f8b87e6108a7c4c3df010d1be63e486f89f0f1c447c2c6c500d13e0e13385a29f03031465e473b8f261cea7bfc4d1097d1af635e871c9efb3ddc34e4f7b8c460cb27bcc4f91d151ece3d985b68d6f1adc3e74f778fb21f7435e86b70f9a1e2478ccf190b561a22797c3eb0bba3cba7bac67f04fa0cc219ac67f04fa1804356862306693dce3cc87d70f1e3cda7b8c0d908b13dbe1cd84229e8b1e647a28f369edb187c2504f458f0e1a7435e86071e893dae3ed87869e6f13c427785b11e6d3da60f58dae9ecf01fc04182009ecb17cc35146998cfe1a627b1c0c519593d8632786a08f331f643ee86bd0d6e1f343c48f608d731ae43cc4f6189e213bc2d5860b0d053d7e090818a9ebb190425046ab8cfe1aaa794c5df1e513d6e33f83349eb30b7c3144f578bea193c1af869e9bef08cc6fb4f5587f60fe40194f538d061c9c7a8c64d0bda1a7a2b8c5430ae13d3e2a385fb077219742c14c5f98be069471d4f4d84c2096c2b04f4b8a8e152c11e4f499d3a1a723d7c6bd0f5e16da7a3c5050a791e3e35c878e9e8b1f343414f438bba3d0679e86831e7f1f3435e87870fb23b5a79ec3ed0be6181c305869d08fe13b279dc7d10f110fd61fb83f5006511fe23f87889e7300bc0c54ea187da3a823d4c7a90fbd3cde307869c9e6b15242a580328ecf1ee43b34f3389f6179c34b4f318c661a0a797c7dd0d6e1e243ec86bd0f9a1a0c30584ec9e5b17942e94f2b8a8a18fc2f185609e531a24793c7cd1e4b1af43ec869c9e473674680819f18c13c8610782429e3f036478ec27d057d1c9e78687d88d771aec39347a98f8a1ea278dc279054d1ec63d885b69e3313b430586869e2f0b6c18f4f1584f23c4e16d83269e2313e432086909e1f1e1c786c7db0f991c963dc87249e1708ec2fe823e9e13014c11d85fd1dcd1b163db86c48aeb0dfc1dd42b380a615d4159823c844f010c12d82269e0f1b8c782c7cb0e193c0e07781ee9e03047c314405d80be017404680ae9dff0f5421e847c9dfb188c25d4efb808205b40434227840e089a77cc05304be021a77bc11d02693bd612a830e9de704740b681349de312cc3144eef87aa10ec2404eed80aa0f640434eeb8632164411440b7807e02da774c36d1c1d3b9e12d8053040e08fa003c05304ba0902000c011000e000403483a30d7e1d6e3e4875a9dcb19f43298ee09dc711d4043468b8e7a1d1435e86b90f9a1e3c27784f10c1616ac3454ee18c021a9a76fc357018a071a349c67b0bc618fc3494edd862a0c5c0434edb8c9e0d843524ed387c6021a766c35b1d323b4a763c71f0eca3a9c2da84069d6f180c22e4eaf8fb61cf274ccebf0d3d1e563ed879488ff1adc3ee447988f201fc23f4ab988c20fa42024a19876600ca45ec4610a3d167649a8add14321af43e6859d02f205fc549867f13ba2ae456d8641069a1a4c2e083308b3b2b7449a88bd15263b3449a8a190d7a1f344ee827715722b6c2ce8ad90c8e1cfc74c8a728e7f1cfc3a286b70d721f743c7869d0b6213c2753c5e11d6d22f656e893514321af43e68ea715ba190445e4ea98a8218dc2ed8eae917b3aa43c486b70fba22f4758c67f069a3ac4349459d8c7224d40bf8ea90f1e1ae43a28ecd0b3a0c841aa8a729d5319ec27883eb1d522aaa50cc7d90f0e3b1c34e85b1143213c40bf8a928abf15142af4699865e0cc430f85c10d313b6637887bd0db53b5e2f983ed0d3a183c2764ed582fa3a92769c35b02f60cfc13b83229da306041934ecf9d2a1e5234ac67b0d293b3619f89dc9d9715141cd85669d9318d42ef83470d093b1e3278a729d8b1a8435186070b4e1a1275dcebb0d7a1f3434386070c1a3b0e3508ec186423afe3ee8ebd8fa21cfa75dc73d0fb23ae619086110d413ade05682969d6b0b6418f4eb38cf61a4a758c5c106593abe10e85548a37118428d4ead8f0e1e2435e86b70f9a1f7434185a70d39286633f869d117a16c42fa84f1143205e413e83349d4f3a9c56d4eab8bce19ec27e86969d53179c27e86909d4f2ae44ee4ea587d613c2751c6a10fba1adc3c483eb0bc23a7c750c61309d93a7e2fa82730d3e3a762db87dd0f631f443d84e9b8cfa1aaa74cc2db06493a5e16e823e9d2b1f6c3ec4ab98bbe1a241a58934917b29cc32782dd117a1a8434e836106be17ac2f9899914322ae413e80d905860afc12e823e9d271ae43f14e91815a06a22cec2db14e5166e2cd80850b39) (ReplayFast.packedGroup 6 0x118473e504f92ea27f453280c50b4601f413380e1196e118453185e51d95413664d81b71909412e0f48376a093098c11650478cb64102822c6390ce1410e135859ea08316e4353503f87da13b281ec123029540ee32d850309b61ab425d90070bfe0eec017814aa05304840a547c3a01629e44fe897514fa0d8c53990130fc240a42ea87c314f618b47a95029a01629e44fe897514fa0d8c53990130fba3cec8148a7b207a40fc81d8a6ea07f161c72e503d8b3640ee31f90358d2213f4819c90f1daa298a814d00b14f227f44ba8a7d06c629cc3169035205229bc8198a632073190c81bc39b0abd0b36360871b05990a762b7829d1c4140d653c862d06c629cc2cd85a304ce190c2b3839b14c640ce2ee8f52a063177c4df4ff98c76167a7eec34114b13dee13c83269e2b098c1124f0584d6168a775c1b51b5d39c63298dfd8bfe1ab2614c0ff01c11f6e53e83631cb51f4613987848f9705f448744558b8e11523e4cdfd0ad639c23e2ce370cc63a123e1ca730be2150c2ea85e714c626fc13987bd87d61e123dcc34d121e296476689be8f6f18dc7fc47b584ca3baa04fc04f013d1ece33e8f7a8edf150c3b747ad834230a23d3c0491e091e862a18fdc8f3f0d4478a45518a821542096c039025915b62a1856c844300ec110421f8076087a1c5c03d07150e2601e8388871b00f41c640b3806e02ca057c037015d02c601b80b0828301240a0413f809204fa0a1c049028504f6024813c826300e409840c7808e031a065c0470195032602380c8819b011c0664237809608da11ac04b046904ce01c8132871f00f41c742238076088a097c039025d0e9602683a4874f01341d343a3809a0e8a1d4c04d075115be2a1856e8dfb1f4437e479b8fa21e7a3c9c7db0f4d1c0e3ed8702802f1edc00b47558f6e1d5238cc7b70e311c4e3db87128da31edc36847618f6e1eb236ec7b70db91d7e3db87608d671ef435947538f7a1d4a38bc7bd0e2d1bc63de86f08dcb1ef4372474d8f7a1d7a39cc74d0e711c8e3a687228e131d3438447018e9a1c023b4c79b0ed11c1e3cd87068dff1e6c37f47858f721eca3bcc7c50f851cc63e287308eb31f143d0474b8e961d623b1c74b0f091d463a587788e931d2c3b1472d8f261d2238dc7930e591c563c9871a8d931e4c38a46b18f961ac2363c7cb0ea11abe3e486ae8b6f1ed42db40698d9201a2360c6c700d11afe36080688d6b1afc03440178d6a005a359c6b3002d1ac635880168f130d6c0c083210c2a0c8c2da86110b661a7c3ee87d10f1213ca2a9c5410aa515562a08554870301541c05019809e40623ddc0510f751aae30086aa9e43014c79042b384ba0aca784c25b1e113c2e0298f0aa05f041405b4f4d8a8a3d322bac0550ae93c7e3018f1e9e6719ec7994ef380823bca77bc0411ded409604a80b68477014c11d423d80a608f211fc053047d090e0298242877701541dd46a98cfa1aa2353c67d0d4d1ab633e86ac8483014c1204e9780a63a5a05dc03f0175084e2a58212870715241c14135808204d206fc04f01bd038e02780e28b07151c2c140e1809e038206dc04f01b5037602780dc817300fc05c40bd807e02f20a5c051029515862a285608acb15142b245818a8e16022bfc5470afd15f62a3857c844b010c112422d808608b2114c043045108ae021822a873b01141ce432d8cfe0cb2197c67f065d0cc633f8330866719fc19945638a8a158a2b3c5450acd1a5e33d86968d2319ec3484025808600927a5c0531e9516f62de85b920490a361468289188940b613989be8fb31f643ed87cd205726fc7648a26a053175c3198f52a04f19f4812c6530d4d1abe3578016a04707ac487409f81b6027404f85d28f9f1f443e78684a043388470d86631c0d407e31481271d2540766cc8e470a323922749c5cd1d253f4e0ad803d1fa53a4e2e580a51e691dbe2f6856e8d4b17cc21a86a51d261dba1c0c43907020eea80dc61d0c4219ba80cc09f01b9405e0278053057940562ed821d0525404e2f8864d0d4940461f4846108693ec631e8fb09d1332bc1508df89ccf3a246e6854f1ccd403e6b28195189d403667a81931ad9402e32b863d2013135433950078cae12fa7efc39d0cf318f47ef46778cee186433c50058a7e13a627384e8a007064c0cf8c2aa00318f4314402580de00941144d1b8a7e073429b4c999aaa346c0dd8c989fff0084011818a9ffb18f4271866e9ff720e4419835110751cf62a185f10ca208cc2b746bd8d7a1cf27fcc5410f3a1cbc2a982ed0b0a0c143384ff78c66175c34247218f721c827facdc319f60b9c7124ff383322d6a6f0c2331bc13ad613c8eb49fe3337c0cc8c389f37337c61c81991aad3c3610e8db89aa31a147868f9a8edb1ee43b64c31985230c40cc8d509853064c0cf8c289fdf08bc15d4e999e2e0d5474c4fed85c218a27f5c27906a20c7a3d1c2ed0f461ee4399471f8f421f1438f4fe98e4a1d0a7f3c5010a793f961238ba49fc7135425d4fe18f721e8a7efc4e109453f762f6856c8eef07cc3bb87b70e211b0e3de86c300d13eae7d580689fb71e843e287d29fb3059c0434fb99f763ee43394fd78ef61bb63e486ec89d313a40434fb982e23ee27eac1f11f873f0c3784fd39f9a04bc7e8c77d0dc71f2c3714fcf93720cf44e64fcd8792133a3bfc77f0f7a)) (q (ReplayFast.packedGroup 6 0x29cc4ba909b0a1a29f48378f90a137299428a909914f218b4533829d010a01fc539887712ea196c84887c3060a419a848c4d3010a020c03f859b1dda0f7c3219090a1330a7484bc877211f195c26e8085010601fc31e8ffd1dda0f7c84844e78cae139c042808300fe3ff477683df0982423c33c509584fa0b0a849c09b01b5424625184c1211f046c0a5508da06219ba845cf2f14c611b427b8536a1130484808c16702951f66239853c8f73195c8038167029612ec38dc02f07750a7638d829d12ea1f643dc8a7d1ce325d482c865b20211f664ba871b053a39c43ec8a7ca0a7298c5338a6508f2118473f4e718cae25d47389011a0d629944fe9053018a01ec0708cbc8e370a744ba90110e3629cc1828a790c9214042818a6514fa3e443ef87dd0ef23cec8328f6f14dd1c6e808829d0e3625d2840c1ff1db91c6e53985010a06195c26d8a6514fa3e443ee8f3b1ede1c6c818c26d0b3d404614e8975202229f43ec87b994e63e443ee86b70fbe1de432685ed060a29e48328a6f0f7218b48319030a0cb18bc2c386668fb3195c5398f910fba3af418a87d914f618e481a8693210140ae13685a2a02325d4286902b14f6190482b8a6314e629942f7865b14ce3b844fe80c5208e404483286fd0ed5419e1f68ee113fa031483386490bde1e343c5876d0ef24044818d0310ccd40ae2868a6507da40ac3e68f6b20cd421e270871b8c7a19ba13dc2bf058209ec11f46c18e361b02842c16d0269420e13e832ca07740ec278508189aa167c337507f843a1eda071c09b01c540de2f29036a0fb15141cd84a320f73c0409a50779b6236ac3318d92a0d336bc6a681b71cb54156360871b05951f163e28e8ea06b0cdc1a69034a0773c3c3425031a0aa298a3c3c90f03d605f43c34f8182822ffe37686b4853b25d4539829d010201ec1648a790b461f0c53e8f910fba3cec81847b994f6178c31f87b88f8725d43e1906b20b227f40708f8114c91f0e32d850d1dc22994539897513fa090407080c51942329c3e18cbe8593195c04084df0cee3fe4339429d853a40ec164900b20d629f4539897517fe2ff47c890510fba3cec82e8a7b1ede299430187dd1d7a3cbc53183f30bca174c13e9069206b1e2452c4f6f9ede40d453d4f6f9e86298c43cc4f707361344321849c8f0711b41f985e509ee3dba1d0c5e70d210b26539907b14fa40ec14e8975201629e42808a651f221f7435b8f3b0fbe1de43f087ab1fc2193428b829b10f621d443c887720e241dc53d862d1e86298c26890550f421dbc33386650742092c0b084cb0f061e0439d87150e363e14187823501ca3b241028087059236e41339020a0f7140c81d50798136037283bc4d11e2213e43209035093a17545379075870a18bc2c38550a0e7138433b507185a20b3c043503b853a29cc4ba903b201641448358a7d1f221f7479d903520de29ea81ac6430bc640d2837c7cb0f3141b61cf87a0a0d7180474d4e9183d63a423c3c4ef0f0e1472834c27d1fbb3f744df503ba07625d4539850d14fa3e443ee8f3b201629e4818d03114f640ce3ed9032a0cf1f2c27850318fba1adc31690310d051ee63dc8eb2a0cb415c5318eb3121e0cdc0f5817d035202b44df503ba0761452831c5dd0d0541562c2858714de40e62f29038a0770a74809c65b1dc11f6e2f3864120a91666787868687ef09e481d429d853a27f453989750b320fdc2368a63202641643ed5061869a1a4a82fca7b20bb178c788505194f229cc537859b0b0e3a3a816cf0f0d05404e2f885430a0e29f41b190130fc23cbc53d83eb1e2217548168784a0770d0c3428f9506450fde2cc829d08be27f4539897514ca03141fb8a7d2046140c65e5023820203822ccc599053a117c4fe8a7312ea299c811903b20b2414282dc5e71d6541662ff8e9aa077117c81d89fca0af179c82ac4fd0d21413e0858200a077299c4ba850d20a1408e53c89fd14e61204532807d0202031412085a3194e328465f8cbd0f87198c2b58cb9094e32d22ccc29d08be27f4539854310f621dc4ba87c3207629f41b1864d07ee299423980871cb611b453185290cee16641f58a6f0bb23a7c4df47c3853a29cc4ba87c3204639c44fe897514fa0d8c80987e30d72299c22f904ea04725d414e87c314ce117c4fe8a732046414653e836320261f8c35c904f9f4e243a811c29d0882409a3e1ca6713fa1204532810b020203148118c9a8d4b0fac27643f786c6193406283ed0d490a763e1865b13fa29cc4ba900b14f2414c286850314ca299c14e80c514f6413c537859b0b0e3a0465f846101c2038c07d8a6307ee179c27e8428a09f1f0c32d90530a060a7453d863f0bc61514533850d14ca402c33e904f0abe15d482890550c51413e31f850314ce1434827505393fa25d435685ff14ca031465e80e101c603f4013809b1b5e052c6c181af1a990a768058a790c5a29cc32487c313fa17c42a1897520a629bc2cd85d70b0e3a3c2868a65018a0fb465f868301c21f5407f87ab053a1e12829c7c320a6299c32d89fd12ea1ab473f85b90b8e17fc53280c508c232f453180e101f60e6c21350538c8629cc4fe85f1201629e43168a670f8614345328975018a414c2a2865b0cfa18a4827855f0aea414482ad03d0981414e2ea85e50d06298c3ea876d202141461cd848914c6) (ReplayFast.packedGroup 6 0x1f4c3d587370ef215c41808669073e04dc26284c0a08f415c27f4f879f0e07ba790c37f0945378631690628ee70b5c51846af87da03142fb8434838713fc1fe829d03860634357833720ae1dcc0be8de115922a3434583531b2137863b9817d066e35e41ae8353152e02cc54a4d9185b60c826c4c68b06411abe27f81c3031a0a743b9817d1ae60a7480986af1acf0d741a98a088ee724641a981811af11abe3578ac906862a32357c17d03d61dcc50e86af0a1a2af23b9c1eb02fa0d0c50487718d5e143454446af87da031427881c70e121e4210cc21914960cec54b421986920d0c51841c387fa0a747d18f21066e415c82381c30c32187c3218ee10d4e166c2e48f5b02f242946c482191ace0d740598a1c843324d449888fb0b0e0d7472e41c3866e3e8c1fe829d214205f48528d891ace0d740599013143902ce0f5817d0c5a1a1c3e987cd0fae1cc43818f6b0dfe1ae427784f1034e06a47d3851d0c2a121c24283ed07e200e41e680f30992119c3ba87710ee61b9436b8fbd0262032c059830903860bb402482190d5d362656489d50c5a177c34287cd1ed613c41f6850d1569359e0be8fa3053a07ac8548a4b061236241958d5306d2359a6c4cfa3053a37846c8901315b628741198d89215b097c1204de18cfa0a741b4836b177a42ac6f086010ba60afc1f980fd2031378656d8a1d04823782855c07d01020802854c64b066e18b46ce868706d21f543e687d71c561eac3818f6b0d720c240e284f10a3a291417c85b10cc615ba852cadf1492278c31a85df0d0a1f347b584f107da143455d50a1920624e449b893511e20b5c31883090c963b243e987310ef20bb48328667042a24c42c28560a0af3e8c33e86530c7a1a9c2e1900b09aa0c5c18a84750cde41f41ec859e9e43415c790509f8c32187c353909d8b920cb2790d0a7053a3c841ae8a1111f6286c50e89f103d60d241848d9921363892790d0a71f460a7484e90a5065a3c8484f81eb2141427e5648ac5142228fc1a4909ea13b0a7449a88fb213a08cc0f48df9000e0dd2853c60104fa1eca850d0a1213942962e490a38cb61a9a850ce3f13cb42841a4834513c94286525834b136d427e1198deaa13b0a744818937061238ac6ce909b82e241be100807d0631415e7d1867d0ca618f435385c90b8617fc198832d05be402c26a818b1de611d4251802b07a60eea829c07f073940de78784f0a06b01ec2414fab82f60c827bcc16502953cc630185d294b31514314487b9f56119a2d5c6470b551f2e2eb8f30856f025c05b429d856e1f2c14e8f7914f50a7614e82b70f9621ec53289758cba0ee426884ba90f71f2c14e82b70f8e29f47a18a6309ee3a2a27dc65509f51f2e14e82b70f8e29f44ba8a590c7a29e43e5887a94b325d414e82b70f8e29f452c8a790c8e1f2c53d890f02fa1cfc81a8e4d137e0d145134a5992ea0a7415b8a590f8e29f453290530be6415c53d906f1e821a742eb864714de29e47b4c591206d3c9e2c8866e8f8f19642fc86ac856f0adc3e3887b8c8229ea3e3c9751ed20adc31e8a790a1a1f2c53e47878b0a15f215bcf690a020ada2d5c62d1d5a13b42d585b11e4e1a0a15bca67053a3da42fd854710f621dc4ba8fa314fa0ee432e857d0b06161452c8a790f9629ec33d90570c52298c1f582b7098213143e3860b0f0d0ade130820f047619ec0918f550296020c03d85a50906178c22b82b70ba51f1e32386650f821efc3e38f3b1d2a1ae427886a1036614723e5c6470c5a3ab43e58f3694b30a7432e83b912ea425c26a900b0cfe130452c81670302052c0908b66a13300a417050978caa151c1dc900b09aa11d2748c17d1d2113ee2c884faa1231e3c27744fb8afa16042dc85fd1e9a13ec11d506d8e4e1a12828c5fd0af93dbe31c86550b22178c8228561062a082e105822489f7081c2b043a189f60e827b4cf6914ca25d42818a7d0be641b453c86470d3a1f843ee8f3b1ede29bc31790910c82414453d50919ede29bc7f0908b14f6134478884f9093a17541c289bf0aaa0874513506d9ed2140c53e829d0cba299426d90910cde164c83650918c7218ec53d908b14dd41b67b484db14ca140c53e829d0cba151c33786730b2229bc836908b8bae3d02836ca7b0cf641b41db8a72a0eb06bc69e506d8cf60a7432e854708e9417e1ce849c9b4b36a46d2843119353da67b48514a0a31adc34185d70c8629ba819c26104753da67d1829c9ce31f5c3414a73a0ae0e7425184d982da41ea23ac6290982048c808429da0da29947b48475053a29cc738903309b229f48288f912116417a836c97508ea42648288f6914e639c453e8f9108fe3dba833c3490d0940ce32b84dd075a12ea7b4c97514ce11d414e808300fe243c1008f688f870e243a580688cc3178c31f869089cf0f5c1ec866e88eb11d453d829d14e621dc330850309b229f47c887e11fc2417453786411e2213e427385d5093a41d453c466188ea29ec53989750cc2143453e8f910fba3cec8194661853a11d453d8a7314ca425c53c8a67010a01fc43b89750a2a196c269864120ae424453184790f8611841828e811cf619848334475a1360a74539887712ea140428184d914ca29f43268f911e861f843ee8a630f563cec23a8f6f14de139c1cc8a790b36161c83683e68f2719943c987bea137))) (q (q (ReplayFast.packedGroup 6 0x6b414e84fd1da21e443808acb13ce2ac449d8e91068a293223ac657212e1354805866f08ea0f64818503d87ca16927b1c21d0c6e154a768c3611ec13ad63ee8ebd1da11e1e1b186a0816706b4059461186b61a8c35085b30c220c9a3b8c33d1d69070e7b181ad03863e843b8850d0d0243043c347718f223e743b8835305b606043cf8ed104ee404c4d74771835a070c27c81ad03863e84546865b1dc228241ae90c1123207ac3b84fa1869a427c7d08eb28f0f1e1c27884fd07da2af27f7d0b706493f7e0c083249ec706b414e4f59843a0bb276bc5dd218938ee2eb85df13b52aae49a8ed51555296649b8ed515591e2e51d846114791e1e278850d215d04e6194862881830b6c1a98138816702cc060829d0386267454b835320cd030614e80b3133a070c3c38ae306c2193c49c817d0182296456f84f7155e0fac278878b0f1e1cdc3f18edb0bd617d450e827d14960c247148e3b05ae0bf41b38fee9c77279471d40c181660a744ce893902fa3b5c0608abc9daf0fb48668d8988fe13c23c3c99d20d61aa474d8a1d0c4617242ff835d1eb6038c7b18abc82771a0c39386a081670a7409d80b30f0e260416d835511c22d9e1a1817f1b111e1e059829d027623843c38a5913351e1e327862d218e3ab41af8f37216a256c0bc87d30f9a09f43bc8e951eb625a434e8ed71f22188c18485eb1316266433383b90f0d29660e187b98cfe2ff426a87b881670a7409d80b306c2430a3dcc63d0cae030e80584bf0c520c5c81e40b3853a04ec05983610c9e1a6c5b3862d21761a840be80c28167070c05984e109ee18f433f8657201612ec33784bf062e0f640a5802f00360b7c08d8a591fbd04ee0e1813b086e267a2d4c6a91d36188c84e413b853a433c09d8a9906a60b6c0c08d89068624ea09dd0cf0f722b8431685a902750c062ee83eb216104ee8678a4d219e24ec0be83010f9a3dac27883ed02762afa3dcd0cf149a18d405985a989ee24ec2d48ab102fa1f341f590568167433c0e184ff0c7a19fc0598657201613543dc84bf062e151c7ac814a89f718ec27d5067a182419a3dcd00b09aa423c3dc50cf838610da833c18d1aed3e7e04980329e4f180435648298bbe1a0a2d7d0c109dd10de32d86a885ff194c35442318c6a419a0e1c1c30a0220a414e8231133a2b8c55e90cd07da1f7479d84f102fa24e2118c1c30a0220a4118899f13163d0c27b89888463070c28088290a460a74118860b0c1e185417f8437124a3c9c0be8798886f070c41483ed086e13c40be893b09ee3d0c48f4437853a070c29188290a0208c4305878f0fae1f8c86685a885ff16bc7cf878f05fe24940be84f7215e13c217fc65707da13c40be893b06c243342f9900b0fbe0c1439b82ff026e06ec260839f086d16be3eb87e30b523b6c86685a7124a419c51e45a9927629341a484f70d0a17745584231853a08c43c5878f0fae1f8c2d786171e4e43342d44f278c2e2afc1b086a08c2f193c3258ae08b5f195c79385a91db643342d78a3d05ae18d430b45a99276293416b8635069216a430b50cd8be63b6a793c6070c9e194449d8a4d15ba0d2434285d715aa18ec79348298a06070a3b9c2db0ee50a4e2ef834b052516a62d48684846313b427783ed02fa24920e1c1c30a2a08c441450cb8c6a42a67568f3690530a744cf864f133a20b441484ff11c243344c0867f218e432c1af899b12b618b42d5827d0c063ab485a861512d23cdc3e98309069205e439887790cd20bbc7ad84c5025242a2866c64f02fe0d5485d50cb853a267c32784d50cae20b4414867f218e0d7c4ad827d0c0625a41a486351efa3ab42f68f370b3a05e41dc8f5b09820b7c85490c982c6052a863cf611eee23361a5894a8463070c28a90c701822b8a09cc7910f1e3e743f18ed10b663b6a060c29d0c9e0d8456488c9119a10bc27f893907fa05f40f580c115be3d843ef87dd0fc61cdc79d87070d7213bc27881c7038a147c28e8615090e12141f880ed027208c2060c3fd053a0d84217865f1ec21f8c38386b9038e071428f851d01da04e406050c7838604ec28a50c58bbe273a85fc7a90e7942e632e857e8e07150c3288616827702cc27f40c1879a119c7d684cc81670a740598acb06c2193c09d40b3853a1c0c85c8b6707fa03041ae8361127602cc823c3491499030631683fd01820a6c82387cd1d2a3d8449d89e501652d9e85f836115c11c0e33f818d21822d9a185c353153104ee56590bd12590306316842f018205f449d8f6101871f7435b86830bbe23c2060c62d0c960ff485d88cf11a624ec50f81eb218a1f4c3e687d70e6e1c0c7b586b9038e071427884ef1f4e147406080c3027204ec1f7861504630f3423387750d861acc185823105f9431634185df13cd430e32790bb218306040be8918a17f2b8449b864f217b05f485dc7990d4142e631e900b09aa195c84b83170cde41f4818908f80f2423a85bc5b509e11f462fb87d0a16b1a0c2ef894aa1670a0c19850b1a06e1a0a857c3ed07d62a7a854c61f0c4e3e94251841b0ba542961a982db0302428619385b51f25411e34386830bbe27944784301869218d434342a9818a17dc15441c3853a070c823899b133a0c0447050579ed613c2180c65b06023b844ad43019f46266411985f10c5a194432d896905ae0c241a486870faa) (ReplayFast.packedGroup 6 0x15142a590d0a32303e40758b18966713f41ce4b2ba3222ccc1718b2aa3230b941738b88a31f0404049841701714636129824d170524be07780f7160124a6494892ea1cf1b0c35f86cf0dc6439a8c5cbed0a322fca8c4c09301bd461e5f5851917e1461659e85191675460e5bb819316c146060c981151fa545fe8b38c00a2fb0a8458f4fd7827e3f5c2655167a2ce24da8bdca430b0e29128bcc0e71f09455e0b19156a2ef1b5c06351758d9a07c2495c70b0dda04f2433c5450a96219a494c5450a8e24ac2c38928a2e7161c56051719d5e1cba8b7c151027d0b3607a82cca2db009c09a516b8c42151c2a484c1097e10ec1dd516998022fd43318bc8a2cf15142a389350b0e24c28b2c5470a9608fa8b1c3250b6a13ca8b0c5450a96099c114515f8886435a8aec7f10fe6021a8adcbf517de14645c05159881e453e1ed839c8ec301043b050fb97222cfc1738bc6871f01a43a5838e9f6f0f6c0838413090532fe2a2854700e201bc2cf4bbf970e153c5df4cb5820e43ea591c6210c3a0f8c7db44e78c421874273486784ca08a242ec6370a9e0bb23b0c11d012a3cd2362c5450a8e163e04180810b3d15ee1f684f089730f8c24dc10d0901015e02480571909016e36284ca80b316e42e082be80af01340258cb5194212e42bc857b0936015c257866e80af013465a915b10ba15340258ca1221e329c0268cb5097215e465f856900b60164331858f0ec21e0402b485d809632848878ca716422c8c0268cb5097215ec24d91230af232fc1138c9f10ba32e43318867229e0b9c09a8c78a2ab083c170485d809a12bc65a449b809a32d40258ca1097215e465f857b16462c8430f863d0c86443c1138ca7193e126c65c848f092632cc42e8c788973012c650804d196a2c8c5909159047e083c25c804d196a012c6509159095e32e47738c9f0c7a190c8878ca7093632fc1ec85a08937190c31e91550cc632cc433849b05ce31e28acc04b19423b9c64f804d196a45648adc4af197145660258ca104be329c1308cbf01021314331867710ce0b9c63c9157823604d202bc04d196a015c02d84af099a32e28aac6630a9e22d28a9c7550f012176173854f10b912e625c8628a2a3097c11f514f82c6059c63c82e7194d311e10382249843311c17d8c20a29b0b74140832ca29705ac09a51498b0640cc2be4db38ace099c2af4d1f9b8236cc17d8d1ea28f05bc77b5145821604341ba5143820610a28a0c0fd21253c96028804f03cd1efe79287bea27f0994116513d89461074250513ba0da1a72787c6831e1e40fa89cc3b920ce44dc26185830f760984016823aa26f0ee432e84ba9f971b0c7e551358c823aca899c09506613b2e3218ecaa2631a7c2d9831ea25f099c116512d87be0e72895c3eb080544a613b831e8f83190434a479b8f361f02893c4790906040422e4145828a12fa892c2a50469448e0918628a243024c07d80b6a23f0054006843101920e8c88ec7490dbd446e0898130a23316e4216c5c7084d109621685bf0849445e210840d0ba5445616e828106651ba639d86e8a2270efc1be812f0dd60e22888c56b046d443e0b3825f0631443601b80f30d6910462ab84110739442e07780370092044c35f86e32205442601680290321441e0b880fd1f1144161f18482a207067c09751018d8e0e3c2a6822c8eff04540c9812e80cf019c031805f0efe132a87fc7490ded116e1be838888ab115422d4e858a323a1236ac3890e961b5287ec10d09051f263e48e86a1f7105c2414013827a004c11a50f98c32128287bc5b90b8e10a2375c74b0dd543d6042807d090143ce09087baa1e30f1436150ef881610642e950ed84a200ec02481531f0943ae13683e50cda1692247c48f0c5143a621f80de8da7049431446c9822604ba10fc25b04750196032806100ce087c36486e90da6439e096800d015d43963368318a1c704540cc812ea1c3025405c50df8142062a86ec08b019202c47de86d8a1b704b484e813ea1b3022c06550d7812603ec06e4f999d2a3abc7cc50d58d3e434e75f831e943312fc25d81491431434613182289f1301147c450cf9f0a01a43798749028200541d14b49809601245a450c79fb61542862c0910191384e1e683c71c25430e1e68bec8277193c09d50c1869642d62ef8688a163040c05e50af81fa038284ec6e30ddd425e04a818aa0af03ec05e4c938376324a7e0c73105dd3b361298f849d3f09f477086231eb52aae3168686954b0cbc19886230b921a9a544c6d10dcd296613e8f5a880f0fac20345af9f0a16ba4eacf6b0df51c0651f8ac1043a2752308c6470d4116be3c084cc89db177434444758c1e16c427641c39512118454240b3838611d4059451f8f221e3c7ce87e30c2111d627c847509fa430428f90970b5e13c430785b107d62a1448f8ecd139d147e3c8870114b21e3c3f181ad0a3d296654c8acb156224ec4f3833f1d21147e768829c88eb13e423a44eb815a101a23ac1ad0a2a415c1a6867b035a1a4c14e864109fa3acc2dc85bb0b7e175423a861714b2425c1b08ed10fc61c1c35c909d0c26147c0bc817d09d63dd44788e9f11f5147e84e861309e20fac552891f154e07ac28f81c708be02fc22b83b91556161c7e0509d89de13b40be83eb123d425e5588ed51275419e2fd865d077215f282bc78f0fc6)) (q (ReplayFast.packedGroup 6 0x40fa941c7410fbe44c23d7c54307da1eba940c63f0acd49fe6d68d0b033e31b293ec5110d5149ee19585d29bfb0fcc2134bff97fe04fa289c5131bf930960d28c24a4f3495c8a449dd93b6161c4ee52778bc6159a93ac0450086159a939c65b097517be2a185ef07da1e127b8c5091ee149c631d9250a4df06bc8ba4f7188da3dc2936c6550af949ae2fb8784a4d3014c02a85828e3308d438c86f2a2eb0234077819522e9499e01780311fd949962a185ef0f091ebe2f787ae872b00c41ca9250a4c716d419251639ed63abc8b152618da6064292fc72d0de9196612f82b88bf317e432c857ea4bb11b41f98428852b02b42f08294a4b7041405c4cf999f231640cf8d969ac717843c24ced834a365a569cadf15a6161c56d4c4d99da358c0cc8c4ca4b346fc05c4f7187e63dc279cc105017935a61ef85a499e700ac79c4c5399e635a40cc8c52a4af01541db8032a0f30aec15c860320f1495616e92411eb5157e6d985a30abd494e28480d903c549462b38db304493dc63018f70a49f316c6b9924d812a02ea925c5fd0cba15fc2c1826d07b21692924cdc9051e3182923c0d108a940de2eb86330aa53b8e1f590370f9511de23b8ee2a48b05f479b52438bb2150410e8273068a1ebc38e8ea689eb060435186a10b6616c430784f4a48300a4016818aa0770fac81d513387d648da61ec0ad068a30f204bc0bb012e44ca836d06d0d3d44a616c8339225148fe1828370a47b0c243258666a4570f0c915400982ae002250cc50f143141f6321907c80070f0c00151e5879247928d0c15723413f460ad8fd0a3830efc8e04005809a00123dac0430f693a663278e98a2a70f0c8a9522187a24882160c1bb05813f5608b8fd4a403191c900511f81da447a885c1512215432608d90c88593020c164523985b648e2267c3d1099d04ce0ac81328e6b014439a51f781da47da8dcc0ed23710e961e583a4a44b055409f51b1839a46c28cfc0ff233d440e0ab9102a1bb039c86e510784da441a22dc3c308b5478e0aa911aa223093488850658c9241928dec3d9244910461f18410887b0f6421e50e584da43928d5c3df2379468e13091e2a2ef07648d550d981ce43627b4c63b1ed11dbe326876e8f4f053c3d347a18c9a1e82394c0eb059645dc394518981fe468a02bc04700ad03ee07d918887030f541c04f09840e3c222bac3d30ae948ee30180d9058548e613b8355063d3a762a18e9d1ea146be0ad91aea46f05fc27852358f1e13c2919c4f108fe1a7a2d6c5a70b5a43523a3c2690e8d48c613585a4a2a705541be838d22a61332917c107017948b63218564a45700f40268155245207048ce86db0de6031c006813ea19f19742c04003809a433c00280030de60502914c04902aa1b0a913c4f70a2948962bc83baa447040422181d920f1488612c921f82c21b0a267c1610cc6133a90ec03d0ea61b0c0058388a4370414812521981fe424a781c5c90ba21172366c6cd1e0504ce1738132a42f041c20b90e0a42b06c46074ed384d63b4a050c0a30142174a909c10d04d60b4a908c10b090510f62b9843d0775087e103821ea41f110c895c10108f53ed62ee912a8e6b05947da430385b60c0c39a831ea3cb47941c4520d81fe027a201c3e908050e8631c83a0a3d7195c25d51b787aa0eea160d1b7022e47aa15cc2c10b920ae23d9c60104fa0afc1b587b2a4173cd431e837f0c520b7401952098faa3f842aa520782ca40a2902c0fd20f1480e0819024a40318b489d51978226465a364c14f0d9147fe04591fe9d97179476551ff81ce02c28fec205046947ee01e83c71f0945d68ba80b0a3f30f5c04351f7812246e28e1c195006e03dc0a891c2a2e745cc2ce51f5809a3f2a8f9c1d10401457e0ed915ea3e311340e990d69fa304bc7e884cc8e233e1438881f0a3df110c08080dca3db43fc1d351eb9db204f28f4c1732365479e01380b6a3cb454c26550e582ea43928f1c579047d47867e181f2a3bf06648e851dd883a02e2495c92b03dd476e011801b07b63ed28ecc1030171475e78381eea3ab040c05b51d381e60ffc05851d1811a02c27eac151035e3f5409f51cf84da021a8e6c15304b204f48e5c311234b1cec37a5197829e46948cb51c98116039c06450f1809a43c28e3c01b0046021a8e2c0190042021a374c6e90265470e02481af1f0d3c0609a863d1e014706026837d0f851dfe0ab877ea37f025c04c85d2801300e40fa870d0e1e1b8c3618009025d46f62ad839ca3770a940634c4784b6311a8dcc431019146de0dd90c496bb00e45ae43a586fa15ac1d251b589f21f028d9c03f0206021a227c3bf06fa0e8c1c486c70eb9111e2869058855f111c22785d285330abc15a85d285230a442d682989f8b07c47e284caa363149c10045598ab2089a766c03b02aa01241e88ecca35f04bc7e884caa35b112480c51ab889a41e28d4c4d5234f18f425151a5a13a04ba002c75f1f0a00141d151a3813a0abc06f51a183e23c1c0974ed3821a3b4a8cfc2b1047a00a406f519d807a0f247c24c0f8122031a3d6c7ad181e065c60a4af995f2068c0cb8aeca337026c79a4b6196c614645b04bb996562e1c5dc82e916612c660748b18a333053c8cbc113027946362a28a429fcb46347f28b90a32b057c0ab8b3c96bb3e14373812e95f32d740ca8af8a327) (ReplayFast.packedGroup 6 0x117416783b51d2d0a4698d8adf14f248fc524864f13c63b243e68e9505224a4c55d4291949224dc4f18ec90faa1c841a481fb1e3e14247b880d9058a0d9c79c8aad03ca02b48ab829118aa0b9c60f531b869a46d291fc50b247e2b7c0fd834d06e64c6c1ba531d84d20b4a285cae10a1610da98dc26925860b4a91fd23f0c6a292291fca1b247e29e298cc5df06961a1291fcf570fba1adc41489e28d1348fc3444f7d8be629241a48f7ca62f067c62b509381b6424c859523f8bbe278a7f5cf6114f13c6e5248ec913c50bf61a882db1e363fac17e82c5066e48fa98ac4f107da4c4e2238aba8e6f194439b51558a8e19741dc85fb214a18a42c1912322a94c463208690a61b1f34344432384f20c8a898c5470a8a1682869d30d0f9935466a891310c1a434a898c69f0c0e35427f4c64f22613f7e1a085df04ee1d143eb817f0d0a18341924f7b8c1a1a1276fc3970c860894928922d0b7e168c1ec8382854f0d447f582331fd20a9a3e8c26d06310a0616e82811eb51c1669b81b5195516c67b58e9509e213bc2d8860f0d3d08c62ee82308d5f025401942cd83c2026c0f242a983023f7c30a84ee83db0d5c0c083ed0e0a07b43a1878d1ef507b60f680c50bee0fb41ab82790e4a1db43e882a905561abc124846305991c160c083ed1dbe1c1479d8ebd1ef713cc30a8f7aa61f0f641dd47d18a821f42863c5d7218e1f2a902ce150a9e36e2832c1cb24091e862c387a08edf1f543e987ab0ef21dbc17a9064a61b3a547ab503784a240da3bbc77708d54c2e28284ba8fa3176c3e8530986c625e2983c36306be2372705c33f138137b61938910995305fc79b432386ae0c8a505ce0b19520a846f649ff93fe0d545054f978d461a842d98f96a60b05f449b5303821a11f2980c6191dc144e62fd9138a5ff0ecc2614a5786be295a97ec50b0d5142ee270863d0ce540b60dc8cba9ce317743078607205a1a923ccc7991e6e42ec351878f0c0e169c73851cf87c6473a97dc6470d394be61f19030a5ef43dc2449118855b097410682ad0475004e378871700254bd604580c6a5e7052c32b9122a5e305ac77b52ef85be3d6a976c6e702614bae25684549d8f02b42f08ec6a5d302ec926828306654b9e013807b02694b960568c54a5c70d143d152b99d920d1c10e92b90fa53cc613e8f30a5c340dc7ed87caa5bf1d14899c78f22654b760898b5ca5b73cac623857e89eb0d6c27a52a18a8a4a82676c19f19d90e562f28394a4ab0a0492a511f8782447a4bac50112e915c632685709ec7176c7b15107809e441a539c62314e5482e02a920a8f47176c7b1821d0f454b6626490548f37176c2c38f630f36419296bc15716b94b562c38ad4a5a70cec19f89b88e6f0b6c39b8feaa5a316e474d52cf86a62582965c5b91d654a961a8895aa4eb178c93a46bd8d7a3a9a75bc0d91d6d49f60f58d9c9f570b6c1a98faaa47b0d444f952338cb649f27f5c2db1fd5436e08990daa14b19749654fd786fe0e722b0c6e50d9111fe0aa8fd6864f0c9c2b08343214a23c2193c47f06aa192c16d893902fe1e543ee8ebd064d42961a085609e0718bc16d8309043a44a419c92b90e811ec6287913689d718c491e447f89d646d475583550c9648cc48f87950fba3cec75e90a511c223c479d86a50c260fac34d82770bc211fc75187b1124a23ec2f6850f01b23c0a919c3550c960b6c0bf873f064d41b62f6859c9e073c0c2ce447f8be641b423f92a50fc111fe23f906c864f0c9c2d985b524654a9630992a4a59b0e1425245538c5e17642a952bb87da48da941c4d10a0214da761cec3136e0cec4784ec386720cfc48144eb866e15842758ec30f29494e2ba84c08f130f4436144f58f123afc27a4f1783f6494a761c7dd1d7a0cdc91c92bb11e936462ba84a28ac3192c3168f1689d70cdc27586311d8513ae19b835505b6192c94187790e6219047618309247a0bbc17686690b0a04a410a84c50942128c34784fd070a158427587950fba3af46c8817f11e113ae32582db06aa16b413b9239043a3a643a18931154e16c43b384ea9d87192c16d83550fca239c0bf8ec28fcb48e47ce87e50f294b2e1dc84c2a59317cc51e52bb86aa4aea836c5f30d3d3c5e16d83550b5a1a1478b906ca58f4b0c1bc52c58cba17f42bf52c380fa01ec18c52c18b92452295fc19d187141b62d6906c9e2f1f342d98eaf1e2d4af60be8d80a57705fc6c852b98e620bb295bc5b921ee10ac1ed8480a56b01ec16952b387660e0a958c28b18d94abe0b88200a55b014402781dc9f833f043e9473784661d0439b82fca557143c06c8f038c06419c1dc8eb71e0611541f982bf1f7f0f8c87e479f8f3e3efc39e427b8572098413d52a9868e41b2953c3e308f54a9613b8d6387d2358a879d0f309854a8e1848e2a814302840c852a18a8e166c600471f8e3e405294fc09523b13b062f98ec0a2e30b6413b821d064a45c4179529d85b2191c86ac3590bea09e486a4ec182f60d6c760869ea4d70fb4935529b81b2079294ccfc302854a5e2ef9200a52b1f7435b8ec8a52717cc34e476f8b0e1dba2b8c5ed0ae1467e12e919e81bb03f406e529184ba0b4a947ce491c9e198c71245618c7e1582946c65b0c514a2e1dc865d0bf6452274ec5ed1d394a2606c82b8a50f060428f84eea50b08cc2b8447f88fe)))) (q (q (q (ReplayFast.packedGroup 6 0xafc12146af8a96152401f86ae97af09741588f4a974f036c013814a9713024c817423584960be411a4a77858632fc15f4a718b0e0302523c04f00a60b0a362c6c5179229c45eb82f50a8e152c52386c5174e30042e185cd0a8a151c5c482bb15c2166a538ca770a8e152c5388243142e280a538c6c50c42170c2e6861d05762e243388a7094ef1b145708a718a8e29dc2a28a71189229fa570c6210a8a151c30e8ae10ce132fe2a3854b04ba08fa5d3c6c50c4218742c28671197d2e262a3854b1707098411f4a9d97060d2419d8a9c9707250419e891c96a32d1c5ab856b16a1291e1218ba68e471c8c47b46c58d8a300456685450a8e2e2456e8a7d0466219c5238b82971318742dd8ff31d662b342a2854b197e2b8c50f83151fd608a45268a99067a291c5c44ff3959a3df41b38a1f142f2e9c50b8bd69efb170c2e68f7c9fd7170c2e6862721063df61b382ba9e6b138480d4d51971a2f7256bcad716e932fe2a2854701824b5456e4ca999520f441e78be69953430c5f94bd98a8a15248ac4b8d97da15ac5d04ad796d615ac5bf4acf8bae18cc90487ca959b151c2a5915095872f642a78b8c948330045ed854f172527860c281871e691e8e5a0918116c91b167ef87a313c232fc6ff826d0d8a3e242e6862714820d3c7ad8ef30cf129063d185bb1e2127867ef9161197e37fc13686c51f121e8c2dd861d1d6627845208bd0948f2b546a88a4c9483151456b49e18b9a189c1998ef70cf1276691e8a328f47170c4f085cd0a8e152c136823f0576291c53585451586161418286270b7618741b38a411d660cb44ec82d70c6e2b347be87a2948f151c2a292f91fe5285e14f8bb493c345844f091610a8e152c136823f0a8a291c5d38b9304663fac50b4a478a8a29c48b08a2b172608744e149e18a8a151c5678a47195227827fcc5450a8e40c27f9cfdf22c219b42e686270a8a16ec30e915b06d23acc1968bd115af2b5c5c94feb93e608744d84fdf8a8e15142cd47238e462a741a5891c8e470d0419f8940852f1c8c14b4f739ee63f3e0cf8195164d3f0613591309f53172c2a285bb0a922ccc214839c95af3df456b8a509efb3f3c1a3834114653dde130823c9ee73fcc5944f718c4218743394b97972e15ac5e04f1b88260e725cecb830a9e2e7277fc4f707392b5e56b821d13d13a9e5c98bb505162c22751cb9317920b9c5a04ea184c23d2a6ffc5450a8e37be03f807d0b3d357e2a38549261d354610e89e6995308745c94c51801a440a624c58725412b8633983e520851e4e090919a8c93192431785870f2615ba56fc3e50b3d2b668be8ba495a303bc0ab819f03dd2aee6808cef054631e22b8c4c1073e15c23d4c3e11f5115c67c887a90ae12ab63788142952b36b474185191cf929e601f80431ba24ac470e4a1b81be07724f1cfc10d09266e26a866e926f39fc73a84311979227e6338d7d0332341a3d7c5f325f51e566248c5104be08ea3c3c05100aa130a344c89f113a00ca279cff90ced027e14c809e87df0fbc279443987aa3bfc23e84390ba5142e02a91f8866b0fcc1c992b2818324dc06083351f422a540bf87950f223e743c3433595be0cd43c787d71e350cd6060850b152a24dc3ca817902fa0a044cd89e30a22177c1a583350f8e286c53c8ad9048609cc1198def1aa21a243e64795a62a0302285c0c1126e4aec98940c1926e2b840608a950f2a32a456f893701822a540bf8ae1155a13bc285860f0e7d1e560608a9515c21e3c3f1879514f1142e19b850b13c51e1e49b817f13c60cfc285c277064a0b6452440c181822b847f587dd1e761adc6a8850b15be2ab42858adf01822b847f587dd0d6e35443d78a1b14f2278c30b8ea30f0d142e06089370a160d2c4f140c195c2030450d835f14f1030657087af14f20d844cd8ae1157629e430b8a4921962b7c06087dd1e762ab627883eb0f0f3aac55640c181822b8428b92930f0d2aee1a68d511ee62b7a463cf6b1e6d1ebe06089370a2e05e40be8f7513360cdc1a689e315be177c7a08f770f0f3e4455d92ab15b11a2628887c715b21ebc989450b95c23fac39386888183030453c429182fa15ea06bc5750979030646382911336030455d90cd0fba3cec982857a8183231c148899b06c2142c06b8a9501820b6c3c38ad90bda3b6c3ee8ebd21411e1e4ba8ac681af2b1c06b897515b1035e148899b118e17b476d87e10fba1eac35b80d70ae20e7c3c3850b158e1404148899b118e0d846a88d772106188c8798efc81af0a444cd8ac7118e3b6c3ee86b70f0e09f4301850b0a020d841178d511aee0b0c84180d7024a062a3c3c8c70c9e0a444cd8ac714361e1c3ee86b71e76142c2808d5115a249049458ad9048608cc56384f11bfe0fac27b8aac95a344545684d51866e0d343448ade95a3286c9458ad9048608cc6af48c795c22b1c3c1c503086d142e148930513350a9e2f882a685232b1c14889368a130d0413b835907ef17d46a842918a16278c1488a9502fe142456f85df1fbe1e3c2bd8abb118a2ab47b88a1b06b20fdc319878315a123168998fde8a1329243ed8aad04ee0cfc0bf82d9064a1d0c39084f91d4e198410e8ad0876b3dac75042918a1629e491f931b15be193c13e88c7118a24dc1488f75210645340c281871efa00cc55d83f91e3e142430180d92476) (ReplayFast.packedGroup 6 0x11c05f85c30b9a0f0c0319229165e2d344338ef9168a2d1c102823d16da09b415e8b4b010e0a2c1508834847b2d1c38b8b5722220a841528ad880c705ac08585450a960914043805300c608a47f2406380c609141e185450a8e168432f84cc828b151c2178575008a18842a2854916ea10c45bb8b7d07b62f6478d839d15de0ff48ff86cf0dca051424884c1017e014408d8e9303ae43220a2c61d1652128436484ab1685032e4d38bdb019605145ba823d0a8a15241e9839d0a8e15d405f85c30b96116425a8b430ac210745bd456187fa172c2dd8aef085247fc24b86cf0ac22ca211ecb750a8e15d421d8b7c828b2f6c2a285bb0a8e152411e83db17b2042c78d839d07fa051457f90dd035a2e5492e8b851246248479a8a7117c505162a2854907b60e742a3857508da0ff478d810b17b202fc5ca8145035a072486e916b09aa166c8b38b06847b02fc5ed85c30b9615142a3823d07be1b142ba84590a02143c85585a11ff2402a362c0bf0b86172c2a284571242172c2e180bf08ae15145ed823d07be18842a386c50b423fe47d88bdb07be1ffc2c291b31f52249a362c0bf0b8617341358261175a2e7c15e82a111f108f605f85c30b9608f4950425b8da202ba11ec5c30b96151c2ba8459094e406c8bf40cb934e2f6c958874d01962fbc2a2854907b60e741fe8ad723fe437436786cb0dca1b5c86c823d04b61b1456c8bab166e2ef48c9813317151b1631085c306c61a9c362425b95ae15142a483db073a0ff48ff86cb0dae436486e81ad02162f6431085c304b60d8c36286ad0a5a2e5212dc23d04b62ef456cc36d1755096e2488ad70a8a15241ed839d07fa47fc36780e7006e011412d873516dd096e0238245165e2f5211ecad70a8a15241ed839d07fa47fc36586d721b20a6c36786e521ba06b47de80e7006e011c05f85470a960a8457a8ad9047a097c12d8245178e2e44597813317e6124459f4af582162f641cf861d078a095c35f8af50252128429a8b9495eb3c6c02285470a962c9457a80511d26046c1218b2c95eb2bd42488b6f87b645aa592c14d02162f648148af509222e54296928a95eb151c2a58b2d164a08f412f8153166128660858621092212ec2969160819b053c96e40cb873e0f7c06580e701d6286478d8b6d15e9032e2a2854907be0e741fe839f01961b3c36d91ff14322f640858f1b16da2e1457a8b6f019a06b45ca4b6f85360a847508af2943315142a483df073a02fc2e185cb1431032e2a2854907be0e741fe839f017e170c2e580cb035a437456b8a1988ae2c0420e8a190ffe46cc135826116fe2ec41508ba095af3c6c58440cb87be0e7c05f8ad716de032c0458b7f17b2042c5c28b94819702fc1cf8b6f15ae15142a483df073a0ff402380cb0db23ef40588b7f1e361b942a283df0a8e167c818824504ce2bdc578803b02662cbc574849116052e5650c8200970b18842a285470c3a14d42cd90310ce52dfe2a2854907be0e742e185cb0b9a115c580841d0ffe286447c919b23652dbe1ef80451f812b5e1ef8ad716db15142a3904295af2b5c14d8ea1172a0a8c5cd4ad78dca0a8456b4b2f8786487a56bc54507be18842a3861d0b3e166c818904304ce2ea45c28133165e1244339474d8a8a151c2a48b7707b62f6478d839d15de0ff401b808b01ce02c486e86cf0d9606b436b80cb05361d347508b6b0542410c5b6474d8e9a011c5bf83c520a62de42488b2915ae2dbc0ac82590d852b5e5668b7f078a0e7c56b83a8a0a70f14023861d098a48842508b6f10ce2da4129922921922d0a493d053124d4ac64d385cb073e170c05f845f2543115c492528b8c4212ea91fc3410d09481e2a285490c3a0e741ee84a0a337098415e49a797b6269c8cd920716f615142a4841d073a01fc05e520795de3dcc24b8b7aa337269c8cd9206a2d345a4060520797b602fc5fc85cb17b2170c9038457091218842a28549097613040e885271ece0e74913923d8c4248ee2e186a6a40f2f6402285c30b96189c2a380550aea3a4c22c8497096a049a80fc52723e528662a285490106020403d8173240e0e720a2c5cd0b96029402286210c4e18942a285bb0a96152430e805507a63a4c1ce842908da11bc21d81450402052450c8491203d05160b98144a3372f6c081919b17f1481e30e8399094205ac8e38134a337107405e4fdf8ce63f7a863c5470b353c6e2a2854907b63c6a4d3c9a717f92fae5f5843117c1414e31990c6812b15142a48095083a414c8ee46af80a2048435749a7a2ca2f6c30e89a717b212845bd85298a5207340858c4982e608024d3d165017e2f6c2e185cd0a8a151c2a585490c3a2e040e6919b0aea0f4c253839d0a0244f40c690ab240e0da41b58c4904520afc7538ea3142e269a903c5cd0c4e0cb28cdc1cd240e466a904c5270a5612828cdc1cd0c4215142a4919b073a13042e585bb091214ac0b9842923f3040c1004fc18212188430e826b1f823ee4036820106da42ea8cdc61d00fe020c1ee91b10941460686484c0a2fb05ac0e6904ea2cb2f6c24b8bf8a2c307241005159a06242ea899c62100a20154260484985f621227cfc04f1f3d43ce1b48f70a1870a8c3944ff38b763fca850c6210a2a076c2604ff38c3a1a427f5c107082e02f27a5c0fd040131262e185cd0a8e152c8b290ab0396)) (q (ReplayFast.packedGroup 6 0x2a2445a400597b600141ef85450a8e40c400286210c3a3f7a004ced9233100160028245001215142a58229159a3f92002cbdb17f2125c0028b3d00c6465400481330cea2f6c5fc8bd917ce03dc65484cf16c6038404a8b0281c300140318bdb17f22f646549195167a2f9c07b8009026619d401c86bf0dc62fcc5ef90f10e1e03840cf910b220607c45aa811108cb06b4808413381c2018c5ed8bf917b200145f380f700120c1465485450a8e15242ba83d3085e0e7424b84f707fa10748ca8b3d08ca2c0c408819f0eea200c36140e197b62fe45ec806303d2456a002cbdb17f22f64031813300c6001428c800917b62fe45ec8ca901c219d40af85450a9211a401c86bf00d23ef437187490ec611ac1ce807f099e13345b0865f0dbe438458046df97ba440c885801516a60e9c8878d5088d72f6c5fc8bd900c614641fe841d1602067c62880b088d3018c0028bdb17f22f6424b918481971afc7de88b4800b00245ed8bf917b232a4070867500c6057c182800507fa11ac065881100b5032e5fc8bdb17b232a400480e1000a0ff424b846b117e19d4031815f012a415c0658b39164e2c2c2188a450dbe1d4423448bf8cea018c0af8bdb17b2032c59d446b97b62f6403188f920ae24ba002cbdb17f22f64031813317f22f6c5ec8ca900120384002867500c6057c18288bf11862044034875117b2125c2358b3a91872f6c5ec8497083a2cec59c843120ae2c2a45fcbf917b62f64654800901c219d4031815f019522d60ca91d0902300ec01b8ad88ceb2b34493400580c62f6c5ec8004899f064c45a413381ca23e4497809323b900160af84cb0ef61d6c00280f701ea23e45ee8bb107522f5c5c6400589961e0456b800517b903865ed8bf917b2018c2a285470a9215d41e9842f073a125c1fe841d09ee04cc49780e082672fe45ed85450a920f4c1ce841d092e2f6403191870a32461458c8b0081c3057c2658ad70ec62c0459d8037033e200c03440cb8072016a004cbdb17f22f6465480630a8a152449080cb001203845f98bed160e462c07b8497083a2cfc1ce803907a604cc5f140e197b62fe4065800900c624845ec8ca90a8a152424b80e1178a2f0c57b8b310a3203dc20e8039073a0f4c5e08133809a016a070cbdb17f22f6424b84cf01960024310861d0cea018c4908ca901c22fe45ed849717b2018c4088be7167a2c0c07b809502661afc5b086e30efd20465fc8bdb092e2f6403181e90cc6204428c91851602107404a905723062d8447c88b5822a2d72408cbf917b6125c5ec806302662b1c07b88f909ee415c58044cf8c42187433a85450a8e00e459e8663117d03865ed8bf901960024310861d0cea15142a3804701c2198c45a8a711185038658180e1163504ce5fc806317b61afc03486e30ec6133c59e8b030efe02545b140cb8a8a152c12280cb04b2094c1148b86819709142a3854b178e092c11f8ba480132c9403180ef17b62fe45ec8ca9019604cc24b8009167d04ce0318bdb033e125c59f40cb97f2018c5ed80cb0266067c24b8b3082672f6c5fc8bd901962c9403180ef006e188430e8675124232a449491f51781032e59280630c42187433a892117b62fe45ec8ca90266032c24b8b3c8197018c077803717b615142a48663158e032c24b8faf009a2ce2099cb2500c603bc01b86210c3a19d44908bdb17f22f64654819f125204cc33188111f9504ce0998bde925315142a483d3073a13dc4944b2580c624845ed8bf917b232a48c3918b22ca46145928bc504b204cc5ef84b522162d52099c25900c6067c07780370a8a152c02686bf0dc604cc1158b8e964b018c5ed8bf917b2462c8b29185230e03bc01b8921195214645e1866304b22c645ee804d0b5d2c6603184b522162d4a45fc8bf14e222c257ac26d1f112b66578886715ed2b5e1e684651f5a132a522c1b123ed28660d786ca934f057c0a88b54924f01340258b9e9243057c0ae8bc491f303dc58c474d8a8e46345388a448d97045c23f4145867e288a070c41d20ad018e0318b8117b61b2c0a28621164203f45fe81d301c20804226816509811b2e5fc86c58a4e2ff20a2c4910912481c36281450a6a2c745ca81d317ed1b162e585bb0216450a08dc54b0a92013c049811a828b12242489207008a172c2dd842909a2051208dc11b0065051608181730a961524590804f012600cc100811b8c4e073c0e5812681c3074c07e86210a8e15d40708ee12141032e1e98efe80c72f6c4d380cb028a151c5ed842f0aea18842e585450b7615240318beb0d9612440b5849702360e7421481030d8a47cc26046c58236151c21785750a8a1b1431085450a8e456479a411b8a8e10bc2ba83df0236459c3108ffc8d97151c217857517d6187436584a10a4e1d3491e8514906b0cb40c6474d8a8e10bc2ba8beb0d9618840e884c08d97151c21785750a8a1354362c59b22ce046e5f6843117c5018e5ed806317b2187408d84a08b43053c86d456197721fca15ec08b0e51046e1ed810b085e14d4240406397b63c6c2a3842f0aea02fc022816b00c6014408d8a191d25018e5ed85450a920f6c1ce83fd1e36042c21780630d9e47fc15e8b0480c72f6c2488547085e15d41ed8f1b008a15845f08b0500c62fc22b0c3db02160af62968480847b14b48be406381ce00dc7e4816b0216) (ReplayFast.packedGroup 6 0x1a9440387f70d120d6416c8f990a3618e432287b68d4b0d3401f8043188a0104673801b003206640c88d5a8d1313d43fb929d101d18ae01f8043051917a603a80770baf17a418c85d68bd3010402182e305ca339a2ebc041008636fc1748cf48a370b6486a429589ea09cc2fa87f110a60a541ac8f990e3913d600f884c87ef0d6413c83f6898f210c2ef801f10ee193c426886306be17d431a92a8894b170421344399d923f6c75444038c7e22ba066c049019901760ca8193183d007e00f8045008246a200fc843094a017427a8643080622dc10e801f102a02b403a803f008601dc18c88351875017625286431086100c00f803f008610e41a7805d1232221c47c885280bb210c00f807500e601dc03c805d118a457202ec0c1124e0c9c02e801b087200640c88843094a007c2f0862b098e1f34757912906b6146c7a188c50ff9146e78b881a898f3b24342834110a510e613e84a50c86187c30e861b0c32100c00f83fd00ba01cc26888bf03f6141425d85e9087214f2252c05d0867010402284d10945100e421805d003e13e431f88af10c6202410e80ad1241017602e801f803e224a1c3c30905ae0bb213ac0491f01023e10e92e080bb22941f585d70bb203042a08927053600d425286890a36131426384c9103e17cc23087af0fc21f743f187670eda1e1479d86b91572100c2198435011e1a9427888bd032a03bc1c3804d242a121c36d86d90d661b0c7de827500b9207e020804511461fd632084a28a371a2449380c1113a146c76787ae8d13175c2a6807700f2169442184a5124e030432385d70d36419c3fa86891f221672344c7e10fbe3f843bc86888feb03042eb89270d3622ca344c62f008201147b18665098a128c27ac64110d112962eb8ee302f213d4060892710720c9c252883a89eb175c4938ee302f203042d586151e8613d43448885064e21ba344c0c11bc21f4c39887d51fc2175c493827d14b20cc430f83370d12216442d885d1d5113d62eb89271dc605e40608f2f0fea129440f8327068213d440d481f924e207c768886a894b1a0400f827d1eb6187c27f84a48feb175c7718179124e3cbc7c880c11082226419388c50fe922669558a929083036413e83311e3e0dac28781e28baf030449385d7003e22bc31f86431126232c344c647008201143168de10fa61de433284c50945175e02180450b0a48b4457401f8fb6232c49388c700863b2c45089270036006400e801f1082175c7a086889083249c44c88411e81228645080431d961a6c45788b38b0a161c833859c914316140218ecb116622845389067118122863ed88d700863b2c459908b1141231e060804300ee01e476585a50082343c01f8c710fb6249c46588af0c5a175c34188090f9a066446344a5808201142524927a0262342490c03f0086310a47cc21d18790aa67c985b50551230e2ee903a917f09f400d801903163d6a455cd531926345a446c17f02fa207a43ec34502fe45c2439c0ad02fe30b2438cc1519ae0654666485f910e18fc44648418bae177c420485b90de22841848858909f0b0c7d1823e906b21f4434830911ad1c7e7b183390e3d18fe31f9274902303fc948480387a63f5a3c9c18505be29623a6c037008e45e2163c2a1058d1c661e790548ceb01f4040916d016d152607691fa845306bc0a8892a82373f0c0f7406180c2046c38c8229023648bc20b80e5204a44840308005070a187424e83e102e60804240850f03cd11ae20b84fe8237018411487930e9a152433a803f0b9a189c235811b024e0da441a474d800a0e142e585bb0846415c5f480ed163915263c98061045200fc0728005070a15142a5861d094605cc298820102361524868836b177215242a2854715c2166c3a68b1f01da2fb23c9c061045203948f3914a8ceb0db42a4d191162603b45d8446b807e152c2a48f9e88d300141c2861d094508a623584690c4208a4260446b8f262c22234cb0901e62fbc23480e507c211ac240453583a60802235c46b161203c40738b1308862eca235c06108d22c24073846b0cea2c82235c36d0a6a07c465f8b5108d6200c58f8b170ad62c42235ccbf0a8a010c020881108d62e5c42d836b165520460208043174a43ec5e382f9109d14d60f883e10a8a151c65f836d0a6a200c0218041115621c442f90fb000a0e142a78b9d177e0be45a24803809e0f843108fbb0986110c87a4535800a15142a38b0d163e2c4458a82f910e629b4438854f1f76098c587406180c22e02234cb0900c211a43c985350a5e2dea3c9c0f317dd11a658480f30c42130425f850108d22fba38cc53317f108a61ea916a812b05ac100406180c2001407780e9012a08a44978ae703e22f5c5838af30cea2bfc1be856b0e322bac3c98aed022e06bc1d390ff22dd1e4e9118b048ea347b43d3471981de08a404a892f03e22c1c0748ae717ae2bcc33a8aff0ad61d4402787930e311d4600285450a8e010c455854f15e11c66077822915da02548c9822901de02540748ae717ae2bcc5788005125e07c4583854f0cea2bfc2b585450a8e2bf40d9899503b62c1236fc31d120d08a60748229164119d621f846888d700141c28ac30ad62e72234c5470a9246da114cb89012907c61f18b6c82670df41d140e18e3204f204ac0f5176900165ed800509122fe2031c0ef0efe))) (q (q (ReplayFast.packedGroup 6 0xcdc40681ab10890e861d084f90cc222b21d0c3a10aaa17642ed883c8aab00dc01e87f9080e1d943ac8858835700ec01e8ec70eb218dc2aa81ab10a11fe61d087f9107a46d401c834d10aa205443f485990c218de01d803d0c6e155237dc615064906ae306860b006e00e40bf81ab22c61bea42bc1bd02a60bdc40b91a51de9060e08b81bd03051ea61208243010a00c41dd401980321ea2429c01913c1142e00c850a909b006493c484b8032495a23bc01908ed1cd600c87348e8f00643a348478032482a421c0191da5210600c9070907f0064840483b80324012274c01909d120e600c8fb8906f00647dd483580323e92419c0191ea90fd600c83f49063006477c482f80323bb2019c0190065021e00c8086904b271c4e9834311dd208e62d828b1b8520864ff835f06b2296a40fd2cd0009206e33e928c8b3316642774819a09a07040dc8d1c902f054c09e4229822e08a240ac63710f9100e13b84029027013459748118c6a4ae2407c63725c508e62878238901319fc7984549808e152238fc2770e3d201e2ef923e900305948f947fd82ca407a39bc3510e6d04b60a7812c82670efc09947f7856220423f8c24723f91fb632992fc890b03a490a43ef890a0fba3f5c0e725e91f9e0e591408f9f190453945c78b8e4ada3dbc65d2271000e0aa80028f2b00f48e0476d80320f941358fba825b044c09646d9823a3e3a144c2891c7e1a4c360876d0fb61b623b6c21d1b9208b4132876b84c60dc236cca2d11fe02b400e8c608d8328bc1a28916851338fc349914d0456372492482891c1e486c35ec32f0662187c2e08eb28d2f36bc72d81b9197918fe1a58347120917a6869906288530d0c7d5432382f60c8a035c6bd009e015431f8689085201ac4109311105e39c47978f910d3a20942f586c080d7229c214863f0d7a013c02a86890d0217a436c878f0fae1a5c03588170ff63784409406b80da01ac027805103d608047ff8c988db318fc35e84290bd2013c02a86890db23cdc27883eb112e1a5e1a686968db3013c036806b00a205e436c820119311c766a581bb19751b660278051035e06c46414685835e352a2f4c04f00aa1a2434085e907d6147c44586470d0a1a847979311111d147e0c0851f1f2517a64418181250e147c85b85e88d83197493444298c7e015402783f30d1210a40358021016d0c4626a83108d7b20c4454806d00d6013c02882011ffe20640f58c988d1316e42df8456858f092436082c68d0b0d841ad886c8d03015402884d50cae130231fc06d00d6080428a863f00aa013c49b88228c7f013c0288cbd1dd63532315c0fd23e512de0b3814b096e448a2fccc2908a248322f4c35b0c1e185475a86a08127024c8ec45d780323b721d1c019239d032e01b80ca80231b743af80c900220e8a2e8c15905ce0c3a2c1c37d077e0e3227ac0ef01ee319a263c13d24be0d9221ac68f203910ce32b8fe2880301fc03e85a287d3180c84a42398032180c32e83b90b063adc11c8f550292130a188c63d09410bae07788b483db0c448d2814280f3195c31e899a80ef0b5c18481ec80eb33ec0cf8c5a80e700ac0178190808b0404874404387920e22020c019021a3b4c3a38670807f00640288fd8803f0bdc8cc401da162006e79c83748033006c00e88af09ea161421984c701820064449807500e600fc022807905fe409c2dc85c7223210ac29284808037007400d88ae803b006444980431d95006e00d88cb10c64b8410e8842803301d444e801f109a210c2f0827300320fa427a88630036232c76487d524ca1f1c45d401980e6007c03b82d30bee01e403a83fd08fa218c0208043008a100400c801d108609cc21a8e1119d636dc5d782e91ac61f54175440189ea118428188a485d7010c039807900ea0ff423e8db710c6010467582eb0036100434288ca886b010c151828b1b89007600f8041007e00740218c1b1882312c17382a10f290066039801f00ee0b4c2fb83e900f201d41fe847d0032037c431801b008200fc02180451962301c64e8c73194610d4200828b05d20bac3b587cf108d0a562e8842680eb0a5422388d0806b44a410e8eaf0f6d006e431803500ea010c03b801b0bae17a46e182e7063238922f4c01b0bd1175e00d803500ea010403b85d719f5144e7068c4f051e36e2219c01f003a01dc11d85f8854f09e415341ed8c6e3d6200dc4f50ca618e47d0867b0036007435385c31fd900d619b84f51f4201d4039803f0036006403b80790fb6064401a915d10a620dc4398856806b006c27a8fa10032064432d87db006a07b427a8681003e00fc021884b10be220441d83eb043a02b49218c270bee2234289888483db18fc16c84330c5607b4448462b88660b64021817f03da20fc10e8d5a8867007c13c8277106507b60bf92df064900d627a8fa1086618fc00f80350fda201c3f388010fee111c91987fd03da1faa27ac29511a110ce3208432898f161c45d4403867e087435e9128852b210c27a829510c6131c20182730bb608743158688852b131c039801f00ee0b4c01f80430db220dc6dc8c4f051e38341a6829510ae13f453c46d980e6007c03b82d3098e010402186d91b7233bc1748e0d069a3fec70746d9898e100c039801f00ee0b4c0218f0c898f131c46546a583323592344c0431b860d3431f84f50bea) (ReplayFast.packedGroup 6 0x26c360c23f05850c8618e876b0c72416c00e86c1185a35ec6be828f07fe0c82303c57f063600ac162863920b6007480e8e4718b6390c1ff86068d83370c18e8d5a8aff00ac31c8eb30b821a4c2bf88730d820cb431182df0fd221548428ffd21d61f661ef84a28d8300ac2bf82d10c723acc439876b20b600743ec836d0bae21e488283db0d82370c6228d8703462462360c6931106316c6318c710a9e1b044ed48838c721a4c82d89c9051e390c727854f122e02b45414879805615fc16886391d6621cc3ec85d709ba18e4759802b0fb20db43b5905b003a1a4c34a88791232272451888f9150921e64ed8a8b0d8210d23ecc57f0c723acc439865709c515fe31c905b0ed6007475985b9204e170434987d9065a188c2bf806f062a21522bfc63920b61a4c75985b9204e00743b587d900560b4c03d86391d6617041988ef7229a08ec0848373065a188c43f85b90d26416c2bf903100f11f6640687d9150e2a4443c89cc8fb3216c441821d0fb2370a441ca57140d20364068a2290ff01fc43f4881a28a43f443fc08505a521f632b818e90f323e448e4877854a28220e1c1c3151921364a4817d11d500ae1b8831706ea18e475985bb0b721a4c34a867b0cae01e426a8f0109460f7c5999107206200ac017803100b22132436c6fb063621b419f880d11f91dae349822d062a1daa43ac637153121ce2e085b9148d21be43789eb06c6258a437c35f06c2254a436c3390df5216e4d5835f13751bee37d885a90d700f401d8037187d1c7e38f8a8f14d60d44509471f8e3e28141af8a548e3f0d641aa89fa8c0f1a4c31c905b0c0e28d4540871f154521a6506895706c227d2432c355259d0e461c8828906aa298a1c8c28907220d7c4328a530d260a24303914d14c208ac484821d068a370a1c8c391141d21961a68a5287230e441a68a8487230a2430386391d661a4c2dc85c110ca0e44541821d1b860d1448a4865988e08b416782ba8c0f0c844e289bd0c6e0d7c1c889ac864326f41aa835110c90a2614487dd1d7a181c89482d910d20cdc190817f11d921a675e912911da0cec71f46078c0e0b5c5314607939e0a24542834d10d2188c30348698d262a9c74a863910d60d1448f469f8caa151c33d8f6f20010a26144869f088e2ac2144c69f139e0a248948eaf06720b6434d86391ea2167432a85fb10d22a9c435c5db20fd21a632a886885132a141a68289139d1a7e54f89cf0d3e44a43a2878f2576247a434c59125b51a7e54f869f0c6e2a1234fc5f30d3e193c531486593a23b944d648638776357c9334861805e00c4170485fa38a471c0c8485d94be0b5c519485b93860d444d846fb86b20d544d445b59d7a3cec0bf923709de16d437d48599b82388c1738cf690ab0d342714851a62e33da3ccc35b03021e62422c2551f9520f6314849d070a0012407c2df030a0cba3f6c5f1250918de7d08a4d069a1a4c31b476599b2068c60b47338612192c33446379f4218dc4f3457fa29215fc40190eb094518de407821d0e660d3431c905b1f42453404b822b127630f455844e38eca0dc21c8c34d0c723acc2e0832d05be188c198914d0b7221140c3863705760b0c02780330eca1fa4842839109c6128a31bc34d0c723acc2e0832d0c46014c31b883d1d2d18de1a686391d66170419686230f4a1fb43f486370bad211631c8eb30b8216e47ff818b01360afc16182cf0fd21e9411f483d84be098433847338e66203e7d08ad48e67211441e8fa1069a08748da8eab0e662acc49f914d012e08ac61e473395960c2416b8ab112760d1440780770b0a161c3998add0ece419c7c68abe908b3e8453e483d9f42279a419c5d7201520560419034901b27641aa835f13d908a6077819504511fe601b80f11f091cfe07e91768dab05fc16c833b246e1cfc93146a3a3a60ffc36a46a18a8a18ec314460fa122165a303c6391d611666303860f0b3111d62cb86a10d461e3c23a471984b240da070c2570e31004e12480130db6031c006800f01c119663a38658828706dc17b81428fdb1954841861f0ce20dcc1b885950b2620e23f1c6550b2218ec338475987aa10fc895472f82fe1d622cbc72f0fc63d4434d859d0caa1a8c2f592691ea21a6c2ce8f650d463d842fa85968fd30b442eb87648fb328c41a289188f4b19542c98ffc8ecb18e482286730eda0dca3acc7e30e8a3ae2397c7e30c22030231bc1f906e9165e4fe8a6504720a72229c45307c6449a2bbc5771dcd15b60fc81f7010d155609a802d04490e562f2867f0ba60a0c1ca803288ef00dc01d803d00723394609841d19c5101e01b803d18b6392c20e8e4285e318f427082978ca619ca0d5c2df1065030e0d588c9080e0a5c178803d000a233c33e86530fda22b431d84db0a06030a178c2f11136101c14b88ad09c201e42cb87e90a02402c2eb883f0fb10bc614b88ad1172101c26d86570c7619cc182866f0b0a17b4326803b007221d4430863505ae0bc4399872f0f563a542b690cd073e4c2c4134407852e22c40d588d510f222542ee84070ece1f54406823110c9101e01b803d080d0a5e0d5829711910e8618b8315107e11dc29f432386860c8a14bc03b007a2b3a0d5c037007600f41d0905d116206ac44a8f3310ca0cdc1a688451d5222242ed87a504ee0a5a0d5c3a120ba22c42ec91b52636)) (q (ReplayFast.packedGroup 6 0xc4e0ac86e90625104e20991aa87a701541e980869127055c0f74891808e3202447c0eb01e2300a446c1130281222e0ad814f1a3122260a8815f198d221e08384828eab045c42b400b82ae1dfc26786e700161d541c4488582ae064c3bf81af23ad220e3d3909d0d911a8e1e3837d0d45109e2dd85cb084d220621891f710ff447409940b181e61ad436186d70d9e472423080b090f321e443f82570492379a43fc8791bae093470248798496096412a8dda90eb37a41248e0690e30b941748dba90db07bc7e380c68dd71bac2c148639e7202dc2f291be8a17142c1f2905090c3149420a881490b7075c25d48558562214612e823a861f053c17b801f234a0c3a41cc80f039a20a685980329047181c51d47ad8f86068c3d647e98cba13023eccd8925f506ae8418809229a06aa3e7c19b033a30423e1cc3110e11e766888d53036a32223c6c78d037e06cc0de8c7c8f1b22ac0d881af18fd004e1508012801b3f4c00680150d451dae73e8c6d07fe39a23b4cca50862385a3b2cc0d086231923a4cc7908623412289c25104aa36e2146c513051a208a0c7ccf518f2334c6648ce902a6063a352c6a5189d184e193893a8c130e4c01945f78bbe09cc1f685f70c121e143c687d5207e182c41446098c2618247874383870600ca3a2c35312251cbe26d8f468e3f041498e45078a0e416218fc34104ee177c7bd831e8a3f0fac28f471389b63f9a380c17102160e8a37dceaf1d2a0b6c1aa8fe88a13177c28446d584ee0d0474c46cba17e3d5a111c4d30945088608e90968033013c00c405f825a1b9c36887130446088402f800f015d082610482248d430f34365469f8b96170c22b46558072439a31cc15f1f89156e2ad82268c1f044c7e84607853a0c2406045d581024ad22dfc27705b205fc19287450f1e1b52108c6fb042116f6107823e8b6b05fc4c045b18516252a229cd6b19a20b9c6ac4445810a120a1cbc2d914990e46016813484f714646be421190b627320bbc1f702ed064607880f501d630d40e98c06831f0be4160414983320332068cd931c5e1464716401d803a0d3431c867b0cae09ec1fe82110d0201e480584d5062a0c5c1b3836907223c4422591a907be3e24222869f0d420e5c0c7814905c200a405d819108a610cc0f180d10775114e28781db08f2043a0c7c4d50cae063c260850f10c5112e26a865722ae3c040c784c10a1e357a222c385225a001493343918c7219ec2dd868f1e02128213dc4530fb6084491983911561084632b801d069a18e433d868100f2402c26a908f062e0d9c2eb8dff0c523c049798861062246a40c784c10f9e1a3c34f85750896111422685d304f608422cfc0fd01fe0dda2a8cf2503ce078407e808684230844142802705c1114e3ed8a3a8807014c1308086864334340c98dae851316d43ee8f90806b362476d401d8b6218e475985b90d26100c01a801d204e2a4200ec03508060c8414483eb0b7a007431c8eb30b721a4c89487450f1e48dc8138932806b0c842de801d0c723acc2ea845305b2195c01a4453880618e475985b9204e21d2201c321080616f4144801d236a0fac31c8eb30baa16fc2dc869320b624641a280ad151a165c37f87691d2210144c081c309aa01e4805850f0e02114a201c5bd0512007431c8eb30baa1a4c82d82d9067209dc89487430aa2150420180350f7a19542f689348aa324c4056817f249d0c8600e85bd05120fac19089c911e205fc19d92350e5d0c8631c8eb30b720c8481389cc8643154400e859f064223dc0bf8d6e8b7b15442d88a3112063b0c0bf8d728b63154431c8eb30b820cc2144c551003a18e475985c120b60a2438f85b1066228b22d8c90102fe0cfc6b9459f8c7216f47594035867200d22a8c4d50aa115fe3698629213206422a8c63920b649340bc801d1d6616e42bf8ef30b3e154414483eb09e21e443c78f9d0b2e18dc0c681cd204e181c48988f70e922a622a8c6390afe3bcc0bc801d1d661754349905b0eca16c43ce85970c1e1e3c30584f109460fac1c28a370aa2161403c47658b3e18e42bf8ef320b6493400e8eb30b7218dc0c681cd204e181c482474984ee3c4a38fc01d0c72416c14489b48e03195c1dc83ad21191a560e583748cd7317c67f46078c0e30cc6ca81a519b1181e42881a10ec9167e00e8e5a8b1f3a1473f457f8d2619dc31c86730caa163c77b87d90d2619dc31c86730caa410c1b844e386be23ea00ed1b5003910d64dc836112890c8696988f6803b15fc761801c80570a3c2a789da803b0c84015876b0c72416c00e8dc318b6393c01d8253086a43f423c888107c20f541ed83bd085e0a6c33b8e491c8a390c1b6804d1b3203bc0af90f100d21b6c3a490d9074a32ac1588df2886b0c84727863920b6007462d876b1b8615fc0158eb30b72409c34986951c8e138c7218489086a1c02271c3ff0a9e2aa41aa8a60886b18e475986950cee0db421a43218afe0c6c01586391d6616e4813869320b609ac19090fd0b3e195493487e91072138c875886d203a1c7a190c76b0c72416c00e83bd07ca0f8c1ec83df10d60c8433586071c4a370c7238c5b1c863914724825101e60ffc026837d02c21f0a303cec30afd0c86015887f07be164c1f183e500e209ac2c2857f063618e475985c10b7616e433d84e306da181c19092610052) (ReplayFast.packedGroup 6 0xa7c1518c86962732241508d5c962331e41508ce894ef4bac53b4b0f86b644a475f8610961b0404240478d835a1e34221851496170c2439b4001877e10c40004b07809e015422a46879e7a3cfc3434b0586ba37da15ec2a305792c0e8588c6c9603143c23c4a1f9532267c1ab8a1e95ff4b443484afda0320a62434c8691b5d0ece1d98032856b0ad46144af785ee33d2579c4d309ae4712434cd0d033e31ba3b2c1b31cb51d263a4819f0ec92196432835f10d12bc61738db895db3a2414f82a3194123267038e1919de385c70a8a4711910c3e7038d2d19de0c3c7074aeb9a0231840cc8d788d4b1a946774ae995d22bac0de81bf19092bae64681c11a252ba66578d3d037635e2573c84b0985120e080848295c30df41df83a695bb0f047c349fb93f633ba56cc24f1ba92b5e3d380110de5000602b86c300021ad436d875b019204cc6594acf98c6067c6814acd82a207ba561c117023604fa55cd0c924fd2ace6168c23037a3182554cd0119a606f466449f59ba60b9c68648e38242425a46fce591a96070465d48dd91c6239446f832711b921760c289f4832303e40c84397872e2172432c35110c9050e0a881428c5705943154aa3823e42122e8c2510ba11a7e0a7911a8b971a7c2e548ed8b8623b2446c14f11192a6e0b591f89113055c4444a9384ca0892163c04b058d01061f080409523143c8aa40cb81de032a070c0f901c1278e31a89e2908f19fc4234a8f985a0a2c6ad4a8b827206322e7d2c3204917163ed80bc88bb17142e7845c91d723cc475832711d12a262878455095e079a543c3e11503042c2404a7f83ba12ac0f14a6b9a1a29ac71b4a799c1e34b417b8e068f5315e43d44a778c52172e2e585c308b104e633f813894e719fc19488530c5129b63d386ed0e16224a3aace371a1a1d54535c2e71ba528866858e351c3a352c72c8d811ba2215e08a82e710ad1b4607986d08eab38dc70f8d831cb61d546a640139a9a343471b8cbd1cb6387c701814f05ee004a410c82114422a6c1a88a7e944320845104a618b72170415d4a5f856e3d6a453d21b114d25168ab81dc918b0d3c14088c48a1325b44a2896b12ca14244a94a5b901e04d252bcc77181606646454a4d856e0cc2502cdad18da06546c049b9940a26e2497c92f1355291e07680f9194926ae45a89aa946b03c40798e1880eb01d46cc49bd9f3601744de8cd2945f308c0cf8cc8912b09441258db4911f223c44a4a2d8346068460f4a139b02342c0cc8c6c941b09a43e147058e0a3662503c2090ba528162898e3893ff34b40db8e0e93f7067c62749f5830e27b616e803293d7486c1bb49e19b52319c0cf8d0693b3064c0d08d7293a7053c0ac8d32936b26d471049c58a2621d21bcc5d506f1223e07a888e91b30a3446c49c38332066c62d49bd833e30b24dcce391c423a0473b8e6b1a9e054c07c8794936b37742b58e16935738646fd8e2d1a8a26ac65b49b19b6a33a46fc8de91a5226b6173830e802703ac00949ab81d6054c009499b85f60be471549959a7a34a417a8d3292af092c6f8492f996e35f40dd8d448e3b1c746c0492b9b5a392c0cb8d80909f213c6ab8d1d037a3672494c493118d213e4278d79036e344a427c1b320e91126300884e813f112404f4927836232ba490c2551f0d245e9028e2089070f8424149159eb60d3a342cdad0d0a3602484cda91a0e064c6be4901903e363a3e7c7cf1b5923e66858dad032636022cac595010d207e67781931ac91096212848b0912109c3144425903e1092477c2b7222d235e0a988d6852b170414a48cb857e016414a48c982b21e5241ac8c9106a31640ca8d70906b065c46546098b76172c211438387ea18241c14829a29a203c41444a5865e20d4252833091db173453b48d785f2004a448c04911211f3e8018ccf032a30723e1c17506311eb63d687c30f9e309466548d586760d2452e48d19ee62bbc7e78ae903262bb2465c1a3185523266cb8c37033a355234fc4a70d3d229e46488a719b9232667c81a303423072453cced186d225e44b88a6884b123c21248bf832622fa463c16f20f5231616f8032918334bc71182fb1bbd22fe4498f070efd133e0ab84ce917b0f947c148bb807200f401b8c18913b227445d4891809a2242453c8a71982054c66a4879848a090443c489d81ea227245dc89d01f203c461a48b9807200ec01b8c12916f0bdc17389b2915b22b412882591b9d207e30e881e916b22d47138d3905f237d245ac8b51a620bd469348b585ee0bec6f1489985ee0bec6f2478d8f1a2262459c5a30b36099c93b48af809222ba44bc157112d22c60a8929903dd0e3e01d854f07960e3a457c04d00963492456cdbd04a638ca455c05304ba021a40cc819195e36740da8d3c90b7216c26048a981e6039c65b46a99dc21aa435385b90bf1229e0ac8157029e3452452cbb7176a18a2368c6e70da2477a3cec053010d08d610282348f1b1e343ce81b9036e31ea451c8a11d020f1473648a1879e0f0473b489d913a03bc07b8c4a913b30bc0798d8c912b225464880e7185d226e44d889d01e603b4601489d986a039c64a489b81de03dc0748c06831f1d240c748999aae326c0dd8d1c912f05740a88cc2912b03bc0748c048b230f7c1bf88030b220eea189c2550625222e6be8da9035e3512374c1571115))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14866808c61034a38fa054c4c5091214843cb86b70dfa2aac0d381a913a603c459f89df01520a2c8618c9e93bf276c32489de967f39746e4838f1ca122b65768e0f1bba0a946524749913622e44f0889510f61d246d241ed915a352c71a8e8303da3a32000cd431a7e32140008d4495e3266c6fc4a57891649fa501cc11167d27e609a84d3004e12f41d680de9357367469e8d791caa146450c49a984322e7a464c2191211208671f928f1041220670b8ca51c2a22046b248579cb2380471a8e1d18da374417a829f051626a2394ca5718a5063e18789ab119203e4394818f16de321464f8c8d10ae329a4d8caeb13620c3c5e3829f05ea27e450086871405232657688c8861f0c3c5788cee92532fec49488f891af352c7008e351c3a235c65d40bb8fb602ea4abc25912ad30760828c1c979b230417b82f51a452d3e31e913c8d432d7c5a78bcf0d422f3260ec8ef24b1306e49484be983315e47bb4c1784a60e3a463c4a9118d305668481a518d52cfe5ab84a082ef135c0bb41ed8cc607b258dd15710f92c1e197862306620a0c7ba8f2503ce2c1c06f4a579636313452b8255167e430c0458c2a98270bdc33191cc8c9b191c327864c8e37455c246914b0e3612f2608c0d716ae128a06bc48901ad303689082b88c3711a4251861b237d30260ac8c088fa305b43e848898cfe49ea374c8890dd1302e151905482871ad443d86ed0862394c0a18d4097d70a8c5f54c0982a63312603c15303d90dbe817836e980b296413e82b915ca16f2093c2df024d2c1e8a6880f25fe00ca1d9cb07076611525abc619097d29d632e84be8c9b193453a41ed85ee07b2080c10103aa2d5a601c3cd078239ba5f9c2f704e912b6256862896af203425e46e98dd22d5c0aa8cc089bf2cd426f8e790796397a5f8d0251499212e425824297db2fb46d383c91b3d2fb61e683c71b412cd61e68bec833f2bec5b9819f16692cbe0af8b2e806300c401683bb010604d2573c65d15cd146e28d878a9197446446542af855e0842406c43f09010abe19f834510190a1606f8285055d2fae6048beb192d2fb61e383cf1cc9165610f8f091e39137e1e483d11cc1137626f84dd010d164e2c9859497d7067c63a48b5879a0f1c72040a188f21e2c8848a27116a32fc78580a097c704047774b7186760d144dd42d9962a070c4e4869d05b21f7479d8ebd1fdd273657c8b708a37030458a81c30c8e0cec28d832713f9272e037806d0631271e0bf89cd138e1a1c4e5487190e233841718cf097c320bc2604bdf84be3c2a5eec5190d412df615c810323aa0adc5be4b15962a2b2a423c4d50cae216c0c38846947b27c451e8a4b0bee26da50aca1d13fa28544d782d717192f6e6c8927297b3125488c4a3fa2ae123425f478b8f1628fa240c3d509010b1e07582c697af45ec0604bd589322f12477c10511dd2f1e67a8d6d03323152484c9091ae52f160b5907a940f44bc13385e5140d24264e18cfa913f2f1448490b1113d2f160e6924d13c12f0e00e80c09783145c27f847915292efe1f687d8977b0d3c1b84ba98b0a2ea2399c6310e6517d62fa82731e9116fe1a285be8b3316648654bb98bea3ca25dac7cb13b52ece85880bb11f12ec663781a3034a36bc8a58d0c93d3411c4f44af195e2381a05dc0bb25ce02f25d7c02917152eb63e280c097574b0c1bb4ba9a0722b4a5d2c2471f5d0ed62ef8ec904e61f543e683b524d529466108c5693d329441a289e895cb17f415f4a4f8c5a293c31a8ae4974349fc8a38a04973f366462d81951ae51ebe6368e4b034a342a1d7c5fb075e164c9364727a4260dda274c4e90cdd1bee3d78727155516b637d85ad26192e761a7837297371f6c1ce87f4971717945c54b9781f607640e989bc972b188c3394b918c6a230a5c5c39b17152e3618488109717190c9284b538c422d4a02ec05d1fe12e1e8128320970b19fc4634b7f99f636640c98d7296fb00a478582be96f7403c6c743218642360a5bbc9fb1b1d2c965928e4a96eb123472548d781d6235a5b7ce0f1a7a32bc71588d71bf12db68b98ac696c723bc05e42c181ce0b025b0c1b121b908a66a38dab1afe395c71782f704512d5e44486e919b52d5612582551bb9109e0028385084d029614180a496a71874313883c96a3020c03d8480969b3dd4849427b84f6355a5a5cc390a32319a2c7c58f1b5d1d963b28dae968b02340488c0c967f02440df90c2967b4454198828307052cee1ef84029673496c0148f14966f355c64d81bf1b3908a66a3822918d12cce17b8816836b32b469d81b51b352cc658b8ac680070bdc0014b2f82aa2cba596c10716592cbe0b08d14965b48bc15b90ee96570d841ad89069653020c18c4b279c9636b40d18c6c964b36b40d08d0a96433b0c48c49c99d8627241a28a3091cb23ec98388e4861724f41854a9d928218fc47b4a23953a28cc1a18a5091ab23545114b198432240c49c833d12310c2e14e830b133d24f614e835506c22602222c8152586111418c48e591ca0d7448948eb868223aa48dc91b163224f23dfc6470f7e199a18fcebd0d6e0c7a587cb0f12312c7e2e6862710a63d6a22cd121017648bc04c84588c27030448c8613121d2c766c18c6f0332343258dccfd1aea066462e4b199bda250258bcacb151a0c9c5334b159562118455f4b139626) (ReplayFast.packedGroup 6 0x54c17b803704a209d424688b480b3004c0fb8135004e40bc00040138a1e14140008b9d0cfe0dcc00984a909a6135c24d8059228e27ac194927f084a13fa02cc50f14fe4ab44948841172d004e5ce8373066e402c2878505000248cc02c81850172004c5638ac915961bec55a40b98a1e1414086849b1dde2d4409a87968027143c5e08b9d00b20004009837324662a5406880b900022e741b980d52092004c4f0805903ae225c0bb842707fa076402b832b065219fc805850f2466050c168818f092a0e647789231115622843a4418f85a20b3c80580c11e46128c88c86190982015442082c3105e0ec411790770b3a28bc2b88b6e8287030451e8477061229ec4df85f714c903561cd8643094502e60688427152a076444d83fd00ae0cac19481d70cfe402c77b8499092e020c036814d0baa29cc7789119058619746238f0510d6137c06a80c10b3a02e483b40d59b96398c60b8e808173015c28c8e871972162c0a140598002004c33f900b0a1e141491981ad255a26f45028281163e455c24c849709fe3c545c5822903ba0ff459787f723123d6c31182df098241ec5f180830baa48c406a92c509be00cc4d5837b00b247945b68e6a80b309ec0688b4b112a065468e9077180d004e4f581051e7244844a2829480030164000837703f2171405c818f00b200041bb8371002607e426985c50c820d3405c81f7035a06440e5885f2212091437e868f091236cc11582bd061d06462e28b1c80270ddc02c81f901720dc47ae868f000217140fb8013031f072458e40138fb61fd432081ad097a02941e98f4d163a072c009400186e20ddc0fc80590b8a02e40c781ad039a07ec0e987db0e52122445d801d0182143c91984a708f207441a68aeb0d4a2f1c44f825503222c540e1878b06b20c9c18682cb00022ab4395418f80b21f6c1bb81fb0a1e11e40e881d306e207e41a68337003a02e40fb92330fea02a415c8c4716763cac40187e9113e167458a8289038502a628784790a36227a052c4bd10061fd202cd00b07220ddc14281cb03920dc405280b903f62ef40c3832b09fe47540548f1f00b20afc572818f01ae2a1c21640a986ee07ec1428bbd09fe0ff41b883290cfe48cc0e58057039205e419b80a5017207a40d6826f098a134c2458489018213248528a770b3a117c20a855f0b3611dc43c85f10aa208bc2ca8649061e02a4560455195da285c25689b489930ddc1428bbd0396072405280b9035a004c51e859514d509be1bb81fb050a13fc0e480a501722d5c25f84a30cba0e6c1374477942a27c215ece5b197a0af46374285850a0e460528e8a850b02945de828106ee07ec91980b909fe2e2c1c88a591e3e09f414281cf05720afc5728c05045e17ac87a8477098a12bc060859d126e192455b44778c3e364477e4391977a0a041bb81fb014a13fc5c5822b017207e414281cf163a11ac14a8a8914d628f214aca5f0c3e44f2142cbbd05020ddc0fd80a509fe2e2c11580b90ea909be2cd8bac831f29d450140d99a1636040cd8e4a814b402c1bb81cd177a0a041b881d103a6143c05c81fb2466029452c8f1d180a0ae402c861f0c4617f478490f51e9a2e0c51085fd0bd613fc06c88cb25ee494a06cc3fd066e107489e84a7137203042ce8ad314e227742ef920115a902961bb81cd0172029450980a506ee07345de828103a202e48588b8b04562882052c37703f648cc0e681d101722ef4093828106e20cdc0e9850f035a13fc5c5822b01b21a945e382551362014c1fa80a510960e0a06cc0b906ee07ec27f81cd177a0a045c5822b08ee0ff40e881d30a1e07e40d691d514be11ac20e80210112187c111913d0ada129c12286f1018228f40c78a1520662aec45189d301b2015c7c280010de61e9a06cca4701d632da05cc0b906ee0a5432081f7026a047c75881f925e2455c1b881e704de0364745867b0c8222648059157091a1c6c25e83d9175909be978915703ce19ec3208899026a009c016900b072227e42a882850cc208ac2cd826e850b19ec8ab868f147e12343108285097902e61bb82950cf6190444c81f7026a047c758802703f21f6c05c8111005a402c8ab81fb2466143c46381d313be203414d82b900b223b4773823f17061a447788245092e1322440c15317e5132626f886b11221322378c8811c3113260d680c1162e40840c882cb20aa1cac26486f11cae38bc5998d469133151c32e8bc4901b0a541bb81fb0a1e277c0e988c703ee04d408f86411d621f6c088802d20164bc48ab9233035a146c73d8e55125e38b46a28c1320663a0214ac37703ee04d408f802325e2455c0fc81fb167e304433f8b1f14b23d6c5ea8c1b03ce19741c882951cb238746a58e0111320a7c4fe4295a2ae123424b84ff097a203414a4bd586ee074c28792f1182207dc09a811f1eb6170452c8023163e19fc59f802d035a28f45ea86fd1c3a095471a4bd5a016030424c848d092e2f54928865d142a166c1c88aed2041304659f837703ee04d40889157035a0d3c10c8c5b1c1a34dc71280f1009209540a98e4b027e123424b86f31c9246747214b6f85ee29f259fc37703ee04d401391d48723090412180810721231e33d8493091a3fcc46349df8fb611e2494c4a9091a2fe4494479789a6216c30c90f904460e6427f46fd9c3a32ec63682bd1cb1)) (q (ReplayFast.packedGroup 6 0x67c8d48489092a11a42bf40a9819e134c01081d9039a000477985050a22272c96187c30e8e19641ba834f0fb602a206fcb771172278445180e115b24152067c0cf069e19ec0008367004244240ec8ef30a0a144423487db0c8215fc32e9151057202a2067c001004207342e780c79de60162010c0c709aa008400080c701be19fc093850504f619fc32b8317003a0da41b392ad0f9e23448d484ff00f2103c800839315ea043c06788c484f7000406380df0cfe049c32b80210f5a05c40e8832f062a07e430f8be10cdd049e0b6844b00f1037e06f80c70042143c000801d069e1eb40e881f904f5037e063800102da01e4225867b069e08645e940c78042000406380df1396049c1a686bc824f12ac2548b1f04fe049c28284a7052a0da44de4295967a13fc06c427f89262e1206fc001004209fc1b480df017109fe0638021137a0084463848d069e20d2063c001018e07441b4827f052a445419789cb1072187c3118f2109810a5613f8001018e0da41b681d302e20084288831904be0ae448482af15d509fe063800106d205c40108a5b01bf0004842802d152614141b4836d03a605c428785110632097c15c80df0fb61114146851b0422395206fc2191c7e0a3410840c7804226f4287800122ae421401380c70f264b0c50d40c7800205b48428027018e09fc1b380210a1e141433d864122ae0774502868f13be22740168a93092e159c435811f0a224b0c3e8831901be137c122825f05363df492580c11de2167458b88af0f924b644da427f863209a41ba40c780420d3c4d440218042000413f83691d5642c2010c50f0a22031c253827f020600041b48a4d0586086406c810306d2475401090b102e2448421084d315e620c41368659219e18145e88bd3237d031e13f90b10fb6000413f91d500522a4c0818369149a0db485880890586086406c83fd224206b47f5841d195638fc67d8e0d1c92370c7238e43054603b4063815b079a093c90e86da84ff0a5400e8295058609fa166c175063201f42e2429580020a543ed82cba58602f214ac2c32242000416592c3017a29fc14a42cb85860d3c01842c3800206b48ab908502da02ec33a802723aa02dc083831909aa01e4225867f069e086480e86a0857f061442391a8857b361c6d8824f071d09ee340827b0f4a175a142c26d1652169213fc505137a23e431e84d5227a13fa13dc65723521354929426f9356395a117cacf1b45088e715821b85f637a20f9c1f3257e355a0f9c197034630b20f3cd931ada065462a41cf81ee47ea0e1d2f10f5d06468068d92831f485c02c4177979a230469a82f91bd505668f5882f0ced02964ec819b1aad01660098074806308645bf4013945a30e40d28cde8003004c000803103f6134429d84f700b23ce443440a187aa0f6c25d86190445016601881fb0026134429d84f7000214f48ab84bd07aa4c0c21f81e480630004018836b002606b402c80a50392072c90d852102b202840c28bb081430dac919821901420abc439913482b338946558d3718b633ec073808b05ee1e9c37a86f30e761b742e891bb0203370c6238df2814b0164000803106d607e400980a5149a2c72052c031000201641b580b9006200040098059014a073c1b58f39205e1f6c01482191e2a38946558d731fea370c67d80d9022a09440ac813108d610743738e470a92390a052cf2506d607e40f3912112122bac58380a183ee0dac9198219055e1f6c32086930f822104111848901490166000803106d607dc0098a5b13923932018c013000200c402c89eb10d101761ea858e80b326f45c481e28063402c91981ad22ae0b340f281e1205e451c77b84bd097e04040418081029a19742c78f05158e41dc27a81f30e1e3f242ea929b00620eec2ba8edf09be2db42658e868027143c28280130fb611e400080591e7219041a6836b003a19ec91980a1137a02a444f805d03b223b40608b150f1615fc323865d20da0b62050c50f0a0a004c3ed84790002016479c8641069a0dac00e867b2466455c463817702f2076477b8073023a442444d8083010201b42ea803305c23c5414d88ed04fe3bc431487e90c8a08fc78282c31e5616e42f5839d01420b6472a8dcb1cf632dc6a28e631d0239b4129922a82ef004c46391570a1e14143ed84790002016479c834d06d6007491981dd140a08a43fb849702ee2cc45a5819504f505de6c98d1d1aae36745f68da91b4630e46c58117007a03cc12588808287065c66940598002004c3ed8f39226a17041b981cd0662016405cc9c9121101660008013003a1f6c32091350b820dcc0e6833103ee16ec287850508f21f04349867b2466231c24b8bc52296226425980230b360f9c420851b10420abc72a401380260734000836b03f2016405c8a4d13ca242205cc05900260734000836b11921414000801306d6073402c923301b213fc0e881d30a1e11ac20e8219205e38946558d371ae638fc72384071c8600a460480ed022e0bdc4e383c71e2a289c13a821b1b85016600981d103a600041b581f903ee143c2828a5b026a00b4088805901722a1c24d84b91dde43d48ed83bd044a1fa4435823f043238946558d371c7e316c4ab80e7110102e602c801303ee04d4088802d00020dac52d81d103a6086478a8e4b1c4a32ac69b8e3f18b6391c6e1849701ce) (ReplayFast.packedGroup 6 0x38d40548e83023a058402b8d0b18da387465d8e7d007222a412a83cd18150476908810f0e6a2a041f981d50a26352c68588df135a3742054d2f10a5212a405484250ed6208a051c03106520cac000924104de047477b8ef31f1e062c0518187093202041bb85d5089219fc28a8ef11012180c4308456830f09bc77b8001023a3e3c8a38ef3248200c4195818683db0b5c4f14187810208940a6808306ee175422491570002145472c8819030e168c0f6427f816625a44cb894b133a0a740cf82d7102109ee20a8409111109be000924100620d3493f84ff171608a47d180c1016625a44cb894b1332067c3cd422f8cb6206c5ec86a684530cdc0bc8213800202cc4b4899d0b32267a104c8191325050e6fc899b1a7902663ed8098814b2dfc052814319bd07ce04180850631078e4af894312c24a5c4ae41939b3a34040c98d7883c32c4c588829f0546064c64740a9870a001405441cb882e11e20cfc60712d1043e2208a80817300a411240a98952123a04cc6410cc2417a018c001031a02a404c836d06ce033c054809904d20d9c1b681050172067c05e803120b64c0438f40b98152041404c836700020db40c68515016e02f4013908512561084018867b20b6187460e86030e3d00c6000818d0061026604c81cb000202a41b5810f031a02e204cc0a90396042400090ab01323e8c89080b7056e0b4c01486010d81026600081cb01520424400836b2156043c0c68515016e0adc05e82d3005202643018f1503c219ec82d85e70c3a174a0e5c10f000206344de837301520414109410f8152000408781090129043e1b9810f04120dcc1a7868f0d1a12348ab81e31f46043c000818d0395078e1b9810f0002063450280010a2a455c1b9834f118e061c087818d0d1a1a3c0e5c49704f6079c11481cb18e236c40ca8d84821f02ec1a740a983c602a40878001031a426c4de41e38152421408f81f304fe19040f141f3815207cc1b4833722ae000413f87db118e11143e88515030e063411786851116125c59a830b04dd09fe1a781f3815205b4000906f021e00040c680cf83e62e7a054c10f019e00040c680a8819f09fc03d8135023e0dc41a7864103c6033a14ac95b13321cdc4c040cf84fe455c000818d06ee03f457480ce85131c7446b427f821e00040c6827f015300045e380a915d509fe000809506ed09ee2cd88b3250236cc120c0830aa908be2ce899f05122602116c94912a2251c193894c841300040c68a04821f043c9618209042717141a7410f84120d3c087837684232ba4576830e841300041b8837503cb040c95741e38cb648ec40d41e1a24200041a7821901b22f4c5e88cab1ae634dc7fa8421237e06ec301850883bf05b433a831883ab0824796822c8397198c060419f82da0c620c3c3b90fd104e64be832712e1035e2208b2c819f030414e899f064e2602054c607053a28c41a989688043009c842861a8003008405480cf03f2000418a887d00f210cc1ec803e819f04e400080a901ae0da40678187101e42143d74187800202a410c80d706d2392a06bc0d70273000405481710632099412f826d019e272c1b4869306da008432091350b82298409c8eb10662188c42e81c90d2a0a34261837f13b6245c57689ae827302a400081710632097c1b68a6104ca033c1b49233051a08444e48e3e81af00040548171063202144e581fb06d204e4407914d09fe035c5408335030b20a40c3803281af02a40fd800102e20c6409c802109fe033c1b4914d1716203c4e5836d033e072434a818707662b9c06b8184833f20a41c984a4830b0004132826d01520db41b48021051a2ec472189db1b86153c7274139800202a40b8831904ca097c13680cf010a0db41b49233004208641468e3f04224a2496282b90e36072c48440cf8152033c087c7db2161033e054800106d2040c5f880a900020da401082191c9902a609c80a91742033c054810f000104e606780a9091a00040108869021f007416640cf819e135405440cf800202a450684d1021e455c09c80cf03aa26f2067c1390152033c5d0810f06ea02a42588051091629cc1a741398002043c961915700422e1a087c0a9021e067c5d0410f821e013c054848d0272026c34a80a90002122c269817525860c644188265069e19fc0c2885306520cac27f8213095a0e0a0cfd121021d04e60108320821f00840f240dfa352164421940a98002008405480df1de621a206fc0a9137a00848ab81e0815344840548001019e40949268b4f2585033e01081e28153008400091571de644840ef4021815200840008ef3057e033c01080a9039a000477989cb01be12a43e1826906ea295c53940df8042000406781cd1de649fc067802100023bcc0eb80a9033e043c1b389cb2586141427f80d5227e037c30c885b1dde00040108ef30152033c4e581d7033e043c1b3850509fe035489f80df092a0ff40ec81cd111e1ba40d688cb050a015c7918b7713c208bc15e84df0eee030428c8beb08ed037e28284ff03b20734447832b0652075c3748853030e061433f81391de2128c32e88910f2e0e0c207902b0426037c12f829b0481067e83086410fb61fd47588803024f188c260410f800200840e680c7019f008405480011de6409415f92c2815302a432b8021039a0004779801d069e08641ba921b114e))) (q (q (ReplayFast.packedGroup 6 0x78401081f506e1008630e86210ce62fe40f1861d03c216ec7598021084e13fa0f1c00d0a4e08420f0c6210c3a0784114867083c3091c006866d0eda078c0f08bf884df00342958bf683c312340f04247a1e60032114c369001900ae002854517a23004584802b172508265e88b4105d22e4a0f1c6210a8a151c30e81e30ce107d6336886703be00141c28545148224c2038c86700e107860ef865f0c42189c30e88a516822f24751831280e300141c2854500e1003626a800c80c3148c5fe400d9ee20184006915b03be24b2006cf71001a018631085450a8e18743378b232061003630e86210ce60034137851710ce197c002803d0a8e152c8ab8061041245440f081f516f22da45d28b6a83eb077c32f8005007a07d47e5870f1f923f345c782471745003628b800d203615142a382750d5e08a481842758cbe145c5c080050f462fd2104c9a7041109be00283c707922f9a006c00517ea0f240ef865f000a2fd45f78b41001a2c22117c0b311c108a61de81df0cbe2fd45a0860f16b107c633881f106e1088e08181ed800208020f1c26715bd077e26a86210c3a19cc0ef86210c3a19cc2348ef31ee21734313802103da007448a40218c4218743378005070a170c2dd802103c5077e0ef807f1ff2406a0efc1df0c4218743398001255d084630e86210ce619bc25d84e71ff1077e0ef8bfc84132de40aa8b4283c3012c0248b4683bf077c29181e083bf188430e8673041205b477b81de841300141c2867883bf17340ef86271eb5077e310861d03be2fe4291866f09ee37fc05e41e39bfe02da0efc1df03c607b42dd8f11069d07b657c89cd15de06745ad41e38a0a06320f0c62509c22d4a0efc6210c4e189430e85270a5620f20eac10511de02f205ac98d016a25ca038ca411d4e276a037c07100de44c20d5c1d70319066622184788323265417b821a816b25fc1938990812f025c6b3829c812f0a74952898080d7110c58640318b8e11e2001c06b0006173431380311eb6486c9018bab204901ae01880030146025c0358699016a187c82d8190816b19fc97483330b920a0c15b88ef23aa4b1a04bc06b069a00c2035c06b0146000c0188a4d016a025a0c9cb5510e9064685880bd1e724b1a0c5c34512d501ae051803103160a04001806b00023e8c06b841d084206447b390ab044a168c0c941918062000c0c580a301ae01ac210841d1f460a04000819106ee2a4c0f9902b0327158c13f41918062000c0c580a301ae01ac20e8e9f050200040828f1505a6297c135861f0aca09fa0c5c031000601ac19b80a30cfe0004890828103162a6c85581e502060dac400822516c62ba42f58f0b16fa271410881e2831700c40358003033210842068337000207541b38105031619d428a880905a5062e000803100d6000c33f88ef0bd6108420680a3224206440c981c303162024913418b8356062c0f141d580060ddc0ef8377014600c4140800300d60cdc33f80012242064c48081c325862d8c2f58bdf181a07840f141c3966e06e40d98c8c833313fc03540b5816a040c961836e80d70004051806b0006036454d892a80d700c403580a300063a7c0cc902f06d61754013813511f10666018800300d6028c74f82811f46090c0009121033207940818801051106661bb92c3016e009c84288f881af42c405e8f39175501ae00080310cfe000c05191211766145406b806b0b82107c3448f5b0c3e129c24e406b800200c433f8003014644845d9851501ae01ac1f9842303322a6c7b390ab020647a47b68a5e8333000447c915709222a5410440a38006480c051418793d6422440c40a38006173c4f540038146000c0188001033242ac0e18031030e0cdc1a681ed025207520f6c001030e06641b48003033e2f1a0ccc003006219fc0cc8f750f5a0cbc30f862305be41ec842837883cf126483d41d58002267414e894b12d2067c2ef81ec833300040c3800303320d9c0cf81e6833300c4001834d000228144de828106ee2a4c3e88497245a09fa0c3c18722ae000c0008199012a03f45744199830e455c001884e830f00040c390ab000600c40cc81c39eea426c08e8370833300c400081872156000c140822506d20dac5e386a515d6070c13e8f5b05be3de45548ab30332344c54788b71ab5070e1b48003006200048558281044a0dac11d80b310ad06ae0d5864b0c9e268a0d5c9770c8e25ea0c5c18b03560c241af896c835725544bd89791772251a0c5c95d134625345dc89a0830f000c4de40c78886408a001c0030147189c2e68031065a0d345fc84ff084e170c310800107fa1a9c0028515085e10ec2278be4800700c400080032482031c7b390ab0316028c8308fa10b4a1454833823f2136061c1f4811d82120b4a051c0310006028c063818b000242ac7b392f11ffe13fc84d8187021220dc10085d50f66420c28a861f023a06aa0c5c18b0fcd061e0018370818f000c063818683173e3c16f9082830f000c1b9411d8836128a054c10b1ddd028e00181c3164e000e0188001069a0ca40518f67000613fc054822f0451043e440822304e902a6087827a8007028c1b580310152419422887e706560aec623842f000203f4624862b0e7e488c1b48e591c6a3a0c2898c6d1a9639f473980f3000502a6051836906d600048558f6725e200c4194867f1cb2) (ReplayFast.packedGroup 6 0x296c36f413d827a0c84627413d81020c5c827833303f234b40a982450102021408581ad068a388413384031b72377417c830f1aca045c09e86f50e76174467784971c390c3e0d6830503f24bc41874345835a0c140fc8d2d068a359453c92f119de00048cb4345835a029c0fc8d2d1c1e045c0bc8c131666386c37784910dc633bc35286c8866738540228e21066600040d681f91a5a0c1470e8a79068a465c088914b19dd0d161828d2d1c1e29e46099197066b386c2468cee8667020418b904e808b020418b904f03f234b40228117022635949788cee808b06b40fc8d2d0102021408584031bba0be41338db9040a00dc0a98049027a1bd437787150e761fc42e8829b19de4bc409a8d65004e023470786b1054a0df465280451c2d0c867f58e1c83f30c5c0fc88011c3d07e61908e0f0656359407e810303f2329435281bf11c10c8686481d11c3d0c5e70e8333062e34b402884c50642063a195c12103923de218bce1d062e38642928e1e862f0cac70d83cd066a329418b8d8f0366387428b818f00aa385c88f847e86570cac70e4335862e3874027832b031d0cce70d832b8a46387a190c5271c3d0c5e70f85271c390c4e1fe83ff253e313a186d05719490c2e38686e30d910c061e58e20836706cc4ff42fda242313a178c3cd0782386c2538e168367412c0d9846485df04548d741b3824235940d98e0e85c3448465240b9817202da16cc11321da0b9c97642a384da20ba023c11705f604f2011c08b008e03bc01b80230e2106e60dc82a300410b5e30185fd0ae900260e082fb001246ea168c0031b050b3606b87ba8587063c29d40138a4e148c00942758cae09d215fc18f0a710af632b863d01550abe7d18935121e23c43288543055e09dc80988fb0be208cc3ed891f0bc20af41f585b6857b1aec39c8f9d05f90abe7d08918802303b42188010853f148c0c742998eca360a144c25f20f107561298dc2831f13e4009407982fa16d2036c18f0149004e3c18012806b048481490110591004e009893909ee01b4009c4f7000200d403c80130a4a06346c1817d02fe260a002c00503a9079e00281e685070014503427f800a41ea13dc005170909d60028a8a813f001404f426f800a1aa2123c00510c508c600283948433001425b4213800a17e20f1c0051011062e00282988257001478040df800a1b4a06bc005224502c600285d281570014314403580f2004c2928001015602c43dc899d006a197425d83b108fa4c0c5d540b1800225d44ce8035816205f45578a7b07d600d2055cae300f313dc00080130a4a02ac03c80d7031626247a1898a81af267c0be8a4f01ae2a842bd878f0fae4c644e840d7949e05f44f488c280f32c6c06f80788157004c292845f0a2e11c423991371066078c326818b1312035c4158827053a067c06089690bba0fac3ea87d30c5a0d2416b87670e621de433382ef05da3ed420286690796094c09580ab00b5078e4cf801308e211cc41981e3156108461aa891083eb23dc764890483e30df41d3418b84220302009c4f7002502c62f68ada8027004c29e8505045d01b60fa891e802707c4009401b8036062c4a7401b80022332009c53d002602c40368497069e006c3d6406d8162004c109849700d9084e33f8505092a0862009c0b1249a125c0bc8013042508a60208f5a843300142808657201601e425b8591098106168a681848423191c3168ead24890826842811f065d02c67a380b103be14f2058c0b1123e07c40fac93b1e863cbc4928f910a0244dc49a40b1816207c6281853c816302c4060862d03e226244cf85dd20c63d0c4c58501226e266414e80c10c5a267c7a9876f132e190c4b4819f09460d2416b812913c507c605880c10c5a078c55892450c8e3ab20f1c17d018218b418041e18c3e188c51f84a281631cbc05891a683bf02cc4ce40d783c22622058c0b1045e14f2058c65703be18f4805871302da035c058829d127a08643b9864f03c6267454b8ec1157902c6094899f15c62ac42ee80b083c72d9c5188981150a05f45c841e1846225a20efc63d0cfa194c1788197800a1362058d00b060a0e5c51189e3146628ac0bd80b081af001433f907a81631a2c21440a19dc223ea038cc2900df001407f8afc80db035c4de40618e8a2472029c5f31249010630f8b9480570f840504025832a2d82006c0830019008e02380b0804303a4436400d810a142a002cbf9001a00143108786800b008c002800d00de0082011c00d0c421e1c0068523226500365fe8025001a008600280030045003603084f90d8a0104010800d232600aa006c0050a8a151c006859b00e100ae012802a808300842348761000a00948bf8b8117a2065c5b240258a8a00148634023800a45fa010c4690b9a189c0068ef31229003600285450a8e166c8b44005800a0034310861d004607c2002c025000a0e143048021009e01042e581df04de20143ff87fb08c22fa2012c00d0082008424681df0a8a008c012400d801a008402981df0b8617341b59017142e1fba012c0250ac1010630e86210ce6008e010806d004600340ef836910ce1fcc09a82088043008400681f502e6078c0f086210c3a01041b841f59ee2078e00680210216078c1f085d683c700340b8802102160e8c80d402180420034310861d03ea078c3b6867083c7)) (q (ReplayFast.packedGroup 6 0x2edc70781dd054a37740258aa3057a443a025c01706ed01160bc80171b1e03a40d68cef12020114023c6e30e1a224a022ccef002e1dfc6c7403b800207ba011c0171b1e121436b870b01d206b40008023112633ba011c001002e363c24286d70e1603a400b8d8f035a008c5668d2c8047005c6c781ad02c6008c703815d03dd008e00b8d8f001606b418c84d503de057c70d40179c3e07346b281d3194a02440fc8d2d022e383c0d680231c36489437986dd002e386452391f72376303c0648e171bba0a6c21787a91c3e07346b281ad03f234b408b80231c36489437986dd03a6329400b8e19148e383c04891bb1bba303c14d803a807b000449d403b9c423b3410f8db8802f06b40fc8d2d1c3e07346b281170046386c91286f30ebe074c65280910092002c01d83bd07c60f6c1ea8e151c2e00f41be81f1002e15a44da8203047d00ee70f810b035a07e469681cd1aca045c0118e1b02aa383c0e98ca5001607dc2b6879d1bba0ae415282fb0fde00960bf84c6804707e46968e1f039a383c0e98ca5001606b40b980250076042c011403b835a387c0e681d3004a002c01d80550ad900ee70f81d31c32291c0fc8d2d039a32940d68e170de208141e08ad7092233ba012c3e107ba0f5c37840238f3a021c6ee82b9054a2122005c03b060a0ddc00582651ac9002e0058d8f03f234b408b8e1f035a07e4696803b02a604fc37a8715008e0c14122808100fa02140e984a7194a383c011902104ce100c6dc8ddd054a08d2011cd2d02a60c147078a7923962cca005c0250046002c20b8e1c8017012c65280e900ae00ec0ae8025004605e402382451c32002c0498e1d103e1074022848d0179002e70c83fd048a146470e8e1b083a38541e3848d001633ba05ec7811c36384c265409381d23f5411b404ba2420092022c417083a38640e78e14804b008c1fe8179007606b462780251b1e2dec0ae86cd05d500960ab8c4f0046011c01d8245035a32940128d8f03f234b40a98117008a1d34379826c808b011470c83cd1c36129c70f4045808a38542078e1c808b01141804025994a015c627802307fa011c01d824500fa06b418b815d004a45d4065842f08c6120470c4023808e00ec03e8085035a0c5c0258ca5027a008c23d843b1c3d008e6c7815d02f2091403e8e19012602f46c78c4f16f6008a11bcd2d096a387a09ec04b194a015c0fc8d2d022e04f48588c4e827b00ec11b813d1c3108de0738037007607e46968153048a06b404986b50dda09b2049c3c70125012e023803b048a06b418b90570eb2313c70c8037146a012c6c781f91a5a383c0248153022e2ccc37991fb1f0a024e70a83cd1c3a122470d404b808e0c5c3ac8e1920ae313c1228e1f03b634b417891c2808f06b470b80470096359411b8d8f007607e46968117061e1bcc36e830d189e38740498feb194a47dc70c430d9c3a012c6b280370076385c11b8d8f03f234b408b830f0de6054c023807d010a0c5c1868a3501ce11ec65283218886387a186c04d048a3e141e1830c861f07e469681ad04d908de0258e17009a00ec12281ad02ba08dc627900f006e03bc1878add1c310c3e0d6808500fa091401d8e17008e012c6b28237189e403c70e830f194a0c5c9078e1e861f03bc01b815d06420c3c70c43218782008a187c04d062e11ec21790c50db61b0c409830d877e386c2448e14846f011c03e80bc8097012c023807d21c208dc1328d8e846f313c077803b1a5a0c140d68a79000222c2025c1f900760c148258d8e808f387470b804d007609140d6804b189e00dc11b8d8f03f234b40a980471c3228d41e08f8504ca1bcc6b2811704db2ccc7074047807608dc6c781f91a5a054c0258c4f07fa385c2078e15008e039c0ab8ca484cb073470f42378096313c1fe8e17007609140ae80ef046e386420787951c2908de70b804d035a0f04065910d1aca1b5c11b91c90642329211bc3210ed1012e1fe8e170076105c20e8e191c2a08dc0258d8e846f385c01d81f91a5a054c0238157148d08163b4815783a6387a025c15d01ee011e12287948077020403e80851c0e20c4132826d1bba36e47108205061e363c0238237068a38641ac8e1700760ff470e841d1c2a245c1be838b0eae1d3c38a875b22220e9414d842f01f61da201dce1904da08dc1328db900fa021404088311bba3874122807d21c2359401d815f02ae0cd201dc0f70076012c35a86d7148a0c321acce0704da011c11b82651b7200ec03e8085010220c46ee804b061e363c1a28e1901ee09141ac81ad00023e1a1acc15102be34b42578e1a868b011c0428317196a387211bce21062e0f3c1e58e191f6e3852023ce07061e363c62782651b7200ec03e8085010220c46ee820504da09140d68e0f046e32940238d2d0617076c70f4047835a091403e8085010220c413682651b723774102803b061e363c6278e0f046e32940778e2102a20c2c70d8ecd0de6011c199cd650643076470f430b82a2383c62780ef04da388403e8085010220c46ee8265048a0c8467789fb061607ba190cdb90076012c2488e1507963e1437980471de6359211bc0ef1bba012c710808b054a46ec36d8717224a08dc17d89b51a5a12bc70d815f0f110c3e0fc8d2d04ca36e403e8085010220c46ee83691dd2383417d800111fa0ba46778ef31aca) (ReplayFast.packedGroup 6 0x786022801d0c6e0a740f08fa10b3a41842cd834d1d56453411580c10c5e161c2f6829d0f7e067c3038361147626dc71e8dc70bb20fac1438e9c83c318dc830834d1d56265c55383610b2e0fac3c784f102fa24c2022c34d0c8207cc022826b04ba08d2022c1f30cf6190432e80ab05be0b741a69061003a01140c283b703c2216c26984d7207a05a411d858083c33dd49608330808b41840f9867b0c82197405582df069a3aac98d801d1f4208dc11c849d0946078402283b90a2908e632e8803046213042ea814a846f19ec320865d01560b7483081f3069a007426984d7207a05a411d8235a59642e20f9c67b0c82197405582df069a418400e91350b720dc432e81f3050a421485c857d04be0edc3e18b9a8463200c6b49050809714440c6804a845f14140f2422592ca0c9c4b14221a2ae3dfa102c5010975080e12984ce83bb136c0ee4019877200620fccf7511f5013e31e900b032e0c42019c04f006502e602780b883e3013c14f41e5809e0b0a0eec04f057d004e0278012831f013c0c74185809e06120ecc04f0e01073e02785928367013c26e41a3809e13a20d0c04f0741065602782308327013c11c4189809e1db20bac04f074505be027884282d3013c4204157809e20fa09ec04f1075046e02783f4810f013c77d406d810e013e027880b000220b2028c06d1649013e08d804f00a22ba2092c5f3177d046e0d68ffe81cb177c1fb88fa81a743e4250849f0976190c401403b8ca21fb2019c12513da062200cc97520ce0f947a782610cba17ec93490a502d2021c00c8455248e034c3db4019a14a05a483384d50cba17ec93483e51e9e0984043846f003240f4893845d0c860fe41fd803b0156035c01982dd152103261dc84fa817b17942af40b98a4e0a7a02ac15d01ea2112025c04b00aa13f405c80bd055e246449d851f123d02f600e800281730074049c00311c102066ce89271af101563e080550a2a012c3208081093a128498885e70bc6200c00e8003219224b446e80931ece48441b480950b3e1a22049c78d1529020602a804b09aa000c06089031276238458788f080ab190432d90410d21012e025801d000608ba025c34d0d31011613d9180807712c416640238c321272005c6eb025d00260118d8f03f234b4004800b1aca06f4707400b9c3e38740118d8f03f234b40258cef029e002c92083172156011470b803b0216485c2949223255e313c70d8ca51c0e039c1e182d9044a36e201dc0231b1e07e4696804b19de053c0058317031a011470b8e19078200ec07e912120ca1f9c9578c4f08a209f47038a3505760b646238db88077008c6c781f91a5a00ec004404b808a385c0118d8f047a1b6424b8e191c2a1da4189844e808b00240118d8f03f234b439f803b994a070470740098046363c0fc8d2d0076386c0aa800b062e0024677816b153602548278c4f01fa386465283cd008a38341b48e071c1e29e497881351aca00bc08882c1102e304c21787690de638848de81930e99011618b800b0046363c0048cef1536313c19b8045033a4bc46b24045862e002c0118d8f001233bc54d88d90046363c18b800b02d642ac2aa40098046363c18b800b03f234b40228e0d0096313c0d288d911b60b9470392af1dd2039407e8ca5011600246238ddc8097011400580231b1e0c5c0f28370808b008c6c781f91a5a044c01c800b062e42ac01d8e1b06d2381c7078a7918262ccc40e8e210dea1bcc39d85d11b72011403d80b90016008c6c7831706d207e453c8d2d0226381c7078b330dea1cec2e88db91ece313c0258e1900aa32941908b0c80ab008c6c781f91a5a044c7038e0f16661bcc36e808b01ce00243f58ddd0536087a025c00b0046363c1b481f914f2381c69681131c1e2ccc37a873b0ba236e437986dd0dde1b8c396803b1c36304c710803902aa01241e680f31f0a064c103804b194a438c6b287e705360d9418d818c8097022c8dc87eb1c2e0a6c60c40458dba002c0118d8f062e3d9c85581f91a5a00ec70d81550092413c10091b31c32039407e8c4f079a32947c2808b23721fac0c98e170536081c60c403b8046363c0fc8d2d00160c5c0b98e1d008a381c82782011c3203f40818ca5189e123467781131c1e2ccc37986dd239200ec70f4045862e002c0118d8f1c3a123467781f91a5a07941b48c4f1c1a0694441403b894e1da2011c00b036623840228d650046386c70e848d13f600ec70f4045809603bc0748044809738740118e1b091a06cc45f8cee808b0b846274023804606cc00588e08047387c0f4800b062e01146278b7b0346008a022ce1d1c3e00ec6b2881f1fd6386400590c91a5a06cc5ee403b80160c5c1108cef0342008e706801f8006005e31e82748017008c6528333002e363c00f8c4f01de002c70d80451a5a05440d68117032a046c912400b802e363c0058e19008a34b40d6815100961c3407b803a8097387424686e30046329400b8d8f1c3e07646b2877f19dd007e01182e08017005c6c780451a5a008c652800b035a00640b7817519de381c707801f0dda1c2c56882fc808b008c1858ca48047008c00b8d8f1c3a1234677800101d206b470f84ab14da34b2011c0231aca387c0eb8d2d002e363c70d815f000203a40d681ef11621c2c53c86ed1de61e9c6774023808a008c0bc80bf002e)))) (q (q (q (ReplayFast.packedGroup 6 0x56725848d002a407424b8e431c92316c0578e4d004234dc6cc81510db232ac382808b01e203ec71f81b91c1a043425c80691dde391207dce4d015e3bcc805800281e310bc21d91c910fe391200ace4b092e390c62d80af1c9a008400a83fd07fe391c07886d90e0a2c044c940f1815e033c49640159c96316c0108d371b32054400a926f1ae500562468e49092e390c1e48e4d004234dc6cc81510db21c1400a91e4815f39340f88e4a802b005423f408781ee021c72340a581de07d462d408d8ad637ca043c0ef01d201bc62d8cab08da415a037cbd301ea03bc0748e0d18b632ac82b80fb081610640c5402180423932033c9c31ae501367f589c2806f14c47254021895600840e88037009a316c07380f301e232ac7238e0d08860ad429690a30a2900de01b8c5b009b00840378e4a806f00dc25a8e44806f019c7128e4902c20f0c01b804d010e3e1437380a51ae600840e890e3219233ea043c0a51ae6023404380671c4a00840b2825504b200fc7068e4f00b205bc72340a586560082033c02103a22f4c10c861f00ce021c09081ab21be0cb2043c02103a2432467d8d7301b2270c037c1030ff9019e0338cab004207444708e3f037e0cac6b94067804203f43fe8e4a80b31a8c721403f9c4a094403740219b3202bc02c84ab096a3924722815f009a0f0c8ab8cfb007200fc052810718b60084033805a80df058c6e140219c920f0c0268d9902be2f4c28b901d1c960084037811519560ff420791ff1c861b3c3a9808680433664724901d1c4a33ec0af8009004209543fc92230dce438c6b941159c4a33ec01c8e491f7e393c94782590b5d041e01f8e2522ae33ec01c84ab1c9212d472283c3009a36640af80af00b2041c28b901d22be392c6558417242e35cc08a81b1124238347df928f1fa1041e67d8e490786041c6cc40a5807e455c67d80391b3202bc0a380a4820f46bc31c8111022a06b484b8d72807f00fc0c7810711c635ca083c10722ae33ec2558e49096a39141e1805905dd041e01f816722ae33ec2558e49096a39141e1804d1b3202bc02c901d020e392c0ba8417242e393c6b981150396002412b92d68397059c08381751c9e33ec59c82031b85063e01f84ab1c9212d472283c31b3202bc02c81ad0a1e141431c8e4b0396407201fc16722ae33ec2558e49096a39141e1804d1b32057c0578059031e06b40eb81db1ae638fc6558b450c7204540dc901d1c1a00fc0b78e431c9e002c267858d1fa1063e25580591b32063c80e90891ae623840d890111956009c8f7418f80b212ac725818f1259057680e8feb1c9502be07b80ef01d2391c62d915f1955029671284ab1c9212d472283c3009a36640af8059035a18e4490901d1c1a05bc7c382591c9d01668ab80a500b2075c47140558cbe000a010ccab1b32389401081ad03621c147268d73095639246cc8009006e095407a9029096a391440980550d9e145c80e91ff07fa2052010c08b014e00240ae80f503de0084386829b05423ef46f980af043e0a32034c1551c86393c1e280370092096c70682610b06454c3a7874b0eb62b8409985690ad6162c2178df304be01a2130c0491c9e390c0aa825b1c1a13141e2803704c21d6c3bd84cd251e163435a80ef06da3662130c25b1c1a0f1401b8ae1026615a42b585870b1210bc6f985af04bf467c0738caa84b70f1401b80f104ae1afc35a85af0d8e1d6c2c1858715c107d607b80e91c96391c8c78caa82c7389412582591be6156c72740dfa39232aa06bc3c3079239141bf8e4281ab393c2bb82070ab209845e9811101be035c6b98d37015616f487291a30ad21ed47248e45048605c40d78d98816f1b44871408786fa0efc1c4407b810e020c03d85e50c860e6c6d990390b46139406a408780f61794321839b1b6640e40438dfd171600a405b91a90801053645688fa819707d44a0408787c611bc036407b84b6123427e85e50c860e6c6d990391d960ff403d83e308de105c043806d029a058c0b58b8b188e097c33f8b49069e442458c8bcf16e62eec5cc8bcb16be2bec12583c90195097e765903907c61794321839b1b6611bc036816b010e0fcc14186030e4d01ee1cd8ecb0bca190c6d98dfd0aaa01ec5d780b684b71794321839b1b6640e41f9842b1f16041c05b83e3005249c42d14055809a0f0c02a4243a44a43fc570420d86fe10f420891a30af208341c080b0807f09a41ed810d007d06662988c48818f0ac490c406f8332031c221841500dd08f631e8219201508de4968237000610da11bc01d2466264c496817d15920bfc11b829b2466264c496850d156a15ec3c88f9d06462a340598fa324aa299c5628243160908de5088ee5046e08e6001892c846f41ac508412d83f60792032d23311c1001600284410395003e024825105ce195409680650dce003c12d42358a66063a0f9c2df0155078e1f981e283c334340d28c6e808b418400e80450b360d3475586371f4219340f08bc303e618bc2ce85ed0b0e3e443df87e10fbe1eac3bc87a10ade19941cf84c5046a08dc8418f750c46216a11bcfe10a82283c4fe89af0bb2154c17a87bd050e38f211ac5410d9626fc53185db07d617d20f9cbc3008a41840f989da8457000449641f3869a3aac31b8fa10b3a2a9c2a185ed1f220fac2f087e10f0a1f6413881790661) (ReplayFast.packedGroup 6 0x54c01240118cae4022005c00b000a02946cc400580162f4c0088cab01da039c0758e4718b63834726852d000a392a008d1210016316c0798e471c9a074c221852d1ece2c32005c0111c9200a465580211a6e005467d8113001600cc370400b804234dc00a8cfb029e044c0088e4900b6145c0058e47079a39340148cab025e000c32f84cd0ef600ce37680372449002e7268029004234dc00a8cfb0226053c0058d990e0a0144023400b80b6145c00580a91c89002e01f802900b6145c0088e49004234dc00a8cfb0226053c02483c31c9a00e4021810b0066390c005847907fa116c363877d0099002e0088e49004234dc1e1801519f6044c0a78fd12226002c1fe858d254e393a021c01519f6008469b870500a2220a01fc029004200447248d37007e39142178cab002a33ec0218ad70e0a042c726805b0a2e044c0a78049007200cc72181330eba1d6c371877b025e013602a84cc807300e42d7865f0115010e0088e490786391401fc43b1c9900a60148e4c80670f6c034402980b6145c0088e4900520ef41e6806b1c8d00a602d8011008639140268e47203a074c014809b0fce06346798033210500a607e80211a6e005467d814f007201246b98059085e448462d806300ea02141ef80671c9e036c014803f0d6a1d6c11d808d075100fe037803e80eb018c00a8cfb004234dc034814880b303f40108d37002a33ec06e90af21ae022462d89c300b2019c0668069848a00fc0b8806c80cf0a6c0108d37002a33ec089814f007201241ef8e4f01c238341b682b1007e043c71f404d802239240108d370a2e488c2218d73009a074c86b806b18b60f6c1f18068809b005467d80211a6e366402880668087016c008801519f6008469b804d0086366480e92231ae6019e0d788828087016c026844d0a2e03f48f881d30e7e03748d68c5b215e35cc04e8be3004234dc00a8cfb0226053c0248bd31c8e392c03182d70162106c40185570aba010c5ae4063804234dc00a8cfb029e390c1ff80b6809b0044026901d002a33ec8f8873f00cd0136911804c80b7021c0088e49004234dc00a8cfb0226024402d847f00c606b400a80752242393407e87af0a4e4aba02dc0870122004472480211a6e005467d814f0072012402d8e25002239240108d37002a33ec0a784cb0ef61df437686e3111a0c1c8f14091802239240108d37002a33ec089814f079a0f241e883c301ae391c7218e4f1c8a01440ec8e250122050437786e3015e3fd434f40afa356104c20787ae8123008469b8bd305f208346f94087802239240108d37002a33ec089814f17a646bc09783cd07920f441e186e11c8e390c7278e450dda22341068df305f638fa037c25706da3832031ccab006f070471f4011804234dc00a8cfb0226004428b80371b32021c03191a1002200dc00a8b2501723932031c0371b3200840578d36806f00dc008ce4d00c6391c0108d37002a33ec0a780390092004403780cf02e61f9c0e691f9195603b472591b1031a49048558109008a002427f848907fa390c1e3823b1be6092416386bf22020a32037c0631c8e008469b801519f635cc0378d9901ee2212037cd7300c6391c00a8cfb02e601bc0488223138502466b980211a6e005467d8113029e04bc8cb86e10dae1be447081d3195638fc04880d506a2060a037c02100de34da008c0211a6e033c0b98011035a03646b981bb1e9632aa06cc011019e05cc72580211a6e46c471f80fd038232aa008c0cf002203640e688e081b3008469b801519f6044c0a78011025e1b8436b80cf02e60a6c0318e471ae6035465580fd0a6903560768c0e8023033c00a8cfb002235cc06c89c3020600040cc4011819e05cc0318e47039a080407e80111955033e0318e470042033c65587050021033e0108d37002a33ec6cc80f70226053c03a8047015f06dc71f4075802a448403a408b80062d72008c0211a6e005467d8113029e129c09f8e450de60f040084063811601340108d37002a33ec0318d9902e6042c06a820080c7022c6b98e4b1fd6316c02680211a6e005467d8113029e06bc09780630dc20ff436b80ce809b35cc00a8cfb009a0362045c015011602bc085801519f6008469b8c4901ab06b444140af804234dc00a8cfb0226053c057813f0dda1c2c6cc80d515a2316a06ad2171c95033e1f0888708f2120c62d842f01bd02be010870524463932045c05102e600048274047808e04ba037c1bd1c7d010e0ea8e4e802b00549788e4d002a022c0218e451c9612cc00a816b17a6079a021cd7300de390c1be80211a6e045c5ba8e490792055400a80af244a11fc12186ef0de61bdc363875f0ec6010c1c68133099a0ff42c3842f08c2393c723810b254d02be00a80211a6e06b40dd809501fa32aa045c5271c95005600a8b751c91005600a8e4300df125c7254015898a3664726806f002a008469b81510792022c7068105015e033c712816d01aa0a8c0ba8e45203a0df450c91e51ae60ff487040d59c9e094c126810080df03dc0748e471956110c03740cf802a04145e9825904a2092c7278dc31be6081c1598247044d022e6cc80f5015e09540458e24815f131400a815d004234dc6cc8151009246743c083c90995022e12b824f0492370c6f980d52109005662d80151ae636640108d37035e033c07781511585)) (q (ReplayFast.packedGroup 6 0x13ac4894049807e240c02d88f101823b243e98731068e243c03b8049042a3b2c498405b8ca6409c0508fa30bfe23c42ef8ec904e61f5449285ef1269016627e89391232016c478805900c9016e006893a80b309dc1a081810d160aa4192878f0c1a1f5c403400d801a2464478890f0c9e016c01f85df1e82018c7b4903900b2161402989231e8a3ca43658179066e07e2031c03f121e177c498864f0d3618cc3e5813b0f9a138c1b08e9511c23e4434e859d0326014a02dc90f11e2003448c80c10c9e00fc31685ab215218540bc82811716240c5c68930807f13f449c400d89fa003447a803f00b611d43ee8ebd2472244202dc4fd001a084201fc4fd06362c62006c31b0d3613f402d800d06aa018c1a08825007e11d43ee86b700b22ed2031c35505b6193c2d6400d80b60c6c27e879911c2242c474800d01ca42d43e68e9503263e44486405b89fa016c18d800d0d0d016e2f986d511e101667b4807a805f136c096402187fa00840f48059004207a402d8a048047190433d827f005e0f6c011405b8f82000402d4059a49a02ec47c402180b2018c05680011b02011401040639b5a4bc402c80a700be0d343d7405f8002063202dc34d031901661fe8b031b5900be09a802f013101560c680731a36453c24e404d869e0132025c503009500ce22880328037000400d40498c620e1a021c67f03e5006600c9136807314bc11a4025804a0dc201bc1b302b100ce07f809e805b19f4137402982360652012c00506e500367ee89c114ba0ce45144005806e00941b58005001a00a41578911008623f2014c02500520dac1b6802d0b52017c001402d831a00941b58005001a2a9401c802506d6001400682af00590096012803280870d1c474402586d60014006804900860092023c86f00aa0d24984404386da00dc0848029012a0dac0248005001a006c02189e9008e0d8c02a90831eea018c05181e080ab28041a4886e809301141b58005001a00e65b88145136500de0008033801a243a016c90711fa0cf4488402591aa0d0c705400d804a0424014800d02d607b2012c36b00520424006816b0402296c0198025003a01143094025801a05ac014810924660802007c1910285003601b836b06da0014012800d03220cac007819b1ac20bd46b6400f801e0db4012800d03220cac1b58005005a00e47ba84e3008a2a7201cc5a9039a2a92016c36b00720012006c36b000a0ab4006832d007100361b6836b001e00dc08481f711560ef4156825d000a06b4311820f00c616f44288569001a00b4407818506620dec1d581c9039a39d43a88d4c805b16f4311861f16321a4c82d82310fe900960078025039a396a012c03706d600141b68e2b05ca003c0d68049004a168469e402583a2396a007c03706d60db4012802d229a01440028e2b13a634f40a182ad10a20ac46238331195e37249018c61008e4924073800e80a30cac02c402d80523d9c016803306d61a4c00e923080670dac026402d821200a41008165189200941b5836d0cee00cc016869306d60db45248b1900a2311c0bb402da092016a012c36b02120db4012802d00aa002c033832b1ef2009c09180db065e37a46b68ca7063a21da033c36d06d60094016805500cd017e84f865300be0a5a033c21b1a6501564288007229a3e8c4328a1e805b0dac0058025006e0db402a82e91b7e311c78a8de9005a0bec7bc8d3280c7010430f862300bf0624338405586d60db402a869b00be10d48a68f751e2a480c6df828f18a901561b6836b00c600a469982fb1bd20ac465381c112da41ac7728092804b00dc1b582f700aa0094172806300ce45347ba90a71e2a480c21a8d21051e308a033c055006e0094172802900ce41ac772800314620d4c4704067804a00dc172805e80c70cac7ba901300bf017c1b083531465017e4b2835512d9015601b805505ca009202ac2f505ee0dac02a914d10de2144031835d00be25b2031c9f300bf2a941958d2880ab01541a8835312a50156504835d12c900de01b8d0106da0bd467a403799d200dc014805f00aa340202fc10902ca07b202acc4706d6001401b832b19a60c741b68cf5055a0cc467382e311fd00de6808cc906da2bda019ce2b1cae198c72e4029805204741b591b503fa00cc9788135023e0cbc026403386da09ac839826306d646d40fd8109009a015401981990016010c3d780368087480c526403386d60db40fd8029236a0974026810900663db4196832f056e0cac3d7804280670db4131826b20e600ca02dc0511491016619782df1ef101562d4909f241101464388858809b2c6400540499af2066c680404798c20694680404391f6238414e899506ba2bc201fc91b11d61c8a014c36b236a00a201cc9c9164100a60128109059e07f4014882f03120dac58c90831eea0cac0934029859e07f40b481fb06d604241b68025163245348418f75214e3c54195861f0c46480c97881a3005200dc3d78033817200ca01bc8e1153a00dc01c88e911ce23cc1b092a280730d1c924836111f900de47a891106c24922019ce370f8a27d452440298212066429583dd1c6237347338d491a1231ac60a82e3051e017a012c36b001500568908d81002a3962010c17f109900565098a0518da067400a816b01fa00048ab81351a96009c0888369037a036c71a829b05ee) (ReplayFast.packedGroup 6 0x24b2003c0071dca0302003c007018100ae0048007000648cc33e80050b7217fc10980632436003454a810d0061001e9198fa300120d9c01584ab000e018202ec4ab103100ae14b86770c7609ac6f782d280130014004809100560a644c9402b845600261b38005058a01f401584d51c6e017426980850012067a02ec4d700570014745858f012e00ac40a8b51082a078c013402b812e00142c7807d02d20174864802a812f0d9c002858f0baa05bc33b8bac8123001404b822b1326024434b4097800a41a4115899280bb017425e4067800a019a04acee5000501663c1805713123d0c4cf4039a016134432b8205075a140443e803902ae077201cc46d00720162048c09b1ebd013627090bb009a0682046c4d1045d022e32d80a081133e5c7ca8ec4807f00fc0319029103100fe0d685d5243203fc5d3884e80130024002803f0531021e79d86b71e3102160b4837681034224977901080ff36b48168e5880fb00040068e8a80f73b24478404980360122026c08500fe04f41f190868017002c02640798016077a03bc00b175101d600589e480e7002c564406f801623d2036c00b1271017e0058a4a80b7002c53440578016267202ac00b14f5013e0058abc8097002c50e404580162b8a01dc00b152d009e005834e803b002c55740158016275a009c00b0a02004c2828015003a009c195906511bd009e0138ab924fe1b6440c4027a1ae061a00ec00b0a0a00540bc85030a02009c4d2898f003a04944d040278a06140428280271e6e1e3c3eb90c11295009e4c883ed09e21e3c3eb90c112a10056005803b004e004c6a58045001600ec00980271a96360408b80151976145c6d680e922de05448f040459b02045c28b852d0a5639f474183cd08fd00ee00580270026005438e40278016004c95e800b0a0a004c02f8165000a002429684b50956145c0ff80270cbe006c73e867701f2073c7418e35002a300c061825502c2015c7d740278016004c282805f0a0614b40ff8165096a1404864814b1cfa009c09180dd1ce632ec509843114be02d200ec00b0026195c5fd804e8017002c00e40238be209e414d831b053a025c413882b12d20b6c11986510c6a0cf43b88303052a0a9c3a1874102a6095439287ab0e060aac39e803b023203ac1e28bfe80432064071884e8017011401184f909a214dc29f87db0c82002c82e805b03f6015401080791af226241ad8a848047190401c84d10942134401c80bb004614b4025406986922382032c4f708da4a0a030c00f0539016686480d28097198402d87db0c824c6c02a8a048047134427c85370a7605ac011400d801a007600e800100b5007602d8045031a016400e804a80b301640228bc300161f6c09c405980b62f0c022800b00b208940308309003a000c00583fd0d36007411680ad1c6e0b2c63740619786002c02c8045044a191c34d801d12de016c2df822c80b3016428f800a80b3016c022806114aa0ff400e800303d626ec056805880c3002c76887dd1e763b5402dc04500161a6c00e86128017002c032893a8017002c030805b00ca2b2a010c0b90041016e03289e70c6e019454c833f0016016c000899e80cb007403282af0c6e00040c6807905a1019600582af00c313e4010400b8c6e019403087db0015012e0be82d080170abc0058a8314a600044be801d20ba000c0c6906b02fa359c6bb400b8c82002c34885b90095002e000800b00d2261400e84f914de0634001806c80d30cdc0008bc3003a4174001818d0f8e41ac034806d12ce261c585895880db05fc1a98d7680d325c44fb817f06ae35da005c693146e0cec00540658c6e01943ed8a8480cb01843ed80650c8213e42818afe80cb0abc000854d1786007400187c720d601940008bd7144a259c4f78a3902f61e7a032c29d00ca0d4c1a8895880cb3c0c4e740618fb62ac2025c04b1d3501666d790b118dd003600684fe809307fc0fd88e1009223940308369000a05c47ba827d00d2019402c831880930da4005806d229a240c0248d0105d22a4c6e4406d86d246d4026406196560182034cf7504fa41e2033c2b90299018e0e1808080bf432447c405b9daa2754748401b82e2006a028c34b11c1011e000890280370144901836900a24bc4033801d00de016c02382ff0016000400d404780be019a00dc01b0cd6011c4f4405f80a20cac1b4806f00b600740318001000a0a744f2805f229a0164549807700ea294468f80b30b61018e028836900c61f9a033c06f0631014603380fd06d201a4005800116320144574801a80cf019c034836900d901be039806900dd01ce1b48073001501de14e8a511a3e01d41458a0b135d01d67048d2b05f63762039c05f008a2792023c361008d01be18a92c306d2002c036c0011632006c0288b4d15d101a61b48001003a0c648da90aa80cf0da4005405b80b6018e000800500be09f4032831900c6016415c406580fa0a22031c001000a0c6400e80fd00c6016c83c827d0099016e02d831880c70c6400e80590099016e00e8f7500990166002914d047608fc13e8f7515ca419407e83af00d901267798208807f486434b400d801a012402c803f120623dc31f84fd0196016c49f87d30e6218d433f82bd05aa0b745c58933087208741c282f3025246a202dc7d30ef21cc402d893300ee244a02dd0390b0a))) (q (q (ReplayFast.packedGroup 5 0x22f432e820b01550026036800d008a0154223804f0002015c007800906a60d7401d804b012a1aaa007c00905221e44384807303d605f432d81c7018a012c04a8f26801b01b4000806d001201cc02b817d03d601541b085970f1e1c1c2bd8ea5038e0714027801d017e04dc00680791cb1003600c81b510fa01dc8558f670b463a3a004c009002601b2004c00909b6017c3c18657005e079402b81ff03fa401c024806d044200dc814867702fa099c229400980aa1e0c02280090a02017402b836109a207940248e290c0e017a004c05d009e1e0c022805500ae43343ee8f3b052201b2003c903068e23c2002c6531dc20024002800d05fe144435385ff000e2602002c2ff0a22194c7708fa3000a015c4ad80231331001e01090af031a2ba2002c6531dc20bfc35385ff0a220034003800506d20082003c00d05fe144432986a70bfe3b847d18025215a001c1ba802d1031001e01290af0036019a002c783000a0bfc2888fa3000e0dda006c2ff0a2219f411e400985fe002425585110ca61a9c2e48fa3006a020411440098f063e8c17f8511001a001c26a92550ca61a9c2ff85c90b7200141bb800f1eb6187c33784c107b20022007c67d06520af2006c2ff0a22194c35385ff1f46427c5528cf309aa19bc98784c0801319bc26090310aea49c2003c4d506d23d9c85584f30021001600a802b035a001c0048367000a009c0078063003e0032007c67f035a00cc2e08017109e0a047ad84ab10aa0b7c020814b001e020c0354017818e488c00b800f800608e449f890312260c2400784ab01a10036006807e802b00540188005123200ac0d68a8d127a49f2018c02b035a00240188003120600fc060806d11e24a54308403180560d9c002803080a7240c48783611ec21f7435b807b00d900c60d6803104fa135402080171eb500fe1b0829c806700cc038401580560d6c0028d9d007e014c00a81eb00dd0056029803f0029014e002833700560d6c6ce803f0fca016c0f5806c807f00fc015835b066e3aec0bd88f0807f00ac1ad8337063e1f74044402b807e00240308003005601b400480c10a1e191c001833711e2014c7944061807e00ac0038367058a0cdc02e8001008e23c4487863500f6177c32787d522761c842d985ed202a16743f1893080bb0004036403f8056001c01e402b800e0cdc02b802b0b3a3ecc4cf402b807e0d9c01580c10fc60b1402b83371296265c7fb88e112d20a743ea821d0c9e1c8479485b3052500fe003899e8057002432f8092800f002491980070cbe000c01588e08063175401f402b8cb61a9c9199013088e30a400480070cbe000c002805d0056) (ReplayFast.packedGroup 4 0x262c0008065001226244cf800d1316000414e8013018218b42f4895b09a2140430181e508b2067c02488e125ca252a009c00d131600e4000400d80020034008c1fb01190036006894a801f00247fb84ed0015003600485df0002004402c800f09ee17cc00992010182195c847800d2175004e0288008802300442f980090bbe141401780c124020d1c02340118f0600f2007c0010f06267a006c157009900060089233002200540608001002e24ec00080090c5a003c009800d0d05004e3e987cd0ef23a5494980090c5a4bec7c885a70b3a00645328733098a004a007c00f0f9a3a5497d8f912592167400cc50f0031003e00487cb1bc2003a00bc0c10c8e185c53e40158022000449d8001120613540068001001218d4009c0091e821a0c3e68e951f2216743d889248023002400880870fba004c4cf86871f22262c4cc90670b0a006400489691296238404780030192265a009c00912d2111c4c5894b076a404c4ad4011801201a44b4400d8012003471d400b9562002c56a400f9476002c521400d9dae002e005867f0736190c006865723523da40958197059100360058ecb2072099c1cd8643001a128c007865d0482168a007c39b0c86003425191570cfe40e483e80430156130404182dd017a15cc014400d8cfe3b2c81c82670c86)) (q (ReplayFast.packedGroup 3 0x3c3e68f6b000224ec1488abf000a05f4752806515610016003800d0006003c3e68f6b0012000449d829102fa1f5c37f86b90fa61cc43ea8fe111a6233c56581eb1f4e3a941f784f109de069c0d4851d079a03cc233800b07e2182c30a848702b61dd443d86e50d661c64098821705d9000e22380030012249447885f70115000e0038009000a030455587d70dfe1ae43e68f6b0f06196c000817d046e0a4475281eb1f4e069c0d4851d08be04a405384c5000641643e386ad153e2f6c88c849521ed001e03a80070011003600680530001003600081ad053a193c1b090bd001100060008011001a00044c58507001a) (ReplayFast.packedGroup 0 0x1800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28501 : (runProg 6 (evenMask 217) (s28501,get4 s28501 0) p28501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h107 h109 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s28501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4022 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u78 78),(R Z5220 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1943,(R (R Z6710 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u117 Z2847 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4374,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z5525,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2081 u120 120),Z6910,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3158,(R (R Z7842 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4787 u78 78) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1365,Z6006,Z1365,Z1365⟩,⟨(R u107 Z2432 107),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3458⟩,⟨⟨(R u45 Z615 45),(R (R Z4975 u56 56) u120 120),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1698 65),(R (R Z6346 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2663,Z2663⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,Z5311,Z889,Z889⟩,⟨Z1970,Z6754,Z1970,Z1970⟩,⟨(R u121 Z2936 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4542,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,Z5662,Z1135,Z1135⟩,⟨(R u106 (R Z2185 u105 105) 106),(R (R Z6970 u64 64) u128 128),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4853 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R (R Z6098 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z664,Z5054,Z664,Z664⟩,⟨Z1771,Z6426,Z1771,Z1771⟩,⟨Z2716,Z7463,Z2716,Z2716⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R Z5402 u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2011,Z6800,Z2011,Z2011⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7743,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z289,Z4698,Z289,Z289⟩,⟨(R Z1180 u95 95),(R (R Z5839 u56 56) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z7038,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3352⟩,⟨⟨(R Z517 u43 43),(R Z4903 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1509,(R (R Z6166 u64 64) u128 128),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7273,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨Z722,(R (R Z5100 u86 86) u91 91),Z722,Z722⟩,⟨(R u4 Z1825 4),Z6506,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7522 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4297 u56 56) u90 90) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z5448 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2032,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2032,Z2032⟩,⟨Z3066,Z7806,Z3066,Z3066⟩⟩,⟨⟨Z332,(R (R (R Z4747 u56 56) u78 78) u120 120),Z332,Z332⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5870 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2280 106),(R Z7086 u95 95),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3412⟩,⟨⟨(R u4 Z566 4),Z4936,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1572,Z6270,Z1572,Z1572⟩,⟨Z2608,(R (R Z7331 u64 64) u128 128),Z2608,Z2608⟩,Z3647⟩,⟨⟨(R Z754 u95 95),(R Z5186 u86 86),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1862 68),(R Z6642 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7579 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R Z5231 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1952,Z6726,Z1952,Z1952⟩,⟨(R u57 Z2916 57),(R Z7643 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z175,Z4409,Z175,Z175⟩,⟨Z1087,(R (R Z5538 u56 56) u120 120),Z1087,Z1087⟩,⟨(R u106 Z2173 106),(R Z6923 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7849 u46 46) u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4801 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1398,(R (R Z6026 u64 64) u128 128),Z1398,Z1398⟩,⟨Z2436,(R (R Z7167 u46 46) u47 47),Z2436,Z2436⟩,Z3467⟩,⟨⟨(R Z646 u78 78),(R (R Z4998 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1734 u42 42),Z6362,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2670,(R Z7414 u95 95),Z2670,Z2670⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4106 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u90 90),(R (R Z5325 u90 90) u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1974,Z6769,Z1974,Z1974⟩,⟨(R u121 (R Z2945 u105 105) 121),(R (R Z7702 u47 47) u95 95),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨Z236,Z4672,Z236,Z236⟩,⟨Z1153,Z5697,Z1153,Z1153⟩,⟨(R u107 Z2221 107),(R Z6997 u46 46),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z440,(R Z4883 u78 78),Z440,Z440⟩,⟨Z1479,Z6110,Z1479,Z1479⟩,⟨Z2485,(R (R Z7226 u64 64) u128 128),Z2485,Z2485⟩,Z3545⟩,⟨⟨(R Z676 u46 46),(R (R Z5058 u86 86) u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1790 u43 43),Z6450,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u53 Z2722 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2018,Z6812,Z2018,Z2018⟩,⟨(R u57 Z3001 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z303,(R (R Z4713 u56 56) u120 120),Z303,Z303⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5848 u56 56) u120 120),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2261,(R (R Z7052 u64 64) u128 128),Z2261,Z2261⟩,Z3359⟩,⟨⟨(R u107 Z532 107),(R Z4907 u86 86),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1519,Z6184,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7287 u46 46) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3611⟩,⟨⟨Z732,(R (R (R Z5111 u56 56) u86 86) u120 120),Z732,Z732⟩,⟨(R u4 Z1833 4),(R (R Z6530 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4306 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5492 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u56 56),(R (R Z6877 u64 64) u128 128),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3075 u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,Z5958,Z1305,Z1305⟩,⟨Z2287,(R (R Z7106 u64 64) u128 128),Z2287,Z2287⟩,Z3418⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4948 u56 56) u90 90) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),Z6294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,(R Z7349 u46 46),Z2613,Z2613⟩,Z3677⟩,⟨⟨Z758,(R Z5192 u86 86),Z758,Z758⟩,⟨(R u53 Z1874 53),(R Z6658 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7587 u64 64) u128 128),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4039 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5294 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,Z6733,Z1962,Z1962⟩,⟨(R u57 Z2922 57),Z7661,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4490,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1097,Z5576,Z1097,Z1097⟩,⟨(R u106 Z2177 106),Z6934,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3205 u128 128)⟩,⟨⟨Z387,(R (R Z4811 u78 78) u91 91),Z387,Z387⟩,⟨(R Z1419 u32 32),Z6050,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u107 Z2446 107),(R Z7179 u95 95),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3472⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5011,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u106 Z1740 106),Z6394,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2694,(R Z7435 u95 95),Z2694,Z2694⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,(R (R (R Z5336 u56 56) u90 90) u120 120),Z919,Z919⟩,⟨Z1984,Z6783,Z1984,Z1984⟩,⟨(R u57 Z2950 57),(R (R Z7727 u46 46) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z250,Z4681,Z250,Z250⟩,⟨Z1161,(R (R Z5704 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u107 Z2225 107),Z7010,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3319⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4890 u56 56) u78 78) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1497 u95 95),Z6126,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2493,Z7242,Z2493,Z2493⟩,Z3566⟩,⟨⟨Z707,(R Z5072 u86 86),Z707,Z707⟩,⟨(R u107 Z1799 107),Z6470,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u53 Z2728 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4257 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z5417 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2023,Z6833,Z2023,Z2023⟩,⟨(R u57 Z3014 57),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z316,(R (R Z4718 u56 56) u120 120),Z316,Z316⟩,⟨(R u96 Z1216 96),(R (R Z5857 u56 56) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z7065 u47 47),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3376⟩,⟨⟨(R u4 Z551 4),(R Z4920 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1564,Z6206,Z1564,Z1564⟩,⟨Z2581,Z7297,Z2581,Z2581⟩,Z3633⟩,⟨⟨Z738,(R Z5137 u86 86),Z738,Z738⟩,⟨(R u4 Z1838 4),(R (R Z6566 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4350 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,(R Z5498 u91 91),Z1023,Z1023⟩,⟨Z2061,(R (R Z6883 u64 64) u128 128),Z2061,Z2061⟩,⟨(R Z3100 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,Z5974,Z1312,Z1312⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z7119 u95 95),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3425⟩,⟨⟨(R u68 Z589 68),(R Z4954 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6310,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2639,(R Z7358 u46 46),Z2639,Z2639⟩,Z3689⟩,⟨⟨Z780,(R (R (R Z5204 u56 56) u90 90) u120 120),Z780,Z780⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z6678 u47 47),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2819 53),Z7595,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R (R Z5303 u56 56) u120 120),Z869,Z869⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,⟨(R u121 Z2930 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4530,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1102,(R (R Z5583 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u106 Z2181 106),(R Z6942 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3209⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1444 u90 90) u91 91),Z6078,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3503⟩,⟨⟨Z657,(R (R Z5047 u56 56) u120 120),Z657,Z657⟩,⟨(R u106 Z1749 106),Z6412,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2707,(R (R Z7452 u64 64) u128 128),Z2707,Z2707⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4130 u86 86) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R Z5358 u90 90),Z956,Z956⟩,⟨Z2004,(R (R Z6792 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u121 Z2973 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4693 u56 56) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1176 u95 95),(R (R Z5743 u56 56) u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u107 Z2235 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨Z499,(R (R (R Z4899 u56 56) u78 78) u120 120),Z499,Z499⟩,⟨Z1505,Z6142,Z1505,Z1505⟩,⟨Z2502,(R Z7259 u95 95),Z2502,Z2502⟩,Z3579⟩,⟨⟨Z713,(R (R Z5087 u86 86) u90 90),Z713,Z713⟩,⟨(R u107 Z1808 107),Z6494,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2737 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4270 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2027,(R Z6844 u46 46),Z2027,Z2027⟩,⟨(R u121 Z3036 121),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z327,(R (R Z4733 u78 78) u86 86),Z327,Z327⟩,⟨(R u57 Z1242 57),(R (R Z5863 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2273 107),(R Z7073 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3384⟩,⟨⟨(R u4 Z560 4),Z4925,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R (R Z6230 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2601,(R Z7317 u47 47),Z2601,Z2601⟩,Z3641⟩,⟨⟨Z746,(R Z5177 u86 86),Z746,Z746⟩,⟨(R u68 Z1854 68),Z6602,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7568,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4355 u56 56) u91 91) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2077 u120 120),(R (R Z6900 u64 64) u128 128),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3104 u128 128),Z7835,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4773 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z5990,Z1349,Z1349⟩,⟨(R u106 Z2386 106),(R Z7133 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3441⟩,⟨⟨Z599,(R Z4964 u91 91),Z599,Z599⟩,⟨(R (R u96 Z1658 96) u128 128),Z6330,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2649,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2649,Z2649⟩,Z3696⟩,⟨⟨(R u96 Z792 96),(R Z5211 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1909 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4001 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5221 u91 91),Z811,Z811⟩,⟨(R Z1945 u46 46),Z6716,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4376,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z5526,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2082 u120 120),(R Z6913 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4795 u56 56) u78 78) u90 90) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1367,Z6010,Z1367,Z1367⟩,⟨(R u107 Z2433 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3460⟩,⟨⟨Z620,Z4977,Z620,Z620⟩,⟨(R Z1706 u105 105),Z6350,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2665,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z890,(R (R Z5313 u90 90) u91 91),Z890,Z890⟩,⟨Z1971,(R (R Z6763 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u121 Z2938 121),(R Z7688 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4546,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,Z5687,Z1137,Z1137⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6976,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4854 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u61 61),(R (R Z6100 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2481,Z7217,Z2481,Z2481⟩,Z3534⟩,⟨⟨Z666,Z5055,Z666,Z666⟩,⟨(R Z1787 u43 43),Z6430,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2717 u120 120),(R (R Z7467 u64 64) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4174 u56 56) u86 86) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R (R (R Z5404 u56 56) u90 90) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2012,(R Z6802 u46 46),Z2012,Z2012⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7747 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z295,Z4699,Z295,Z295⟩,⟨(R Z1181 u95 95),Z5842,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7042,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3353⟩,⟨⟨(R Z518 u43 43),(R Z4904 u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R Z727 u47 47),(R (R Z5101 u86 86) u91 91),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4298 u56 56) u90 90) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2035,(R (R Z6862 u64 64) u128 128),Z2035,Z2035⟩,⟨Z3072,(R (R Z7807 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z333,(R Z4748 u78 78),Z333,Z333⟩,⟨Z1299,(R (R Z5871 u56 56) u120 120),Z1299,Z1299⟩,⟨(R u106 Z2282 106),Z7087,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3413⟩,⟨⟨(R u68 Z574 68),(R (R Z4937 u90 90) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1573,Z6274,Z1573,Z1573⟩,⟨Z2609,(R Z7339 u46 46),Z2609,Z2609⟩,Z3651⟩,⟨⟨(R Z755 u95 95),(R (R (R Z5187 u56 56) u86 86) u120 120),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7582,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z5232,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z6727 u46 46),Z1954,Z1954⟩,⟨(R u57 Z2917 57),(R Z7648 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4412,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z5566,Z1088,Z1088⟩,⟨(R u106 Z2174 106),(R Z6928 u46 46),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4802 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨Z2437,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2437,Z2437⟩,Z3469⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5008 u56 56) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1735,(R Z6366 u95 95),Z1735,Z1735⟩,⟨Z2675,(R (R Z7422 u64 64) u128 128),Z2675,Z2675⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4107 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5326 u90 90) u91 91),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1975,(R Z6775 u46 46),Z1975,Z1975⟩,⟨Z2946,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z243,Z4674,Z243,Z243⟩,⟨Z1155,(R (R Z5698 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u107 Z2222 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z452,(R Z4884 u78 78),Z452,Z452⟩,⟨Z1481,Z6114,Z1481,Z1481⟩,⟨Z2487,Z7228,Z2487,Z2487⟩,Z3547⟩,⟨⟨(R Z677 u46 46),(R Z5059 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1794,(R Z6458 u95 95),Z1794,Z1794⟩,⟨(R u53 Z2724 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4198,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5413 u56 56) u90 90) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2020,Z6823,Z2020,Z2020⟩,⟨(R u57 Z3003 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z304,(R (R Z4714 u56 56) u120 120),Z304,Z304⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5849 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2264 u42 42) u43 43),Z7053,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3372⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4917 u56 56) u86 86) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1520,Z6186,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨Z733,(R Z5113 u86 86),Z733,Z733⟩,⟨(R u4 Z1834 4),Z6540,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4314 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z5493 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u56 56),(R (R Z6878 u46 46) u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3087,(R (R Z7817 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4754 u78 78) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1308,Z5962,Z1308,Z1308⟩,⟨(R u45 Z2313 45),Z7112,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3420⟩,⟨⟨(R u68 Z583 68),(R Z4950 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1646 96),Z6298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,(R Z7350 u47 47),Z2623,Z2623⟩,Z3682⟩,⟨⟨Z762,(R (R Z5193 u90 90) u91 91),Z762,Z762⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6662 u47 47),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2806,(R Z7588 u95 95),Z2806,Z2806⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4040 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5297,Z859,Z859⟩,⟨Z1963,Z6734,Z1963,Z1963⟩,⟨(R u57 Z2926 57),Z7662,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4498 u56 56) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,(R (R Z5577 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u106 Z2178 106),(R Z6937 u95 95),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z4812 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),Z6054,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2447,(R (R Z7187 u64 64) u128 128),Z2447,Z2447⟩,Z3493⟩,⟨⟨Z653,(R (R Z5038 u56 56) u120 120),Z653,Z653⟩,⟨(R u106 Z1743 106),(R (R Z6398 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2700,(R (R Z7443 u64 64) u128 128),Z2700,Z2700⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z5339 u90 90),Z935,Z935⟩,⟨(R Z1998 u47 47),(R Z6784 u95 95),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2951 57),(R Z7728 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z251,Z4682,Z251,Z251⟩,⟨Z1162,Z5706,Z1162,Z1162⟩,⟨(R u107 Z2232 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3321⟩,⟨⟨(R Z466 u42 42),(R Z4893 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1498,Z6130,Z1498,Z1498⟩,⟨Z2495,(R (R Z7247 u64 64) u128 128),Z2495,Z2495⟩,Z3568⟩,⟨⟨Z708,(R (R (R Z5073 u86 86) u90 90) u91 91),Z708,Z708⟩,⟨(R u107 Z1802 107),(R Z6482 u47 47),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u53 Z2729 53),Z7491,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4258 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z5419 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2024,(R Z6835 u46 46),Z2024,Z2024⟩,⟨(R u121 Z3026 121),(R Z7777 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z317,(R (R Z4719 u56 56) u120 120),Z317,Z317⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5858 u56 56) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z7067 u64 64) u128 128),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3378⟩,⟨⟨(R u4 Z554 4),(R Z4921 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1565,Z6210,Z1565,Z1565⟩,⟨Z2582,(R Z7298 u95 95),Z2582,Z2582⟩,Z3635⟩,⟨⟨Z740,(R Z5146 u86 86),Z740,Z740⟩,⟨(R u68 Z1848 68),(R (R Z6568 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4352 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2065,Z6895,Z2065,Z2065⟩,⟨(R Z3101 u128 128),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4765 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,Z5978,Z1313,Z1313⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7124 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u68 Z590 68),(R Z4955 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6312,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2645,(R (R Z7361 u64 64) u128 128),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R Z783 u32 32),(R Z5207 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1900 117),Z6682,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4062 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R (R Z5307 u56 56) u120 120),Z875,Z875⟩,⟨Z1967,Z6742,Z1967,Z1967⟩,⟨(R u121 Z2931 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4537 u56 56) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z5585,Z1129,Z1129⟩,⟨(R u106 Z2182 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3211⟩,⟨⟨(R u65 Z415 65),(R Z4824 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z6082,Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7198 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3505⟩,⟨⟨Z658,(R (R Z5051 u56 56) u120 120),Z658,Z658⟩,⟨(R u106 Z1755 106),(R Z6414 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2713 u120 120),(R (R Z7458 u47 47) u95 95),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R (R (R Z5359 u56 56) u90 90) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2008,Z6795,Z2008,Z2008⟩,⟨(R u121 Z2974 121),(R (R Z7738 u47 47) u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4694 u56 56) u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1177 u95 95),(R (R Z5747 u56 56) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u107 (R Z2236 u105 105) 107),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3339⟩,⟨⟨Z505,(R (R (R Z4900 u56 56) u78 78) u120 120),Z505,Z505⟩,⟨Z1506,Z6146,Z1506,Z1506⟩,⟨(R Z2503 u128 128),(R (R Z7262 u47 47) u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3586⟩,⟨⟨Z716,(R (R Z5088 u86 86) u91 91),Z716,Z716⟩,⟨Z1814,Z6496,Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R Z7513 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4290 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R Z5428 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2028,(R (R Z6847 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u121 (R u107 Z3037 107) 121),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨Z328,(R (R Z4735 u78 78) u90 90),Z328,Z328⟩,⟨(R u57 Z1248 57),(R (R Z5864 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2274 107),Z7077,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3385⟩,⟨⟨(R u4 Z561 4),(R (R Z4933 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1569,Z6234,Z1569,Z1569⟩,⟨Z2602,(R (R Z7319 u64 64) u128 128),Z2602,Z2602⟩,Z3642⟩,⟨⟨Z749,(R (R (R Z5179 u56 56) u86 86) u120 120),Z749,Z749⟩,⟨(R u68 Z1857 68),(R (R Z6626 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z7576,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4356 u56 56) u91 91) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2078,Z6901,Z2078,Z2078⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7836 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z5992,Z1358,Z1358⟩,⟨Z2388,(R (R Z7136 u64 64) u128 128),Z2388,Z2388⟩,Z3451⟩,⟨⟨Z602,(R Z4965 u91 91),Z602,Z602⟩,⟨Z1659,(R Z6334 u46 46),Z1659,Z1659⟩,⟨Z2659,(R (R Z7376 u64 64) u128 128),Z2659,Z2659⟩,Z3725⟩,⟨⟨(R u96 Z794 96),(R Z5215 u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u117 Z1913 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4024 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5228,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),Z6719,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2857 u120 120),Z7641,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4378,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1070 u86 86),(R (R Z5528 u56 56) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4798 u78 78) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R Z6018 u47 47),Z1394,Z1394⟩,⟨(R u107 Z2434 107),(R (R Z7157 u64 64) u128 128),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3462⟩,⟨⟨Z637,Z4996,Z637,Z637⟩,⟨Z1712,Z6354,Z1712,Z1712⟩,⟨Z2666,(R (R Z7397 u64 64) u128 128),Z2666,Z2666⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z5315 u90 90) u91 91),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1972,Z6764,Z1972,Z1972⟩,⟨(R u121 Z2939 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z225,(R (R Z4658 u56 56) u120 120),Z225,Z225⟩,⟨Z1146,(R (R Z5689 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z6981 u64 64) u128 128),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),Z6102,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2482,Z7220,Z2482,Z2482⟩,Z3540⟩,⟨⟨Z669,Z5056,Z669,Z669⟩,⟨Z1788,Z6442,Z1788,Z1788⟩,⟨(R Z2718 u120 120),(R (R Z7473 u64 64) u128 128),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4177 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R (R Z5408 u56 56) u90 90) u120 120),Z970,Z970⟩,⟨Z2014,(R (R Z6805 u64 64) u128 128),Z2014,Z2014⟩,⟨Z2999,(R (R Z7753 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z301,(R (R Z4710 u56 56) u120 120),Z301,Z301⟩,⟨Z1182,(R (R Z5843 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2242,Z7043,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R u107 Z523 107),(R (R Z4905 u86 86) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1517,Z6178,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨(R Z728 u47 47),(R Z5103 u86 86),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u4 Z1828 4),Z6514,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z7533 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4301 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5460 u56 56) u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,(R (R Z6868 u64 64) u128 128),Z2052,Z2052⟩,⟨(R Z3073 u64 64),Z7810,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z334,(R Z4750 u78 78),Z334,Z334⟩,⟨Z1300,Z5872,Z1300,Z1300⟩,⟨(R u106 Z2284 106),(R Z7091 u46 46),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3415⟩,⟨⟨(R u68 Z577 68),(R Z4938 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1574 u32 32),(R (R Z6290 u64 64) u128 128),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2610,(R (R Z7342 u64 64) u128 128),Z2610,Z2610⟩,Z3674⟩,⟨⟨(R Z756 u95 95),(R (R (R Z5188 u56 56) u86 86) u120 120),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1864 68),(R (R Z6650 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R Z7584 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4037 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1959,(R (R Z6730 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u57 Z2918 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4414,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,(R (R Z5568 u56 56) u120 120),Z1090,Z1090⟩,⟨(R u106 Z2175 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3203,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4808 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1410,Z6034,Z1410,Z1410⟩,⟨(R u107 Z2444 107),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3470⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5009,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1736 u42 42),Z6374,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,Z7428,Z2681,Z2681⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4108 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5328 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1976,(R (R Z6778 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u57 Z2947 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z248,(R (R Z4677 u56 56) u120 120),Z248,Z248⟩,⟨Z1156,(R (R Z5702 u56 56) u120 120),Z1156,Z1156⟩,⟨(R u107 Z2223 107),(R (R Z7006 u47 47) u95 95),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R Z3263 u95 95)⟩,⟨⟨Z461,(R (R (R Z4885 u56 56) u78 78) u120 120),Z461,Z461⟩,⟨(R Z1495 u95 95),Z6118,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2489,(R (R Z7237 u64 64) u128 128),Z2489,Z2489⟩,Z3550⟩,⟨⟨Z705,(R Z5061 u86 86),Z705,Z705⟩,⟨(R u107 Z1796 107),Z6466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u53 Z2725 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4238 u56 56) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5414 u56 56) u90 90) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2021,(R Z6825 u46 46),Z2021,Z2021⟩,⟨(R u57 Z3010 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z306,(R (R Z4715 u56 56) u120 120),Z306,Z306⟩,⟨(R (R Z1208 u32 32) u56 56),Z5852,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2266 u42 42) u43 43),Z7058,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3373⟩,⟨⟨Z546,(R Z4918 u86 86),Z546,Z546⟩,⟨(R u96 Z1530 96),Z6190,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2560,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2560,Z2560⟩,Z3620⟩,⟨⟨Z735,(R Z5114 u86 86),Z735,Z735⟩,⟨(R u4 Z1836 4),Z6548,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R (R Z7561 u46 46) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4316 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z5494 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2058,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2058,Z2058⟩,⟨Z3098,(R (R Z7822 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4756 u78 78) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z5966,Z1310,Z1310⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z7114 u46 46),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3422⟩,⟨⟨(R u68 Z586 68),(R Z4951 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),Z6302,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R (R Z7352 u64 64) u128 128),Z2634,Z2634⟩,Z3684⟩,⟨⟨Z765,(R Z5194 u90 90),Z765,Z765⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6666,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2817 53),(R Z7593 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5299 u56 56) u120 120),Z864,Z864⟩,⟨Z1964,Z6738,Z1964,Z1964⟩,⟨(R u57 Z2928 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4501,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,(R (R Z5581 u56 56) u120 120),Z1100,Z1100⟩,⟨(R u106 Z2179 106),Z6940,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4814 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),Z6058,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2451 u109 109),Z7191,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3495⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨Z1744,Z6402,Z1744,Z1744⟩,⟨Z2701,(R Z7444 u95 95),Z2701,Z2701⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4124 u86 86),Z35,Z35⟩,⟨Z938,(R Z5356 u90 90),Z938,Z938⟩,⟨(R Z2001 u47 47),Z6787,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2953 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z258,Z4683,Z258,Z258⟩,⟨Z1165,(R (R Z5734 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u107 Z2233 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3323⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4894 u56 56) u78 78) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1499 u95 95),Z6132,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2498,(R Z7248 u95 95),Z2498,Z2498⟩,Z3574⟩,⟨⟨Z710,(R (R Z5076 u86 86) u90 90),Z710,Z710⟩,⟨Z1803,(R (R Z6490 u64 64) u128 128),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4265 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z5424 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2025,(R (R Z6838 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u121 Z3027 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z321,Z4721,Z321,Z321⟩,⟨Z1235,(R (R Z5859 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u107 (R u106 Z2271 106) 107),Z7071,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3380⟩,⟨⟨(R u4 Z555 4),(R Z4922 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,Z6214,Z1566,Z1566⟩,⟨Z2585,(R Z7303 u46 46),Z2585,Z2585⟩,Z3637⟩,⟨⟨Z742,(R (R (R Z5174 u56 56) u86 86) u120 120),Z742,Z742⟩,⟨(R u68 Z1851 68),(R Z6582 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7566 u64 64) u128 128),Z2753,Z2753⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4353 u56 56) u91 91) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z5500 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2067,Z6896,Z2067,Z2067⟩,⟨Z3102,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4766 u78 78) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5982,Z1346,Z1346⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z7127 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3428⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6322,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2646,(R (R Z7366 u46 46) u95 95),Z2646,Z2646⟩,Z3691⟩,⟨⟨(R Z784 u32 32),(R Z5208 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1903 117),(R (R Z6686 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7599 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5308 u56 56) u120 120),Z882,Z882⟩,⟨Z1968,(R Z6744 u46 46),Z1968,Z1968⟩,⟨(R u121 Z2932 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4538 u56 56) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1130,Z5586,Z1130,Z1130⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6953,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4825 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,(R Z6086 u46 46),Z1450,Z1450⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7201 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3527⟩,⟨⟨Z660,(R (R Z5052 u56 56) u120 120),Z660,Z660⟩,⟨Z1761,Z6418,Z1761,Z1761⟩,⟨(R Z2714 u120 120),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4141 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R (R Z5369 u56 56) u90 90) u120 120),Z966,Z966⟩,⟨Z2009,Z6796,Z2009,Z2009⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7739 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4696 u56 56) u120 120),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1178,(R (R Z5748 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u107 (R Z2237 u105 105) 107),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,Z3341⟩,⟨⟨Z514,(R Z4901 u78 78),Z514,Z514⟩,⟨Z1507,Z6150,Z1507,Z1507⟩,⟨(R Z2505 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3589⟩,⟨⟨Z717,(R (R Z5090 u86 86) u91 91),Z717,Z717⟩,⟨Z1818,(R Z6498 u95 95),Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z7518 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4291 u90 90),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R Z5429 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2029,(R (R Z6852 u46 46) u95 95),Z2029,Z2029⟩,⟨(R u121 (R u107 Z3039 107) 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z329,(R (R Z4736 u78 78) u91 91),Z329,Z329⟩,⟨(R u121 Z1279 121),(R (R Z5865 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2276 107),(R Z7078 u46 46),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3386⟩,⟨⟨(R u4 Z563 4),Z4934,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1570,Z6254,Z1570,Z1570⟩,⟨Z2605,(R Z7323 u95 95),Z2605,Z2605⟩,Z3644⟩,⟨⟨(R Z752 u95 95),(R (R (R Z5183 u56 56) u86 86) u120 120),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1859 68),Z6630,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4362 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2079 u120 120),Z6902,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,(R Z5994 u95 95),Z1363,Z1363⟩,⟨(R u106 Z2391 106),(R (R Z7141 u46 46) u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3452⟩,⟨⟨(R u45 Z603 45),Z4967,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u1 Z1663 1),(R Z6338 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R Z7387 u64 64) u128 128),Z2660,Z2660⟩,Z3726⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5218 u56 56) u91 91) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1924,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4006 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4026 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z6725,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4398,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1081,Z5531,Z1081,Z1081⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6919,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7848 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4799 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1396,Z6022,Z1396,Z1396⟩,⟨Z2435,(R (R Z7162 u64 64) u128 128),Z2435,Z2435⟩,Z3465⟩,⟨⟨Z639,Z4997,Z639,Z639⟩,⟨Z1718,Z6358,Z1718,Z1718⟩,⟨Z2668,(R (R Z7410 u64 64) u128 128),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4105 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),(R (R (R (R Z5323 u56 56) u90 90) u91 91) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1973,Z6765,Z1973,Z1973⟩,⟨(R u121 Z2943 121),(R Z7699 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R (R Z4660 u56 56) u120 120),Z228,Z228⟩,⟨Z1151,(R (R Z5694 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u107 Z2220 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R Z436 u105 105),(R Z4857 u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1473 u61 61),Z6106,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2484,Z7221,Z2484,Z2484⟩,Z3543⟩,⟨⟨(R Z675 u46 46),(R (R Z5057 u86 86) u90 90),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1789 u43 43),(R (R Z6446 u64 64) u128 128),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2721 53),Z7474,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z5411 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨(R u57 Z3000 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z302,(R (R Z4712 u56 56) u120 120),Z302,Z302⟩,⟨(R Z1203 u32 32),(R (R Z5847 u56 56) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2259,Z7048,Z2259,Z2259⟩,Z3357⟩,⟨⟨(R u107 Z526 107),(R (R Z4906 u86 86) u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1518,Z6182,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7286 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R Z729 u47 47),(R Z5104 u86 86),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u4 Z1831 4),Z6526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z7537 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4303 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u56 56),(R (R Z6873 u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3074 u64 64),(R (R Z7812 u46 46) u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z5954,Z1302,Z1302⟩,⟨Z2285,(R (R Z7094 u64 64) u128 128),Z2285,Z2285⟩,Z3417⟩,⟨⟨(R u68 Z580 68),(R Z4940 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R (R Z6292 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2611,(R Z7344 u95 95),Z2611,Z2611⟩,Z3675⟩,⟨⟨(R Z757 u95 95),(R (R (R Z5189 u56 56) u86 86) u120 120),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1865,Z6654,Z1865,Z1865⟩,⟨(R u117 Z2787 117),Z7586,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3895 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4038 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5254 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,Z6732,Z1961,Z1961⟩,⟨(R u57 Z2921 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4416,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1093,Z5571,Z1093,Z1093⟩,⟨(R u106 Z2176 106),Z6933,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3204,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z384,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z384,Z384⟩,⟨(R Z1415 u32 32),Z6046,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u107 Z2445 107),(R (R Z7172 u64 64) u128 128),(R u107 Z2445 107),(R u107 Z2445 107)⟩,Z3471⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5010,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1738 u42 42),Z6382,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2690,(R (R Z7433 u64 64) u128 128),Z2690,Z2690⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5334 u90 90),Z917,Z917⟩,⟨Z1977,Z6781,Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z249,(R (R Z4678 u56 56) u120 120),Z249,Z249⟩,⟨Z1158,(R (R Z5703 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u107 Z2224 107),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3317⟩,⟨⟨(R Z462 u42 42),(R Z4886 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1496 u95 95),Z6122,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2491,Z7238,Z2491,Z2491⟩,Z3563⟩,⟨⟨Z706,(R (R (R Z5069 u56 56) u86 86) u120 120),Z706,Z706⟩,⟨Z1797,Z6469,Z1797,Z1797⟩,⟨(R u53 Z2726 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4254 u90 90) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z5416 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,(R (R Z6828 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u57 Z3012 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z309,(R (R Z4717 u56 56) u120 120),Z309,Z309⟩,⟨(R u96 Z1213 96),Z5856,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2268 u42 42),(R Z7064 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3375⟩,⟨⟨(R u4 Z548 4),(R Z4919 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z6196,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2576,(R (R Z7292 u64 64) u128 128),Z2576,Z2576⟩,Z3632⟩,⟨⟨Z736,(R (R (R Z5134 u56 56) u86 86) u120 120),Z736,Z736⟩,⟨(R u4 Z1837 4),Z6552,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7562 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4326 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1018,(R (R (R Z5495 u56 56) u91 91) u120 120),Z1018,Z1018⟩,⟨Z2060,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z3099 u128 128),(R Z7823 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4757 u78 78) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,Z5970,Z1311,Z1311⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z7117 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3424⟩,⟨⟨(R u68 Z587 68),(R Z4952 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6306,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2635,(R Z7353 u95 95),Z2635,Z2635⟩,Z3686⟩,⟨⟨(R Z779 u32 32),(R Z5196 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z6670 u64 64) u128 128),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2818 53),(R Z7594 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z866,Z5302,Z866,Z866⟩,⟨Z1965,(R Z6739 u95 95),Z1965,Z1965⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7672 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z207 65),Z4508,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1101,(R (R Z5582 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u106 Z2180 106),Z6941,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4820 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),Z6074,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2454,(R Z7193 u95 95),Z2454,Z2454⟩,Z3501⟩,⟨⟨Z655,(R (R Z5043 u56 56) u120 120),Z655,Z655⟩,⟨(R u106 Z1746 106),Z6406,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2706,(R Z7449 u46 46),Z2706,Z2706⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4126 u86 86) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R Z5357 u90 90),Z940,Z940⟩,⟨(R Z2003 u47 47),(R Z6789 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2955 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4686,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1167,(R (R Z5739 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u107 Z2234 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3331⟩,⟨⟨Z493,(R (R (R Z4898 u56 56) u78 78) u120 120),Z493,Z493⟩,⟨Z1500,(R Z6134 u95 95),Z1500,Z1500⟩,⟨(R Z2501 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3575⟩,⟨⟨Z711,(R (R (R (R Z5084 u56 56) u86 86) u90 90) u120 120),Z711,Z711⟩,⟨(R u107 Z1805 107),(R (R Z6492 u64 64) u128 128),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7506,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4266 u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z5425 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,(R Z6839 u95 95),Z2026,Z2026⟩,⟨(R u121 (R u107 Z3028 107) 121),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨Z323,Z4722,Z323,Z323⟩,⟨(R u57 Z1239 57),Z5862,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z7072,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3382⟩,⟨⟨(R u4 Z557 4),Z4923,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1567,Z6226,Z1567,Z1567⟩,⟨Z2598,(R (R Z7306 u64 64) u128 128),Z2598,Z2598⟩,Z3639⟩,⟨⟨Z744,(R Z5176 u86 86),Z744,Z744⟩,⟨(R u68 Z1853 68),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7567,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4354 u56 56) u91 91) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z5502 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2071,(R Z6897 u46 46),Z2071,Z2071⟩,⟨(R Z3103 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4767 u78 78) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5986,Z1347,Z1347⟩,⟨(R u106 Z2385 106),(R Z7128 u95 95),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3430⟩,⟨⟨Z595,(R Z4963 u91 91),Z595,Z595⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6326,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2648,(R (R Z7367 u47 47) u95 95),Z2648,Z2648⟩,Z3692⟩,⟨⟨(R u96 Z790 96),(R Z5210 u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 Z1907 117),(R (R Z6690 u46 46) u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R (R Z7601 u46 46) u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,(R (R Z5309 u56 56) u120 120),Z885,Z885⟩,⟨Z1969,(R (R Z6747 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u121 Z2934 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4540 u56 56) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R Z5659 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z6958 u64 64) u128 128),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u61 61),Z6094,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7205,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3530⟩,⟨⟨Z663,(R (R Z5053 u56 56) u120 120),Z663,Z663⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨(R Z2715 u120 120),Z7462,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z5399 u56 56) u90 90) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2010,Z6798,Z2010,Z2010⟩,⟨(R u121 Z2977 121),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z281,Z4697,Z281,Z281⟩,⟨(R Z1179 u95 95),(R (R Z5749 u56 56) u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u107 (R Z2238 u105 105) 107),(R (R Z7036 u64 64) u128 128),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,Z3351⟩,⟨⟨(R Z515 u43 43),(R Z4902 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1508,Z6162,Z1508,Z1508⟩,⟨(R Z2506 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3591⟩,⟨⟨Z719,(R (R (R (R Z5098 u56 56) u86 86) u91 91) u120 120),Z719,Z719⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4294 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z5430 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R (R Z6853 u47 47) u95 95),Z2030,Z2030⟩,⟨Z3052,Z7803,Z3052,Z3052⟩⟩,⟨⟨Z330,(R Z4737 u78 78),Z330,Z330⟩,⟨(R u121 Z1280 121),(R (R Z5869 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2278 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3390⟩,⟨⟨(R u4 Z564 4),Z4935,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z6256,Z1571,Z1571⟩,⟨Z2607,(R Z7329 u47 47),Z2607,Z2607⟩,Z3645⟩,⟨⟨Z753,(R Z5185 u86 86),Z753,Z753⟩,⟨(R u68 Z1860 68),Z6634,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7578,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4373,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R Z5507 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2080 u120 120),(R Z6908 u95 95),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4785 u78 78) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z6002,Z1364,Z1364⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7142 u47 47) u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3456⟩,⟨⟨(R u45 Z609 45),Z4968,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R (R Z7391 u64 64) u128 128),Z2661,Z2661⟩,Z3727⟩,⟨⟨(R u96 Z804 96),(R Z5219 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1937,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R (R Z7627 u46 46) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4008 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28501 ok28501)
