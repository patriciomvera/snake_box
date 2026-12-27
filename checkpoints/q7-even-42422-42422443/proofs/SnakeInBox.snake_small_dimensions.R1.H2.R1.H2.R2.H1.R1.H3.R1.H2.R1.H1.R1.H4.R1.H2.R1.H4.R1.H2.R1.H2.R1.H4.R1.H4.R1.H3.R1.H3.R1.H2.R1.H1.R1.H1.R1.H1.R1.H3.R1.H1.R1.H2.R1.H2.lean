import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s23291 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 622597) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 1026940568519524428) (lf 12550791339) (lf 12550791339)) (node (lf 1080987069898621072) (lf 96766553096206) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056403)) (node (node (lf 13624270987) (lf 1035953267547095140) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 1022399588717477908) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1126021967331868826) (lf 6789122477532624715798) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2089087)) (node (node (lf 117657878806662) (lf 102266661453876) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550600218) (lf 138003608895536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563297027211302) (lf 999900283083882528) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 2617548835) (lf 9298140900131284402234) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 81373255860236) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194637) (lf 999903583497863228) (lf 7584194637) (lf 7584194637)) (lf 3449251))) (node (node (node (lf 1089541) (lf 15435874309) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 1135039055815114830) (lf 103915728511141) (lf 103915728511141)) (node (lf 729157) (lf 114358739402766) (lf 729157) (lf 729157)) (lf 958517)) (node (node (lf 95667176464518) (lf 102266124582956) (lf 95667176464518) (lf 95667176464518)) (node (lf 1482805) (lf 1022421579084578838) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 8560117995003019984918) (lf 140202833862875) (lf 140202833862875)) (lf 3211529)) (node (node (lf 14563877013) (lf 1135006070465986612) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 1130512370738184252) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642281) (lf 7231916400593078714404) (lf 66528037642281) (lf 66528037642281)) (lf 3244369)) (node (node (lf 8412490009117514285188) (lf 14630469710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 101164465455116) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 999907982081310788) (lf 7584211047) (lf 7584211047)) (lf 1105925))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 9298276031209849946212) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 6493992585651732906004) (lf 122609976631447) (lf 122609976631447)) (lf 7986798647)) (node (node (lf 14026940559) (lf 981879282807177260) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 1022418281220735008) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025113761) (lf 114359276273686) (lf 123710025113761) (lf 123710025113761)) (lf 3277079)) (node (node (lf 12684894363) (lf 16912449590) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 15235317828) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579048063144) (lf 8560081975002093977638) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 5903633721598635327502) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 14899937368) (lf 62129856913457) (lf 62129856913457)) (lf 981880385338818606))) (node (node (node (lf 1646737) (lf 126452897726542) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 15234859020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136903762043081) (lf 999913476418306068) (lf 136903762043081) (lf 136903762043081)) (lf 136904768684216)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1022435873675477028) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076773038304280612) (lf 7674701303260138422298) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 4228128795) (lf 125356808634426) (lf 4228128795) (lf 4228128795)) (node (lf 13624713411) (lf 14496325720) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 107763951239216) (lf 2056429) (lf 2056429)) (lf 3285391)) (node (node (lf 11879653541) (lf 136354877866086) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 7969687072256372719630) (lf 53331750412365) (lf 53331750412365)) (lf 974965) (lf 9060319286)))) (node (node (node (node (lf 1597573) (lf 1105998) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1135030259721961548) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 103363622961166) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 9887652990688889487364) (lf 1135032459483644004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961229026295952) (lf 1022420479438716948) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 794715) (lf 7969714098252183502870) (lf 794715) (lf 794715)) (lf 1720444884832075838)) (node (node (lf 5972893719) (lf 12080234548) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 16845766704) (lf 105016045559963) (lf 105016045559963)) (node (lf 1071984270166999206) (lf 7969849211738563002400) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244349)) (node (node (lf 8338730055520019054755) (lf 9298239979323086733370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 82472767504396) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 114361826410556) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 565253) (lf 16107217008) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 8486529212276024311894) (lf 130304812916909) (lf 130304812916909)) (node (lf 958485) (lf 127552879132686) (lf 958485) (lf 958485)) (lf 16980549861)) (node (node (lf 2214731791) (lf 11543363628) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 1022435872735952918) (lf 33538661720085) (lf 33538661720085)) (node (lf 123160269373654) (lf 7674701301061115166742) (lf 123160269373654) (lf 123160269373654)) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 12482723894) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 15235252284) (lf 139100906021045) (lf 139100906021045)) (node (lf 136905372803303) (lf 7674674287159932289060) (lf 136905372803303) (lf 136905372803303)) (lf 3408215)) (node (node (lf 1368103) (lf 16643981390) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 108861046964236) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 114362363281476) (lf 7449927759) (lf 7449927759)) (lf 94563100622853))) (node (node (node (lf 598033) (lf 119855827861580) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 9298276037806919712880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 972895731106496662) (lf 999895884231999508) (lf 972895731106496662) (lf 972895731106496662)) (lf 66527500640313)) (node (node (lf 11879587985) (lf 1144008871808434220) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1022431475360464928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709958062240) (lf 6789122479731647971354) (lf 123709958062240) (lf 123709958062240)) (lf 3211553)) (node (node (lf 10805747853) (lf 1117010363385823286) (lf 10805747853) (lf 10805747853)) (node (lf 69823216672815) (lf 124809469542470) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052578913616040) (lf 107763280150566) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457381)) (node (node (lf 3825541159) (lf 139652607492186) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 7231799294908138962958) (lf 42336231399437) (lf 42336231399437)) (lf 13577312605488510795824) (lf 1144009971924451374))) (node (node (node (lf 7379454317793767374980) (lf 1026938371845161046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1022405085873045518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1117015867454570696) (lf 127553281785876) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007707)) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 1130506871703568422) (lf 136901614280873) (lf 136901614280873)) (node (lf 128108474179749) (lf 104463939911706) (lf 128108474179749) (lf 128108474179749)) (lf 3260721)) (node (node (lf 1812127759) (lf 138550948364346) (lf 1812127759) (lf 1812127759)) (node (lf 14161633475) (lf 1859806) (lf 14161633475) (lf 14161633475)) (node (lf 2056431) (lf 14899609648) (lf 2056431) (lf 2056431)) (lf 3457393)) (node (node (lf 15637815465) (lf 138554572243056) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 7010483402019495477262) (lf 53331750412305) (lf 53331750412305)) (lf 974947) (lf 123154362794038)))) (node (node (node (node (lf 1597575) (lf 14630821978) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 1135032458745249868) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 7969849201842958352398) (lf 14698569875) (lf 14698569875)) (lf 8121131109)) (node (node (lf 11610988683) (lf 1135039056419192944) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 1022435872601735188) (lf 3959857203) (lf 3959857203)) (node (lf 1024091) (lf 6789194535126662774806) (lf 1024091) (lf 1024091)) (lf 140204511707326)) (node (node (lf 5972959257) (lf 125356405981236) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 1022435875017654328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 7969885240535582031904) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 15033172044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 87970325725196) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175177957) (lf 7305793463174249873470) (lf 16175177957) (lf 16175177957)) (lf 3359103))) (node (node (node (lf 1613957) (lf 16644087928) (lf 1613957) (lf 1613957)) (node (lf 130304812884109) (lf 9298167939321234718810) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (lf 8523817079)) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 15234940950) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843297) (lf 104463671476246) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 14698111123) (lf 1135009369000722486) (lf 14698111123) (lf 14698111123)) (node (lf 12685058221) (lf 972881979761164350) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803301) (lf 103365099356196) (lf 136905372803301) (lf 136905372803301)) (lf 3227993)) (node (node (lf 88859811120685952419553286) (lf 123159664394326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 127552744914956) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 114362497499206) (lf 7449731119) (lf 7449731119)) (lf 1008900883457245228))) (node (node (node (lf 1384583) (lf 131950455947340) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 1022407284762116108) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510288983) (lf 7969822183543728963604) (lf 6510288983) (lf 6510288983)) (lf 113643491687329514818043960)) (node (node (lf 1543675923) (lf 9298167914032467279916) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 15235022880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 843875) (lf 7969714100451206758426) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 846764701211852940) (lf 1135032458745249846) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819316910) (lf 1022435876628267088) (lf 12819316910) (lf 12819316910)) (node (lf 909387) (lf 7231952435987167510576) (lf 909387) (lf 909387)) (lf 3457383)) (node (node (lf 7046766629) (lf 138553498501216) (lf 7046766629) (lf 7046766629)) (node (lf 5436448781) (lf 82472901722126) (lf 5436448781) (lf 5436448781)) (lf 132507057856689) (lf 98965106835508))) (node (node (node (lf 5033271307) (lf 1144031962157006934) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914795094032) (lf 1022425976594284558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9150593986187843141784) (lf 7010456384819777716246) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2056411)) (node (node (lf 1237015) (lf 95662746730542) (lf 1237015) (lf 1237015)) (node (lf 136351858458776) (lf 1022425978204897318) (lf 136351858458776) (lf 136351858458776)) (node (lf 8707908163813707907236) (lf 114359544709146) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717)) (node (node (lf 1288063580436119566) (lf 1080966172667117626) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 97926681079912863791333380) (lf 5682236762817187397644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 103366441533496) (lf 1859755) (lf 1859755)) (lf 3424627)) (node (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461164236816) (lf 999887087736193038) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 811059) (lf 139647037456438)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1135039055815114828) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973368853) (lf 999906878945787918) (lf 5973368853) (lf 5973368853)) (lf 1024117)) (node (node (lf 81605370723237347941498886) (lf 783720898263105580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 1022405086409916438) (lf 12148170899) (lf 12148170899)) (node (lf 8389402701) (lf 999895884366217238) (lf 8389402701) (lf 8389402701)) (lf 3514795)) (node (node (lf 12416393367) (lf 138550545711156) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 12349038648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 14899478560) (lf 66528037642343) (lf 66528037642343)) (lf 3440975)) (node (node (lf 125905692598437) (lf 16643981388) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 7231916387398939181068) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 999913479236878398) (lf 15906676909) (lf 15906676909)) (lf 3473791))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 9372081016405773746266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610110882003) (lf 84672327663636) (lf 122610110882003) (lf 122610110882003)) (lf 8523800679)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1044959918455324698) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287299617) (lf 8560181045397803286550) (lf 53332287299617) (lf 53332287299617)) (lf 3227925)) (node (node (lf 120409073868939) (lf 14630469686) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 1044959920871243838) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 114360215797796) (lf 136904835899561) (lf 136904835899561)) (lf 3539291)) (node (node (lf 783718705347707014) (lf 138552827412566) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 7010429358823966933006) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 999917878491414608) (lf 17114718439) (lf 17114718439)) (lf 95666571755566))) (node (node (node (lf 1384581) (lf 139647037456460) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 1022421578413490188) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967257) (lf 104463537258516) (lf 8120967257) (lf 8120967257)) (lf 136905574121688)) (node (node (lf 10403094675) (lf 9297996778346138517550) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1022418281489170468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859747) (lf 7231916395095520575514) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 103364428988556) (lf 12482887738) (lf 103364428988556) (lf 103364428988556)) (node (lf 17047216302) (lf 15235416144) (lf 17047216302) (lf 17047216302)) (node (lf 614443) (lf 103365904662576) (lf 614443) (lf 614443)) (lf 3391851)) (node (node (lf 11342766245) (lf 136354743648356) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 7010456380421731205134) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1085498367919587504) (lf 1035926879402246196))) (node (node (node (lf 11476770955) (lf 1026943869403299936) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849705) (lf 138003608616974) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696388194831515674) (lf 7969687076654419230742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 139105000128748)) (node (node (lf 83573018345606) (lf 9298140893534214635566) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 15235072038) (lf 1531963) (lf 1531963)) (node (lf 65427989127239) (lf 7010555469509138186272) (lf 65427989127239) (lf 65427989127239)) (lf 3227961)) (node (node (lf 15100813465) (lf 1135009369000886330) (lf 15100813465) (lf 15100813465)) (node (lf 125357547602052) (lf 78074720927756) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023323630321834) (lf 114361557975096) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619)) (node (node (lf 11611234467) (lf 138546787237964) (lf 11611234467) (lf 11611234467)) (node (lf 123159329702032) (lf 91268994875406) (lf 123159329702032) (lf 123159329702032)) (lf 2007267) (lf 102263641702458))))) (node (node (node (node (node (lf 1138821) (lf 1089612) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1080983764853276748) (lf 11745452171) (lf 11745452171)) (node (lf 712787) (lf 7010591488410552565774) (lf 712787) (lf 712787)) (lf 2056371)) (node (node (lf 11476885643) (lf 1035953267681312868) (lf 11476885643) (lf 11476885643)) (node (lf 1080961229026328744) (lf 1022405086275698708) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1126021967331803290) (lf 7010483406417541988374) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1720444884832141422)) (node (node (lf 1677910037) (lf 837768491838160948) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 11811971120) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407277777063) (lf 103364830920736) (lf 131407277777063) (lf 131407277777063)) (lf 3440955)) (node (node (lf 11208532131) (lf 8855446063959214129210) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 7010438364923710062604) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194605) (lf 104466221613116) (lf 7584194605) (lf 7584194605)) (lf 3187075))) (node (node (node (lf 106501) (lf 15436128358) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1144052852273938510) (lf 97318390243469) (lf 97318390243469)) (node (lf 729109) (lf 118756785979406) (lf 729109) (lf 729109)) (lf 16980582645)) (node (node (lf 95667109314694) (lf 8043618180232095678508) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538930286629) (lf 1022425977131155478) (lf 33538930286629) (lf 33538930286629)) (node (lf 140202833862871) (lf 101165136543766) (lf 140202833862871) (lf 140202833862871)) (lf 3227913)) (node (node (lf 12416458905) (lf 8855464075059188760628) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 1022431477239513148) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807456308923179341512744) (lf 7674638258362913259556) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260753)) (node (node (lf 8412526037914533249156) (lf 15033172046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 103363488743436) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 8560181070686570725444) (lf 8523751535) (lf 8523751535)) (lf 1089543))) (node (node (node (lf 1630343) (lf 9060335692) (lf 1630343) (lf 1630343)) (node (lf 25841409253391) (lf 9372081021903331885156) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976533143) (lf 7674584206371291693076) (lf 122609976533143) (lf 122609976533143)) (lf 7986667575)) (node (node (lf 10805715085) (lf 1008900880974053420) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 1022421579755667488) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622460577) (lf 14899396630) (lf 123709622460577) (lf 123709622460577)) (lf 3293463)) (node (node (lf 10403094669) (lf 17046683702) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705583) (lf 16845930564) (lf 69823216705583) (lf 69823216705583)) (node (lf 8855486620552901755048) (lf 96768163708966) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375461)) (node (node (lf 1384489) (lf 131956025983066) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 6493929531958414721038) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 127557845188696) (lf 62129454063665) (lf 62129454063665)) (lf 1008901982968873006))) (node (node (node (lf 1384601) (lf 138547525812302) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 16845471756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136903762043033) (lf 114359142055956) (lf 136903762043033) (lf 136903762043033)) (lf 2056315)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1044959919126413348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 7969849208440028119066) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861)) (node (node (lf 2214780943) (lf 126456320278586) (lf 2214780943) (lf 2214780943)) (node (lf 14161584323) (lf 15235481688) (lf 14161584323) (lf 14161584323)) (node (lf 1941707) (lf 108863462883376) (lf 1941707) (lf 1941707)) (lf 3375473)) (node (node (lf 12416524453) (lf 138553901154406) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 84671925010446) (lf 62127843434573) (lf 62127843434573)) (lf 958563) (lf 9060335670)))) (node (node (node (node (lf 1138823) (lf 14362386518) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 1035953265466703948) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 7231979438893234110478) (lf 14430134467) (lf 14430134467)) (lf 1126034062429536434)) (node (node (lf 9887797105876965343236) (lf 1080990363466727526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 1022421578950361108) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510305357) (lf 999887088273063958) (lf 6510305357) (lf 6510305357)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 117659824472116) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1022420481854636088) (lf 103916399648923) (lf 103916399648923)) (node (lf 8781695141208057757862) (lf 999903581618815008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 1351717) (lf 639052) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 6493974566855176880140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 118759872987196) (lf 8389501005) (lf 8389501005)) (lf 3416479))) (node (node (node (lf 1155205) (lf 16107044871) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9150611998930776129622) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852302357) (lf 5682272796012252938260) (lf 7852302357) (lf 7852302357)) (lf 16980549813)) (node (node (lf 3288473615) (lf 117659287601196) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 124809469149206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139653010940122) (lf 7969849206241004863510) (lf 139653010940122) (lf 139653010940122)) (lf 3178765)) (node (node (lf 1269787) (lf 102259816349750) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 12617474108) (lf 12685107373) (lf 12685107373)) (node (lf 132506789404873) (lf 999900283352317988) (lf 132506789404873) (lf 132506789404873)) (lf 3424599)) (node (node (lf 56628540203047) (lf 16912449614) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 999913475881435148) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 118760409858116) (lf 7449927727) (lf 7449927727)) (lf 94567060308012))) (node (node (node (lf 79791760605869320014184452) (lf 123154362794060) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 1022395190134030348) (lf 105015240155307) (lf 105015240155307)) (node (lf 999917878962077846) (lf 96766955749396) (lf 999917878962077846) (lf 999917878962077846)) (lf 13872496543863466164312)) (node (node (lf 14027071633) (lf 1008900880974069804) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1022435873407041568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709957996704) (lf 7010483408616565243930) (lf 123709957996704) (lf 123709957996704)) (lf 3244321)) (node (node (lf 12684894357) (lf 1135026961187029046) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 1044959921408114758) (lf 8523341879) (lf 8523341879)) (node (lf 909421) (lf 108862791794726) (lf 909421) (lf 909421)) (lf 3539301)) (node (node (lf 7046766631) (lf 125359358771296) (lf 7046766631) (lf 7046766631)) (node (lf 5436448837) (lf 7305586271203111387150) (lf 5436448837) (lf 5436448837)) (lf 132507192074449) (lf 12080685108))) (node (node (node (lf 1006739467) (lf 1080981567373705302) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1022413881966198798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008925627905540248) (lf 5903651740395191353366) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1007675)) (node (node (lf 10182836929063844724740) (lf 136351119769646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280857) (lf 1022421580158320678) (lf 136901614280857) (lf 136901614280857)) (node (lf 134705543946405) (lf 107762474844186) (lf 134705543946405) (lf 134705543946405)) (lf 3309873)) (node (node (lf 4228079639) (lf 139650460008506) (lf 4228079639) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 2056414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 127555160834096) (lf 1958091) (lf 1958091)) (lf 3482023)) (node (node (lf 15637881001) (lf 139654083887216) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 7231844330904412749838) (lf 62128917192781) (lf 62128917192781)) (lf 974931) (lf 126452897726518)))) (node (node (node (node (lf 1204363) (lf 14630469639) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1080990361923141708) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380672499858) (lf 999903580410855438) (lf 981902380672499858) (lf 981902380672499858)) (lf 991349)) (node (node (lf 11611021453) (lf 1135039056553410672) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 1044959918052671508) (lf 3959873587) (lf 3959873587)) (node (lf 8389353549) (lf 7010555464011580047382) (lf 8389353549) (lf 8389353549)) (lf 140204511576254)) (node (node (lf 5973155865) (lf 126455917625396) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 138003608961080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243941) (lf 108862389141536) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 99517145063587) (lf 15301640268) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 6493992581253686394892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 7969876249829001691198) (lf 16980517101) (lf 16980517101)) (lf 3383707))) (node (node (node (lf 1105927) (lf 16644104312) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 8855473103149164445786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419557713788998) (lf 7969669061156398088212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121147495)) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 16845553686) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288977) (lf 7674728322658879438870) (lf 6510288977) (lf 6510288977)) (lf 3326221)) (node (node (lf 12550627467) (lf 622646) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 1022435875420307518) (lf 16980091061) (lf 16980091061)) (node (lf 132506789388489) (lf 104464611000356) (lf 132506789388489) (lf 132506789388489)) (lf 3391835)) (node (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270277) (lf 5534689832924518449166) (lf 14564270277) (lf 14564270277)) (node (lf 16175194343) (lf 118760544075846) (lf 16175194343) (lf 16175194343)) (lf 1026915279751708677))) (node (node (node (lf 1646727) (lf 136348502523980) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 1022408384273760268) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973401673) (lf 101165002326036) (lf 5973401673) (lf 5973401673)) (lf 136905641238745)) (node (node (lf 1812111379) (lf 98967723868206) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 16845635616) (lf 34638441930775) (lf 34638441930775)) (node (lf 1876195) (lf 999887088541499418) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 87971266199692) (lf 1117019159478976566) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044462) (lf 122059750137936) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 999900284157624368) (lf 909355) (lf 909355)) (lf 3506535)) (node (node (lf 3825606697) (lf 139653010145376) (lf 3825606697) (lf 3825606697)) (node (lf 5167947789) (lf 5903651735997144842254) (lf 5167947789) (lf 5167947789)) (lf 132507057660081) (lf 963869285364187188))) (node (node (node (lf 1812062219) (lf 1035947770123173978) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 1022431474152505358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1117015867454455960) (lf 7231817313704694988822) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2056379)) (node (node (lf 5838675991) (lf 1135002771931119662) (lf 5838675991) (lf 5838675991)) (node (lf 1116994424494424216) (lf 1022435873809694758) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9003056068993060733092) (lf 118757591285786) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869)) (node (node (lf 1318945) (lf 1135009369000869946) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 5903597691702104670220) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056395) (lf 104465953177656) (lf 2056395) (lf 2056395)) (lf 3473779)) (node (node (lf 3959808043) (lf 123151745400908) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353737) (lf 87970459942926) (lf 132506252353737) (lf 132506252353737)) (lf 679987) (lf 12482723845)))) (node (node (node (node (lf 1597587) (lf 15301640197) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 1080983764853276750) (lf 103915728511147) (lf 103915728511147)) (node (lf 680005) (lf 107761669537806) (lf 680005) (lf 680005)) (lf 8389566517)) (node (node (lf 96216999387275) (lf 98967589650476) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824099) (lf 1022408384944848918) (lf 12550824099) (lf 12550824099)) (node (lf 1024077) (lf 96767089967126) (lf 1024077) (lf 1024077)) (lf 3547567)) (node (node (lf 14563877015) (lf 139650057355316) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 16845832248) (lf 1548349) (lf 1548349)) (node (lf 66527500755017) (lf 127554087092256) (lf 66527500755017) (lf 66527500755017)) (lf 3457359)) (node (node (lf 125906229469349) (lf 16912449612) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 7674638245168773726220) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 114361960628286) (lf 16980484269) (lf 16980484269)) (lf 3506559))) (node (node (node (lf 581639) (lf 17046683653) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 8486529217773582450784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748119) (lf 6789122476433113088020) (lf 119311441748119) (lf 119311441748119)) (lf 8523800663)) (node (node (lf 9731956877) (lf 139649520484396) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 15234973722) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401054597152) (lf 108861718052886) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277077)) (node (node (lf 981886983751221386) (lf 15033172022) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576148527) (lf 12751495230) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803273) (lf 118758262374436) (lf 136905372803273) (lf 136905372803273)) (lf 3195229)) (node (node (lf 8486285992611741450374) (lf 139652339056726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 999880490666328078) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 118761215164496) (lf 16040911023) (lf 16040911023)) (lf 11678031918))) (node (node (node (lf 1646725) (lf 117656804573262) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 1022425976460066828) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584074776) (lf 107762072190996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905574121656)) (node (node (lf 12013707411) (lf 9371783754641110941742) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1022420480512458788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 103364831641740) (lf 117660227125306) (lf 103364831641740) (lf 103364831641740)) (node (lf 1597507) (lf 16846028880) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 7969849220534656024624) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 11879653543) (lf 138553766936676) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 7231817309306648477710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1085498367919390896) (lf 1116991671687872519))) (node (node (node (lf 13624254603) (lf 1035951068658057312) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849681) (lf 1044959917650018318) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610245066907) (lf 8559982887014198624278) (lf 122610245066907) (lf 122610245066907)) (lf 1139548161054703804)) (node (node (lf 963853893275631750) (lf 9298167915131978907694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 16845684774) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731273252903) (lf 7674638256163890004000) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 15100813457) (lf 9298122885732774887482) (lf 15100813457) (lf 15100813457)) (node (lf 125357748953220) (lf 6051198665889813790732) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941613) (lf 118759604551736) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 12550774955) (lf 1008923970718318668) (lf 12550774955) (lf 12550774955)) (node (lf 131955422724240) (lf 7010555459613533536270) (lf 131955422724240) (lf 131955422724240)) (lf 2007251) (lf 1080966174076698682))))) (node (node (node (node (node (lf 1204357) (lf 1105996) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1135026961187029068) (lf 12550758563) (lf 12550758563)) (node (lf 745555) (lf 999900281875922958) (lf 745555) (lf 745555)) (lf 1859795)) (node (node (lf 13624369291) (lf 1080989263955099748) (lf 13624369291) (lf 13624369291)) (node (lf 8855234388183685070992) (lf 1022407285298987028) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1126020317460381850) (lf 7231844335302459260950) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14093884496544902529086)) (node (node (lf 2214797335) (lf 8043618184630142189620) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 15235153968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108608413863) (lf 7231979448788838760480) (lf 128108608413863) (lf 128108608413863)) (lf 3473723)) (node (node (lf 12013838499) (lf 9298167921729048674362) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7231799293808627335180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 107764756545596) (lf 8389501029) (lf 8389501029)) (lf 3219847))) (node (node (node (lf 172037) (lf 15436144742) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 8855419057754612645974) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973254165) (lf 1044957168870948878) (lf 5973254165) (lf 5973254165)) (lf 16712114405)) (node (node (lf 1187857) (lf 8855274919476792344620) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 1022431474689376278) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699612375) (lf 103364159832086) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 14563942553) (lf 9298185932829023305780) (lf 14563942553) (lf 14563942553)) (node (lf 1423205656064065580) (lf 1130531062436134972) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 132506789404901) (lf 96768029491236) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 8412526040113556504708) (lf 15435874382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 999906878811570188) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 108864805060676) (lf 7584211023) (lf 7584211023)) (lf 11543814188))) (node (node (node (lf 204817) (lf 117656804573260) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 9298240003512342544486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999917878962176198) (lf 90169885884436) (lf 999917878962176198) (lf 999917878962176198)) (lf 2039929)) (node (node (lf 11879456909) (lf 1035922479140929580) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1022424878290599968) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709958062288) (lf 127553416003606) (lf 123709958062288) (lf 123709958062288)) (lf 3326231)) (node (node (lf 12684845205) (lf 138546787221558) (lf 12684845205) (lf 12684845205)) (node (lf 8523341883) (lf 1022431477910601798) (lf 8523341883) (lf 8523341883)) (node (lf 9150634525732254580904) (lf 8560118003799113007142) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391845)) (node (node (lf 2751782949) (lf 136354072559706) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 6789077437138304417806) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 15571075176) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1026916381612605486))) (node (node (node (lf 1646745) (lf 139647037456462) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1022398488803180558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930377) (lf 118757188632596) (lf 136904298930377) (lf 136904298930377)) (lf 1024123)) (node (node (lf 12013756563) (lf 123156980039726) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 15235055652) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 130307766132933) (lf 999903581216161818) (lf 130307766132933) (lf 130307766132933)) (lf 3457327)) (node (node (lf 4228128791) (lf 131953878499386) (lf 4228128791) (lf 4228128791)) (node (lf 13624729795) (lf 16846094424) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 114361021104176) (lf 1941675) (lf 1941675)) (lf 3408241)) (node (node (lf 15637749925) (lf 139653412798566) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412361) (lf 6493974567954688507918) (lf 53331750412361) (lf 53331750412361)) (lf 958547) (lf 117656804573238)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 1080989262411497548) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 7305766415188206534670) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 9887797121270128132100) (lf 1135033558995271782) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1022425976996937748) (lf 1466419) (lf 1466419)) (node (lf 8389402715) (lf 87970996813846) (lf 8389402715) (lf 8389402715)) (lf 140203773386943)) (node (node (lf 3825410069) (lf 119858847760436) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 1022421581366280248) (lf 105015911276699) (lf 105015911276699)) (node (lf 1044962122311188646) (lf 104464342564896) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3547567)) (node (node (lf 55528894341157) (lf 14362001484) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 7010483400919983849484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 14899707964) (lf 8389500973) (lf 8389500973)) (lf 3441021))) (node (node (node (lf 1220741) (lf 16107233392) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 9298239994716249522262) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 5903633724897170210836) (lf 1761367) (lf 1761367)) (lf 16443547829)) (node (node (lf 5435957263) (lf 119858310889516) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 138003608682518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139653010940118) (lf 999903580947726358) (lf 139653010940118) (lf 139653010940118)) (lf 3195149)) (node (node (lf 6107389979) (lf 981886979388424246) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021037) (lf 16845865020) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835915977) (lf 101166076067876) (lf 136904835915977) (lf 136904835915977)) (lf 3473751)) (node (node (lf 88858040197222780681601030) (lf 17046683726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 114358605185036) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 14899773508) (lf 8523735119) (lf 8523735119)) (lf 981879282806915077))) (node (node (node (lf 1187975) (lf 125353386082380) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 1022399588180606988) (lf 97318524510351) (lf 97318524510351)) (node (lf 999917328870719638) (lf 7231952420594004721684) (lf 999917328870719638) (lf 999917328870719638)) (lf 13872496543863466164280)) (node (node (lf 14027202705) (lf 8265123224305089069100) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 124809469231136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709555343520) (lf 7231844337501482516506) (lf 123709555343520) (lf 123709555343520)) (lf 3277089)) (node (node (lf 12684894349) (lf 1035953265466703926) (lf 12684894349) (lf 12684894349)) (node (lf 8523341871) (lf 15235334214) (lf 8523341871) (lf 8523341871)) (node (lf 892971) (lf 114360350015526) (lf 892971) (lf 892971)) (lf 3408231)) (node (node (lf 3288670245) (lf 131956428636256) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 7674521152677973508110) (lf 44535388872717) (lf 44535388872717)) (lf 132507191877809) (lf 12080701492))) (node (node (node (lf 1812045835) (lf 1135024762768031830) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 1022420479036063758) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570648) (lf 6493947550754970746902) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2072827)) (node (node (lf 12147957909) (lf 138550143057966) (lf 12147957909) (lf 12147957909)) (node (lf 101716906541208) (lf 1130507971215212582) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074085041039229124) (lf 108861986488346) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413)) (node (node (lf 4228079631) (lf 102259816497210) (lf 4228079631) (lf 4228079631)) (node (lf 1613893) (lf 15571116136) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 7674692312553558081592) (lf 1958059) (lf 1958059)) (lf 3359091)) (node (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 7674566188674247294990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974899) (lf 138547391594550)))) (node (node (node (node (lf 1335435) (lf 14630838362) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 1117019159478976588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 729171) (lf 104463134605326) (lf 729171) (lf 729171)) (lf 8121131061)) (node (node (lf 774698310208405636) (lf 1144052852877934716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 15234924564) (lf 12550840499) (lf 12550840499)) (node (lf 794701) (lf 7231916392896497319958) (lf 794701) (lf 794701)) (lf 1148555359906676926)) (node (node (lf 10268893333) (lf 131953475846196) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 12348842040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755045) (lf 114359947362336) (lf 66527500755045) (lf 66527500755045)) (lf 3293511)) (node (node (lf 125905692565667) (lf 15435874380) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 6789140486433576091660) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 107764890763326) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 122887) (lf 16912449541) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 9298194960918998990938) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419557713788950) (lf 82473304375316) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121147479)) (node (node (lf 3288604689) (lf 131952938975276) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1022405086678351898) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288929) (lf 7969876227838769135638) (lf 6510288929) (lf 6510288929)) (lf 3162383)) (node (node (lf 14698111115) (lf 639030) (lf 14698111115) (lf 14698111115)) (node (lf 16980091053) (lf 124809469476926) (lf 16980091053) (lf 16980091053)) (node (lf 132506789388457) (lf 107763145932836) (lf 132506789388457) (lf 132506789388457)) (lf 3440987)) (node (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 5682263785514463297550) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 14899789894) (lf 17114734831) (lf 17114734831)) (lf 1080958477495304236))) (node (node (node (lf 1187973) (lf 138547391594572) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 1022413881831981068) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120901719) (lf 7674692292762348781588) (lf 8120901719) (lf 8120901719)) (lf 136905641107641)) (node (node (lf 1812127763) (lf 837765192095285294) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1022408385884373028) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892579) (lf 87971265249306) (lf 1892579) (lf 1892579)) (lf 3260709)) (node (node (lf 103364831690900) (lf 1144052852273938486) (lf 103364831690900) (lf 103364831690900)) (node (lf 17047216314) (lf 124809469624400) (lf 17047216314) (lf 17047216314)) (node (lf 811083) (lf 8560118009296671146032) (lf 811083) (lf 811083)) (lf 3260777)) (node (node (lf 7046832169) (lf 126459138850916) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 6493947546356924235790) (lf 44535523139599) (lf 44535523139599)) (lf 132506789224625) (lf 1008905281637974068))) (node (node (node (lf 9597722763) (lf 1135026961791287386) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 1022435872199081998) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794139) (lf 7305604289999667413014) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 5838921751) (lf 8265123225404600696878) (lf 5838921751) (lf 5838921751)) (node (lf 136351858360472) (lf 138003608813606) (lf 136351858360472) (lf 136351858360472)) (node (lf 9003074083391570215076) (lf 14899429402) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183)) (node (node (lf 6509830169) (lf 1008908577555464250) (lf 6509830169) (lf 6509830169)) (node (lf 109964384813188) (lf 6493893502061884063756) (lf 109964384813188) (lf 109964384813188)) (node (lf 2056363) (lf 7969876246530466807864) (lf 2056363) (lf 2056363)) (lf 3506547)) (node (node (lf 3959775267) (lf 125351037091916) (lf 3959775267) (lf 3959775267)) (node (lf 132506252353681) (lf 90169483231246) (lf 132506252353681) (lf 132506252353681)) (lf 111830139851395718072385586) (lf 12483338298)))) (node (node (node (node (lf 1597603) (lf 15301910628) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1135026961187029070) (lf 97318390292621) (lf 97318390292621)) (node (lf 679957) (lf 108861181181966) (lf 679957) (lf 679957)) (lf 958565)) (node (node (lf 783705509597364358) (lf 810742496027377708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 1022418280549646358) (lf 12550824083) (lf 12550824083)) (node (lf 1567320846489043020) (lf 7674674279463350894614) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3383707)) (node (node (lf 10805780629) (lf 98961281613876) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 1022424880169648188) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642341) (lf 91270471270436) (lf 66528037642341) (lf 66528037642341)) (lf 3490127)) (node (node (lf 125906229502117) (lf 17046683724) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 96766418878476) (lf 7047028807) (lf 7047028807)) (node (lf 1135039063399366828) (lf 118760007204926) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539327))) (node (node (node (lf 1171591) (lf 17046741118) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 9298194966416557129828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610110881991) (lf 7010483405318030360596) (lf 122610110881991) (lf 122610110881991)) (lf 8523800631)) (node (node (lf 10805715087) (lf 94563235102764) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 1022407286104293408) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025179345) (lf 999913476552523798) (lf 123710025179345) (lf 123710025179345)) (lf 3162391)) (node (node (lf 10805797013) (lf 15301640246) (lf 10805797013) (lf 10805797013)) (node (lf 4228341815) (lf 16845881406) (lf 4228341815) (lf 4228341815)) (node (lf 136905372803241) (lf 127554355527716) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 1035920284480454790) (lf 123159932829786) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 81373390077966) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 14899871824) (lf 17114718383) (lf 17114718383)) (lf 11678048302))) (node (node (node (lf 1253521) (lf 119855827861582) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1022431474018287628) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709622509769) (lf 999907978860085268) (lf 123709622509769) (lf 123709622509769)) (lf 136905573990584)) (node (node (lf 14161191059) (lf 11677564974) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1022421580024102948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 57731139018789) (lf 103364428267546) (lf 57731139018789) (lf 57731139018789)) (lf 3375405)) (node (node (lf 2214813719) (lf 119859250413626) (lf 2214813719) (lf 2214813719)) (node (lf 4765294659) (lf 124809469689944) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 104465416306736) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 12416524455) (lf 139653278580836) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 7305604285601620901902) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1085498367650955440) (lf 1089590))) (node (node (node (lf 10403045515) (lf 1080987064797626464) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 15234875406) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245001371) (lf 84672461881366) (lf 122610245001371) (lf 122610245001371)) (lf 139105000128700)) (node (node (lf 963853893275631750) (lf 9298239972726016966702) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 1022424879364341808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798918) (lf 999895885037305888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 123156108083344) (lf 8412697184591615311930) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 127555697705016) (lf 7584194661) (lf 7584194661)) (lf 3408249)) (node (node (lf 11611234443) (lf 1035945568885194828) (lf 11611234443) (lf 11611234443)) (node (lf 131956429430928) (lf 7231916388498450808846) (lf 131956429430928) (lf 131956429430928)) (lf 2007219) (lf 1135009369605242938))))) (node (node (node (node (node (lf 1335429) (lf 1089614) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 1035951066443415628) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 101164599672846) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 1022418280415428628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956382669815962) (lf 7674566193072293806102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1720444884832141374)) (node (node (lf 3825410071) (lf 12080218164) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 11812167728) (lf 105016045559987) (lf 105016045559987)) (node (lf 1071984270166999238) (lf 7674701306558673305632) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3522875)) (node (node (lf 12013854883) (lf 9298194943326812946490) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 7674521151578461880332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 108864268189756) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 303109) (lf 16107044869) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 9298140915524447191126) (lf 103915728511117) (lf 103915728511117)) (node (lf 565269) (lf 14899331086) (lf 565269) (lf 565269)) (lf 16712114357)) (node (node (lf 1140973581) (lf 11543347244) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 972859989528608790) (lf 31339638464533) (lf 31339638464533)) (node (lf 1144037465621479638) (lf 7231979443291280621590) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293449)) (node (node (lf 14564139161) (lf 9371972909123995729972) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 12617277500) (lf 12685107381) (lf 12685107381)) (node (lf 136904835916005) (lf 7231952429390097743908) (lf 136904835916005) (lf 136904835916005)) (lf 3359063)) (node (node (lf 8412526040113757855876) (lf 16107044942) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 107761535320076) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 999913479639531588) (lf 8523735143) (lf 8523735143)) (lf 11543830572))) (node (node (node (lf 335889) (lf 119855693643852) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 9298276032309361573990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917878962176150) (lf 7010555462912068419604) (lf 999917878962176150) (lf 999917878962176150)) (lf 66528305946681)) (node (node (lf 14026940557) (lf 1080958476085723180) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1022425977802244128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1013431976446263456) (lf 6493974574551758274586) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408159)) (node (node (lf 12684845197) (lf 139646433067062) (lf 12684845197) (lf 12684845197)) (node (lf 4228309039) (lf 1022435875957178438) (lf 4228309039) (lf 4228309039)) (node (lf 9150666052579047833768) (lf 103365233573926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424613)) (node (node (lf 3288670247) (lf 138553095848026) (lf 3288670247) (lf 3288670247)) (node (lf 119860392116362) (lf 7010438366023221690382) (lf 119860392116362) (lf 119860392116362)) (lf 13577312605488510992432) (lf 1135002772669693998))) (node (node (node (lf 1646761) (lf 981902375571374166) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1022399588314824718) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136904298930329) (lf 14899380244) (lf 136904298930329) (lf 136904298930329)) (lf 1040507)) (node (node (lf 14161240211) (lf 125356003328046) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 16845668388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132901) (lf 8560145018799807512602) (lf 130307766132901) (lf 130307766132901)) (lf 3522863)) (node (node (lf 4228128783) (lf 136351925076026) (lf 4228128783) (lf 4228128783)) (node (lf 14161600707) (lf 127558584352872) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 118759067680816) (lf 1958115) (lf 1958115)) (lf 3441009)) (node (node (lf 12416589993) (lf 136355548954736) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 6789122473134578204686) (lf 62128917192783) (lf 62128917192783)) (lf 958515) (lf 119855827861558)))) (node (node (node (node (lf 1335431) (lf 14630469637) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1117018059967332428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7674701296663068655630) (lf 14698569923) (lf 14698569923)) (lf 8389599349)) (node (node (lf 9887797121270329483268) (lf 1144040758250029158) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 1022431474555158548) (lf 3691421747) (lf 3691421747)) (node (lf 745549) (lf 7305658333195195957270) (lf 745549) (lf 745549)) (lf 140204511707358)) (node (node (lf 3825475609) (lf 123157382692916) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1022424879901212728) (lf 105015911211163) (lf 105015911211163)) (node (lf 1071983720075411622) (lf 7969876233336327274528) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 14630469708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 7674566187574735667212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 127555966140476) (lf 7315497005) (lf 7315497005)) (lf 3473789))) (node (node (node (lf 1351813) (lf 16643981317) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 9372081014206750490710) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106587159) (lf 6789077440436839301140) (lf 48934106587159) (lf 48934106587159)) (lf 1135043461982748852)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 1044959918186889238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139652943790294) (lf 8560145016600784257046) (lf 139652943790294) (lf 139652943790294)) (lf 3244301)) (node (node (lf 12550627475) (lf 1008908577555300406) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1022425979815510078) (lf 16980091067) (lf 16980091067)) (node (lf 136904835915945) (lf 7674692301558441803812) (lf 136904835915945) (lf 136904835915945)) (lf 3490135)) (node (node (lf 88859811120682653817520134) (lf 119861129461846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 118756651761676) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 127556503011396) (lf 8523735087) (lf 8523735087)) (lf 981879285827190828))) (node (node (node (lf 1253511) (lf 126452897726540) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 1022401787203895308) (lf 105015240155303) (lf 105015240155303)) (node (lf 1777753) (lf 7674674278363839266836) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 7674638256168252850316) (lf 9298140892434703007788) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1044959918857977888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827491) (lf 7674566195271317061658) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 12684796045) (lf 1117018059967332406) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 16845946950) (lf 140200551866543) (lf 140200551866543)) (node (lf 909411) (lf 14899527718) (lf 909411) (lf 909411)) (lf 3424615)) (node (node (lf 3825541157) (lf 136354475212896) (lf 3825541157) (lf 3825541157)) (node (lf 7315529805) (lf 999881590177972238) (lf 7315529805) (lf 7315529805)) (lf 132507057856721) (lf 98965106819124))) (node (node (node (lf 2885787659) (lf 1135024762902249558) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 855762001170251790) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117012018962432152) (lf 6789095455934860443670) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2089211)) (node (node (lf 810731505810817156) (lf 139649654702126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136351858458792) (lf 1022424878693253158) (lf 136351858458792) (lf 136351858458792)) (node (lf 9003074085041039229092) (lf 8560226083593100328986) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565)) (node (node (lf 4228046863) (lf 1008908577555447866) (lf 4228046863) (lf 4228046863)) (node (lf 6778626117) (lf 16846225512) (lf 6778626117) (lf 6778626117)) (node (lf 1859787) (lf 8560136028093227171896) (lf 1859787) (lf 1859787)) (lf 3391859)) (node (node (lf 3154485291) (lf 139654620758136) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461298454544) (lf 7969714093854136991758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 811091) (lf 138547525812278)))) (node (node (node (node (lf 1597579) (lf 15033475168) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1117024657037197388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973368901) (lf 7969876223440722624526) (lf 5973368901) (lf 5973368901)) (lf 8389566565)) (node (node (lf 5301985295) (lf 95669054717996) (lf 5301985295) (lf 5301985295)) (node (lf 12148170915) (lf 16845537300) (lf 12148170915) (lf 12148170915)) (node (lf 1024097) (lf 7305703369191469744150) (lf 1024097) (lf 1024097)) (lf 3416479)) (node (node (lf 10805780631) (lf 136351522422836) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 15235219512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273498697) (lf 118757993938976) (lf 57731273498697) (lf 57731273498697)) (lf 3342663)) (node (node (lf 125906229436579) (lf 16107044940) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 90169349013516) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 108864402407486) (lf 16980484325) (lf 16980484325)) (lf 3441023))) (node (node (node (lf 188423) (lf 16912523388) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 9298239996915272777818) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 5903651739295679725588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121147447)) (node (node (lf 5436088337) (lf 136350985551916) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1022431474957811738) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223393) (lf 107762206408726) (lf 6510223393) (lf 6510223393)) (lf 3195157)) (node (node (lf 14698373275) (lf 14362001462) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429913260) (lf 138003609010238) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136904835899593) (lf 108862657576996) (lf 136904835899593) (lf 136904835899593)) (lf 3473755)) (node (node (lf 127005338427555) (lf 136353804124246) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 5903624714399380570126) (lf 14564335817) (lf 14564335817)) (node (lf 16175194287) (lf 127556637229126) (lf 16175194287) (lf 16175194287)) (lf 1144008871808172037))) (node (node (node (lf 1253509) (lf 138547525812300) (lf 1253509) (lf 1253509)) (node (lf 131404458762415) (lf 1022420478901846028) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526963769431) (lf 103364025614356) (lf 66526963769431) (lf 66526963769431)) (lf 136904835801273)) (node (node (lf 10134659219) (lf 102266258800686) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1022413883442593828) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859779) (lf 7010555466210603302938) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 103364831690892) (lf 12482871354) (lf 103364831690892) (lf 103364831690892)) (node (lf 139650796044462) (lf 1044959922079203408) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 101166881374256) (lf 811051) (lf 811051)) (lf 3359083)) (node (node (lf 7046897705) (lf 131956697071716) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 6789095451536813932558) (lf 44535523106831) (lf 44535523106831)) (lf 1085498367919587536) (lf 1026919677798285319))) (node (node (node (lf 10403029131) (lf 1135026961925505114) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849709) (lf 124809469083662) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586587) (lf 7674539171474529533974) (lf 6107586587) (lf 6107586587)) (lf 14020088513050675347516)) (node (node (lf 84023517546404981246148614) (lf 8855419035764380090414) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424494424216) (lf 1044959919260631078) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1892455) (lf 127553684439066) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 1297089471455625232) (lf 1080966172667134010) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 7010402336126691033100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 107764488110136) (lf 1663147) (lf 1663147)) (lf 3539315)) (node (node (lf 11745468587) (lf 136347495546956) (lf 11745468587) (lf 11745468587)) (node (lf 131956429430984) (lf 7305658328797149446158) (lf 131956429430984) (lf 131956429430984)) (lf 2056437) (lf 12483354682)))) (node (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 1144039658134208590) (lf 103915460059301) (lf 103915460059301)) (node (lf 5570600981) (lf 8560226076996030562318) (lf 5570600981) (lf 5570600981)) (lf 7852564533)) (node (node (lf 79174434898054) (lf 11543167020) (lf 79174434898054) (lf 79174434898054)) (node (lf 837768498751226002) (lf 855766399216762902) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025195735) (lf 999900282412793878) (lf 123710025195735) (lf 123710025195735)) (lf 3178761)) (node (node (lf 12416393365) (lf 1080962874132234292) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 1022425979681292348) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500738601) (lf 6789194542823244169252) (lf 66527500738601) (lf 66527500738601)) (lf 3211601)) (node (node (lf 6641602578041397330052) (lf 14362001486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 7231952416195958210572) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 14899724350) (lf 1957999) (lf 1957999)) (lf 9060139013))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 9298240002412830916708) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 7231844334202947633172) (lf 122610110881943) (lf 122610110881943)) (lf 7986798679)) (node (node (lf 11879456911) (lf 963864884029259820) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1022408385615937568) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025179297) (lf 8560226081394077073430) (lf 123710025179297) (lf 123710025179297)) (lf 3211543)) (node (node (lf 10805797005) (lf 16107044918) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 1022425980218163268) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150666052579048063176) (lf 6789194543922755797030) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761)) (node (node (lf 1035923583082487942) (lf 125358956118106) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 5682272792713718054926) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 127557308317776) (lf 1974385) (lf 1974385)) (lf 95666571935790))) (node (node (node (lf 1384593) (lf 125353386082382) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 1044959917515800588) (lf 131404458745999) (lf 131404458745999)) (node (lf 136904298930391) (lf 108861583835156) (lf 136904298930391) (lf 136904298930391)) (lf 1121530463204868280)) (node (node (lf 10403111059) (lf 11677581358) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1022425978070679588) (lf 1515577) (lf 1515577)) (node (lf 107598678076773038304280644) (lf 7231979445490303877146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941)) (node (node (lf 2214813711) (lf 123157785346106) (lf 2214813711) (lf 2214813711)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 7674728336952530599984) (lf 1941731) (lf 1941731)) (lf 3539307)) (node (node (lf 15637749927) (lf 131956831289446) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 7674539167076483022862) (lf 1712209) (lf 1712209)) (lf 1085497268139327664) (lf 1105974))) (node (node (node (lf 11476787339) (lf 1080987064931844192) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833297) (lf 16845488142) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868874) (lf 6493974572352735019030) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 139105000063164)) (node (node (lf 117657945956486) (lf 9372080992216517935150) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665754) (lf 1022435874480783408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798886) (lf 96767761055776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 1335331) (lf 8855419042361449857082) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 999880490532110348) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389533805) (lf 7969849227131725791292) (lf 8389533805) (lf 8389533805)) (lf 3424633)) (node (node (lf 11745452195) (lf 1008926169741606988) (lf 11745452195) (lf 11745452195)) (node (lf 1080987069898621072) (lf 999895883829346318) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056419) (lf 1135009369739460666))))))
set_option maxRecDepth 524288 in
private def p23291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e442d476f8f161dbc2fa4a7996b62d3c1eb8a7e90b7180401f80430892216c5b28431169d1f9601f8ab2891b00fc338866f0bee19742468ab30fca0b5458d47e580822bea246c44f0fe21f9c3f587e30b4e123422f87e5080e0e0c5b7448d891a1fa23dcc7b911420c7c44d47b986420c8c48046b78f0a1ada2bace7d14020ff42ba84db0f722d92518c6ad0d411b2e36581768f730dec2108b428aeb15d41fa8b6b0ce219bc25545758cae175429e8a31097a39fc01f8aad007a29e457a80410ad215d401e826516261ee45804af580822bd24ffc49b13fd28c65188569007a15d40208265007e2c6c5848ab314fe2bec3dcc2d504821ee2518c6710cde01a42318e68941312444de4a05940a12242478a08940b28c424a8a049d03046c07c4e7f88ce39de1fa80689ceb39dc73a4e7993e20d0c4764e778cde19cc2ff89f08def1e0437b47718f021dc42fa4e758cde19cc1aa8b3c9ce31de439846b58f061ad26f8c35504c517fe2ff896896df18fc219872d09f92c9638f86ad8f0a1ab2590c12515db032403445ff867e25021feca011cfa17fc2b485f70bb2175c32d8e7503ce03341fe8aed00d237fc021850915d222321fec3fd15db00bc0188b6f15ce13745a143fd819a17dc32d8e7507f92ba65b78afb09f62d3a1fec5690bfe37fc28481e700d219bc331867310821fdc41285a70c722ba413b8e710f4e0ce40f883210fbe0ff43c84ae98cde210433987f70f7a0d0c1a987df03562bb2500ce7d0bfe15a433985f7140237c473b85310bb2175c276865b09de079c066803100d237fc021850910721fdc4128ae906420c7c3d3819d0f992ba65928ae909f62c8273bce7d0ad239dc73c81e70a7a176273ec5690bee14ec2eb8e7b876e196273ccdf1140239f44ed8673165a39e413f8e7a9cfb37c450085750ad219cc2ed89db165a39e406382391cf7258419088b09cf3207440f80689cef37c450085f70cb614f429d8b2d1cf239dc18f89da9cf319cc4b04e778c0617dc48882cb13b600b42ba8321103e22c4034827f012608e26f8ca010c0619cc2fb8e750a622cb46f8865d163604841658a97054a24426f8c53113b614c46f84e758bee1964093865a9be337c418f89609cd3129c5b546d18da21a82500ce6913b619c4248849b140139ce13f80689ce315d42b48dff00d200f413546d38ef21b4a734c5ff0ad219cc2fb85311cd217642778221066d39be06080689cdb049c0344e6b8b1a22c2734c5ff0c4e14c432d82bd09dd399e0f883210601399613b85b704cd0d9e1808e6508f107f62048367071507e672684850af2104420781fd03f2007a3acc32b0eb138c633785bd1c613996383870d0e71398e33785b90d213986335833f1c6d0b7632182dc83eb07c40fa818e9cbf03240be472b8f021caa72ec7410e39396e09381e7019a01a272cc70d0e0d38660af8cf08ea31dac3a847918cd60cfc70c46ff8f221bfc342c6670d0a17b417e4e579bc21e1a72ac0670515394e1c18b4c9c37134470d4e518c72169c3414e4f817e027a726c56f0c0a121216ec0f505b9392e1c184fc9c9315040f382f69c8f0ed40344e458a22175a715c6731b920c5c6e5829b053a38aa188c6730cfa19fc2fe83108d4b1a940254dc98ce615dc10282071b911be636587790df11bf639e86fc9c87101c21a4e418b461a0a3adc75b0ab538fe2da868e9c7b19f42fd847e8f1319cc240860906311a5e34b87889c6b38d43954e3b8ce60d3c2de86948d13199c3444e398b5a1a2271bc63d0d0d383e0258e0f05cd11b606f810088d3168c6f4428788d201942364283850e017c1414e358f021e5a719c6670c72169c342450189a21402718c34f0d2138be0ef81d909dd1d5e26a84d903751a7634e87570ab538b63c587329c570f141e1801e9c3b38743cb4e2989ae136400f4e278c761a0a712c79b0ec5388e2d18e218cce1a1270fc4d30c52165c27746e79c2a1e4234dc69b0dcd38763c0874e85e30bc42ad4e1b87061402396c7510ed61cb270cc29305f9385e20184328d07199c3414e158f261e1a372c76b0dc903ee05180a10026017407d4e1381ae03ba708c2e50096383e37d86a58ec21a92281c35f0719094e020850304a606ea168c02f03b2060c0d142c7858e17f41684e0d8812120206dc0dd01b6182a705c3ab07f5382621c860a9c0f039c23d84129bf300b408f80688a0b14141d78df89c0b060c0d04e0380860d941c54e018ce607ec2bc4df9808237e26ffc04103ba01a26fec3510b7a0d526fdc1d305c537e60de801d071d37de68d85c31a2937d609e8141059d37ce0a4814d059d1b463c286d09bdb07646f64df185d614c44884def824605f26f6c041030606f2389c7830e2505c61a0809702e137ae33685970c5219ea6f4c6670c7a0d2c3454de7877201a26f2c7710f021c0a6f1c05d08d537863c986fe87fb375434243f787ee01841fe4dd1899e187c2c48dd0862315941884ddf852a0b3a6eec4d309d9376e1d986589bb304b41824dd78c36163419186769bab1e54380c78b0e01374e14882fc9ba30634271475983f60c52178c78b0eb10bbe178806305dd373e307858b0ced37361af83a90c4a0dda3cdc7930f211a6634c879a9b97121430483169b9312142078411003d371e1de838307b1150602e8063051514fe29f80670a81) (q (ReplayFast.packedGroup 6 0x7d601381f48ed319ac733476182320bb207dc03f01f51d763338e368eab10e470343018cd60c0226fc4cf09bd03ae01280ea89fb134427e4191804e06420c7c027031d0dc60148370811b008c046408980460222045c0230115023e011808e81ef00dc07b4099806a02620d7c039035d06b601c81ac836300e40d8438780760e1a1c2c03b07091a1e33386868e8b1e2c3a247418f261d72393c7930e4d1b563b086d48e471d843aa46e98ec21ba2386c7610e451ae63bc86b88de71c3437946e38e1a1b8a397c7410e5d1d6e3b5875a8e7b1dac3b447118f021dfa377c7810ddd1c2e38587108e4b1c2c39247178e161c5a375c73d0dd51b6e39e86da8daf1cf436b473b8f0a1cea36cc7830db117d63bb85f48edb1dd42fa475f8ee617d23aec76d0be9156e3af855a8d531d742ad404b8d52012a353c6a700951a86350804a8d3f1a7c02547078e0e1c34399c79d1c4117b61a2812d05fe17cc33383010ab217b42a98e210f2a1e2c39984789c73199c71c42fd8cd60bf2182c66b06090bfe33582fe860719ac1814dcf8cca373a23cc66908f1138626784e089c7133c2714de5808637926c9c03d1b253a0601f8e808c0319bc3004e4f807a393a2fbc4d50bed05fe336817e83fb010c0fe47598ce61d62732c1f71cc938fe3378e3e84a7076c1294e2f89a638ba709c02d1c2511b601f846c9c4f16b47134e0d8ce23832702c1d91c0914160ef8504837301040dc41bd808206f20e0c04103810e3e021838e8727010c1c9438d80860e321c5c04307150e4602183908d2719bc34946918cde1a42347c66f0d1d1a563378694837f01040df41a1805e0682241c671090512063388480863319cc18c44878ce2121a23fc67108fd121633884848cfb19b433e418989b206221b5c4d706d5028e01e80a28a1f135428740fd807e03f2080c03f020103fe01f80fe814300f4050409d807a027204fc03d013d0256015809481df00b407740f9807e03e2277c4d309dd13ce26984f28a1b1354286450b89aa142a284c4d50a11141e26a8506833f00bc0cf41a7805e069a0d1c02f0345069601781a486eb00c41ba437980620de21bbc03106ed0dee018837a862719cc18943158ce60c5218bc673062d375e3328dd689e3134c27844f589a613d233fc66d0cfd19ee336867a8cf319b433c4e11807a38425b5c02f16d5129e2c884a68e8f16543a34e4d8ce239323abc0410ead37360188dcc9d0708441068b969cfb03d44da4e75813a01fc04085789cd330a40af8cf69c2b27a4476826f11711c766818d890972362a34cc01b00260f1a2d3c15b02aa01dc04a44ff8b4e13fa345c6670b5a0f6c34586990e3938460608d929bcb0d941c64dd38bf219626c9c081013d364601e804104c9352631284d309de196c0f18bea9a6718942988658861f0c3c2bc4ccd8b12063410a4a31946236ba276c6251bb613b242dc46510b5321608d81190cb92fae32c865b024e0bb25b7c9e3070626e25b5c051001e068a5b2cbeb190a05a46664b5b8f361d0a5a1c4d10b5619045a14b3d8b0a185c0f9834316792d3e0c68d32968706ac27f4b3d8b5e1bfe33286fe966f0434708443b8bf610ec32e4b1b899e1d0c37684e10556144416f865a9627185c2c286778cca19da54bc4d5152d2c06718883c8dc31dac3704afb9a62315c1538d7095ef20dc57ac49b10052b9e1938ad3805a00bc3138dde956707cc6e94aad8612054a54bc5290bed29e610d8578848b298c0d4826d0489298e29485b30bb11bfe33b8e150dfd1c6e3b5871a9463352427d8da48e930a7c30546f18e921dac3784a019b2636442188ca68e8f00ac017827703ee08da36fc7470f021b7a423c56d0bb51d3e6f285f48e63071457b46a39462012a331c04b1462023a301c05500b20a02300c5b50d2117de2d985088aeb117c32c44a789a6129a2b4c74f0f021c62253c6250a6213b20bfc17f0ce2129c24d848f10e9140e3b58748894f21542488846891b19bc339825506ad0ff61a5892887df169c27e41bb8ef21a8c025417f894e17dc73e83fd0a7a15a42ba85db140239d42468aed0a52144426d86630c0616fc3228b5b15a60fbc32b850300d2118c08d8121152e1cc45a7839914f2009455980371636043c5ad80b70ad2176c300820904ee06ec00e817f06ee298c57381cf054e1b4602586d1031d298e5a18ab316362d6c168822315f6298c16a83cd126529e630b8585099e0b34165818b0636138433b87470f021e32300c6730c011cc654b8025016e180c33985f7071e00741af8b43073e06ec13b81a1059a180619b87b9165906ee55980371636043c0dd8afb05aa07247084503817e09ec53f866f0ce6059c1ab8b3c87df2d6c2fb8aed15a602dc3228b65074a044425c83ef0e421de4398845b085a19c433784af16d5129e2fb8e7d07fa14f42b485750bb6280473a848d15da14a42df864516b62b4c05b84a70cba2d9408884b90a060e4453c80bf00d20464556450396b62d941d28601085a116c39887790e420fc42818a79089202fc08c80688a07140c1e58b42894f129c2318069017e29e421e8b6a894f19c4337839114f202fc0348b6b08ce129a576cb210fca197235ec7830d792ab6338866f0ce612bc1aa8aad02ca2cda42dc46700d11f960918aec891b14a428884cf007a010c24686570fca) (ReplayFast.packedGroup 6 0x373601d8c1d1b9a3f662128c1a8faf00ec60e803917f214146148a7f02360eb407e846f01ae189c6e686550c4a2ef460d8c0705a22fd415384dd0fad3f5e7cb80f894ff29fc01d8c1d1fab110c6134a7f94fa29fc7cb81009fa707740de4e13822a384a7e8c183033d3af62878ebd0a0d3bde27a81e51bb904e609c8ef689bf184426f4fcf8ba617342bc4f9f9f3e1dea7e6c1e3034d3f2e2d985290bad177e76786828bbb177c2ae85dc8f0313443c04fc9822e03f27e3c60908f6372418c4fc5851e190c3a04695894a1a527e1c7670b893f061d583909f7f046407f4fbd88121112365c1bb0d953aee28e864a9b5b36b475d8dc09f77127c7064fb99f4a13827dbc1e105013ed67d2864a85fb38842a982fc88331bbc3888771055a106432747678e221d9a7d9c5250b66175a3afc75b0ebd376e1bd83b51bb53ec6250868e9f5f07940d34fad876a0dea7d5c3831c4e1e6438d83d88bcb179c2f085e50c1a1bdc39582db086a0b7c227865c9f5307c417e4e25830606e23b2c5a30c6214747128e208e8b1d143b24fa78a3a13847d2864c89bf147426f4fa58e8a1df27d1c1251f43032c0be4f9f8f361a0a7cec61b063e19da77dc5991df5389671285c4919f3e7474048cd919a122424b88ce919b233424888d09f3b03840718f9b8ca6182a7ccc0fd1f2f038c070860a9f2b143c2a14f938536081418b4f91823207741794f8f804602cc34f4f8d8b9e172c2bc4f8b858203ba7c4c5910a891c5e31684f48d8b1c5c3624f878b721a527c2c54700c611c275cc3b9076e019c0328eb905e93e0e31386589f0303342004f7f80ba11c27bec0c707fd3cbe0318f2e9ef700040d64f79875e0e427bbc5c31b893dd632b85469ee7078411d4f71873a06ea7b7c06705113db62b1857704693dae0e78027006e041c3524f6986f60dd4235846f002214e442d4f678ea21d7a7a7c0bb1e9d0396072860a9ecb006c1c546d7830a068a358c6d70d613d8e27483768d9f1b6436747e586be1f9429383769ec3274c7afc99d093227c27aec0750176027a7adc66b1eb21a163ad87050f321a127acc5e90be23d5e7108f559baa0bf27a9c1e103453d460648dee9c8f00c472347b98f72246445c831d12d13d3e03a80949e9b10242234f4b8e821dea7a4c11f057e0bda5a3cb4715e613ec5af448d817e095424687849e8f163430c86769e8b18e47198e1d07dd3d0e074801e9e83019417a47e587521f9279fc7110f2d063e0c0818e9e7b088c0d04f3b822e03fa79cc0bd01411afe07586b70d7d3cde2d78e2097d305a45f44f358aca0c5a799c1d10d493cc62018f009e1b161c7864f2f80ba0a22796c6310d0d3cae31186589e53037c07e4f2781ea0b6a4bbc97707c225c2792c34512c93c8e2cd867a9e430eec2a44f1f831a187c2704f1d86961d7278dc55906093c661a686868ee70c7c3b94f178c5619ea78ac6230cb93c4e1a081f30eed3c46057808e9e1f06341554f0d86de138a76cc19d059d0c4e19382951db20c9c1894f0b83c20a22784c3c10b620f72783c30b0c151a6e04b83bd0492156e34d855a9d4718b47514f058c5a3772717c6251c5d3c0e03a801e9e0303d422a84349dff03d41c184369dfb045407c4efb833a13ba77cc4d10c821dc2189c29506252ace2d88ab29def081c18a4247812e16c41234ef582ba058465542dd85260b72779c76d08693bc62bb82389c8703d43218e4287b70f0404b85b107b50bfe14982fe9ddf046c07f46f385561bcc2fa4eed8b7a1a42775c12508e601840be4ee982460bd2773c05d08013b9614a82ca9d570cac755422f845e15e2771c11701f13ade2018eb69dc306742cc84f49c5704dc7154edf8b363b7619a867a9db70a543054ed9862e08041ac4ed780fe028a76ac12300d110be21787709da70d8c1ba4ed18b721a3a71ace3508693b2e288837d0a0d38be29385070a1a15742dd8e2f1d9606e2767c6e70ced3b362dd85069d97060c2774ec986be0e2a296c52d1d8e19623b6c72f0ed93b1e2dc83ad0776141a762c5b90a1e141c0ef85489d8705ec2664ec182ba32c275fcd151a260f5c5f94ebd83be06e275dc42518cd3ae632c862705d91c2e385804a9d6f115421945378b2e18a433c44ed8a6e13b275ac07d01393ace06f8eb1823203e2757c1eb0a853ab630885150c993aae0fd83169cbb0c9c18b475383ce0bb23a6c3c1080e1d343a98e2d1cba1cbc23c83dd02d210da754c26704d207fc0de4ea7831a1e2a375c07d014509c635386eb04e13a9628a8dd98b0e3762751c19d05913a8665884311b393a7e0eb81c909fd3a7619783509d3703dc35e869e9d3301f47274e9780fa027a74ac5630cf13a4e2de868e9d2316f434a477587c21dd2747c0c101413a3638d87369d1715ac3474e8997e605945e84e8783c2069a742c6230cb539fe0f485429ceb006c07c4e6781be03e2725c61308b2192a71ec6a70dd609ca206c44b088a103407c4e37893e381e204847e9bb30dbc26f4dcb8b360a0a6e3c1f306092c6e05f80a0956707bc3ad47e586be0e3a3c9c4550c951e2e30f8b1a8cc7008c33141f98ce207e21b3c66b06cd1e1601e8e748f070fcc73f44ed89a613b23c0c63f1c951dfe3388e3c8ef319cc6e547778cd637623bac5a91b8d13fe26884fe8ee719ac55943ef89a20fba3b5c1e70fc9))) (q (ReplayFast.packedGroup 6 0x42562938508a127056c06285a6a123065c00f4d5b86c20dd2025c04b0e4a0fb2623cc470846356a847c63508aa193a846c12101dd0e260218389003d422e033846ea1130334145436986d2104a3c4c7890aee120a185c60906161212843c2631c9e09aa280c5a907061d342805085802e104a841c2f505991cbe05f828a886f1cbc21b4ef789ea3bdc0cf47638d3a1d8a840c5950bb501fe37580a300fe0c5a83fc4a31d25380e0fe8e03090913862c2861709c141a67fc8efb0902120c20883c5003d3fe620783c308fd3db61638f6d0466050c242455b8782156c12345ab83e616ac2f5c66b1ff109161228a968aa307dc2ca857886cf04b434486870aa615442f583669f3b19fc2ae86908eff19fc2b1877e9d9f3b3c7104e7787e639da3b9cf9d1cae1dca7d4c291063a3ea27d5c2e10c6e193234dc5b10d353da61d98f688ae715cc83f408d838a023203dc11f00f53c063218f008e0f18f43834f858b5a3eaa7acc3bb1f09153e2a78f589e63190c7985043876241a2805c10d2015400e0e290029eeb07ac7ba47e5876a1f92756c6331d5940960f29042834707940d1502186663c5a808c1252041045608a90249f6712f48084f8b89863e8a0c7c1c5031d137e2be84de9e7b047c7c547818b521e0274fc5911f6538960f08f3c8eab18e474f44ff8c7213fa1f7c63907dd14161b1875483b3076471244eb806a13aa1d4c3a90a093b863168ee08ac30eac6f2417f8ac205fa702c02f1c091c1e19f87070f2141fe0728085027530160b18c04a0c70a64831454d866a19fa2a5c54b0a9a3d5a1eec0970b620d3471087990dca1c6c124855907b941f61dd8472a0f704f40a180ce9cdb079c73642d98ede1bd416c5079876e11ba821c3b5208541de01b810903753c160cf8f05034141d60338061050216dc14550738c4a13ba838c0c11d2d068e27481a2a0df044c0dd506d8b7e0fea835cec50a7d41a601880c700d200441bb46e98dd21b32833c0c70129379e0f48de6a0cb02140418578a0c70a5c00f506181820fe276dc6731db538a6099812f1c51417e12680bf0f0941762fd865c8877112c21d84449eff0eac1c6426980c23dfa130c2690ada098248bc67d0c4618ac48b505b8f3a1a2282cc483090a10242565055822e415407e841108fd415e05e8e96a0ab045c071c0e31e521212829c409094a11fa073c6ad2069039607380e4a0a30f44826c06b2099413e031805f02f94136053808a835b06040d6504b875a01a2824c65501b5411e260817ca08b16fc1fb46a3875a049421e84bf08d508f603680b30d4640e2119c2330aca08f2362c0f70d8a0e1a0dcc0190371410e2748544a047049c8115041824e195c81fc3bb08dd40f61d7838a86bf0d7c1d48374a0770ecc235503981660f34045503781660f44045503580da022a819c1eb00d140c609280bd02f940be061817ca05b02f404f502b8a6216442ec5029823603f2813c3ad0715409606b80fca04707ac17b5021876e130c2384f7180763dc280fc005001a01a280ec003001601a2161c2c30566182a80dc3d30115406602e806108e5405e02e805f05620bb280acf970d4d0b161b0837680f703bc15a82c50c1501e603c807b0af1404e21f8a04a0230edc08d843f08d53d8e1da8f629fa307647e8500f80be019c04a801706e9403611482829fd316547f44a0582363ca24ffc36306f1096612c8a05092e27fa12cc4911409093612682590af11ac6063807b0129023604686b1031d402e06982a701d51b6e02e806507f11a9e08d843f01f90b8e35386fd05c506be36d81aea013018402f8377088300740d140e38882038c07e4e8181be3a026f1c0611bc5401e0e2818103213b261d48ec89bcf03346f34b0b88622aba56cc07d1c512a261fe896b067a250a1fec34507f92a1e5448ad916160aa45434edd8b3617e476e5005854a04340754ae38a32275250bc4d515c60dbc50b8fff8a262852571c51d0a2a0dbc50947319ffe1cc457150038552063a04ec0bb01394006017802b04753d4e036808895b7134c26c8f5295132b6c54482a315092b6e15282a715b53ffe0e881cb15a91b460c086d094bb02bc05b8a5c9ffb0b047ed409d80ea02727f2c3ad1fc93fee2ea8eae951b2a342188a809ff31d6c38283029fef019403382f68ecb15f43b249e18a2627827fac91106de241a7edc4d309b23f6a562c4dd15893fce01d8037154538f605a8e3c9fe3181426a84d7071a112258bcb6d16c6192458b4fef877615127f6c4d309b207940d14feb968210945b14fe984fe176a7f3c4d309ae0dda7f2c4d509ae10f41c744b996c62d6425c8ad09fc70b5454c4fe189a6135402980510a852c3e56c84dd161d21fe26984d510f621e4289887e9fbf0b441314e7b8bf20ee473d4fdd8db21a7a7edc1e303452d7630f84dd05552aae5a48b5d08622aaa7ecc2770bb13f560f582ec9f23134c26a806500c6150a77dc1350262007a6e6c5a30c62388253fc62d1df513ae01b84eb17a11f6e2ae856504cd1f5e1d6846e8a0b0d7c1bb44eb807630747ea803b183a1f5c61184eb00ca0ea407e8c1b01ae10945de44eb8fae308c01d8c1d00722fe42828c2909d603f408a8423177913ae53f801b01ae2ef46e684eb0c5a0ddc7ec44eb94fe00e45fc8f91180e19243ed8425054e306c5fa84eb06ed) (q (ReplayFast.packedGroup 6 0x7cc3ad4ebb8c5619f274ac6151f55147e33581f10b061d6a0fac51f03e927d63088eba8bdb0f9c1f589f48a4b14946f643678bda37541b347078c6e183c2a9454b8a6e19e42c989d685fb1c1c18d86131d2a18dc17e89190662266c18d8293067e152c45c81f11eb626aa383c33306360bf419a831b113607c438385ad12113a5631b85528903120424185fb1d293b3e2d68e20968704840a948f38b5e23ca2a9c293067e152c33b85531d9d28262b1856b0bb1089626490790995086610c82250af123ce2d688f2937b0364846450b8b66142a4d8c4d11ece2d0a3aec34b0eb924ee04b8c128eef0ab449d4727812e3c222abc32f1bd50ab6156910313790ab6156877721fd0ab64e88a09055a274c87f855722260c2439389b11e6343c42074727a1fe1c9c79842ad93a228242ab863706724424889831b21fe1e5c87e82ad121d44560fd8280a227274450490ff1032205c7155109a21238826e6c613099e3732881c48f132113be2c8862d09dd43fe87f831b21ee257c14985570672184c19a8333115e243c1708fa90e061bbc155818d220543fe4c890ff091e26f287fd0f71bd6272c4c890ff0c6e438c33f89b10b26115426f89cca2033ea41568702a1ff0d542ab4ecf8a963b3a2a9c7870aa637843c84419883219e22fac6130be942d600690b48a4b16cc29244df8c260dbc26f50ed8bf6158c242475d9e621cac3ae42ad8c6e0b8415650b5809e03ba34dc34709a21a6a84ec1e71bf1373684e90b48a9f43fc6e644198bf611fa17ec2e1067e0a4c318866b05fa153c20c4f01867e0a4c242812b1e021a1a20bc4171b993ef60f887069d970ef42e28ecb07b13ed6268851921b13aa613081df1d5114962c88524882b10543b8469b83561a6a67cc4a51f792cee20d84df8a3a3ed426f477788ea0be488545578aae43dc34ac32f0621155e87b893b0c6e184c4af866b05261a544e9833f0aae27346e6841716761e5c4e5871119f21dc22abc69513a6442487b859312be24ec19f86370c2638843cb87110eee0cfc149866b0aae1dc418d84cf22013a963098ea49e0337541824cf98b2e1dde87b893b0c6e184c810890f05c2105432746958d2a257a0dfc1df037d1a5649d86370c260cf42ac89bd0eee33e434a84a5134623942b5809721da1bac60947778cd619141438f011361156619e82930cd61014096911108f215562ac85550e9e1dda87bd0f713a11c9e393877b127643f484782e1121d3c0649d829308aa100c31b8613067a3c04598876ca2230cf4149812d0e7139063188e40a1b3184c20190d8a21f135429f8b6c8dbf15f41378f1f0dbe3332886c3451f5110ce2d984329eaf0d0c2d781f31ead442e4de895f21d70cbc87544178a3a133c31886670c261e643cb85030e22105c3b842678aee099a884c5ad1345441e18191059bc21d0a881c537139544066f589caa1ff1e543808fa88a4b14942ec50c58782431287ec819102e42f287dc56d047143e62ca8236947704d41e284868d0716b434147938a3a28ea219c63508aa100c395871108663b2c3c950f7893626427a3c3211e8d43d62be875a8b5713442d5475d8f2e1d72879d0530ad6103a878c56b21d943be2528e3ea1c7438c6fe840e9caf164c33c47699cae1da2277d09109dd0ade15b860aa19b05f486650eb8cfa17ec2fe90eaa1db10242528486a1d704dc18b90e98aee12127adc5ad077a3d6a67cc5bd0d292fee67c8c9302c62fea5adcdcd16b642d22abc6670aad07fe72681ff090917d628e84df0842192a17ec70305f9155e2a785f50ee2396417ec79705f9153e2ab854ea1cf362c6c2842518ad15462db85508817111c225840b071943960ed8280a1c712943494f6f80c23dba870c32f0cfd104609b8dc8881f129434741ff881e10440ff8578a1bf0ec41bd50dd824a05f2859d07d077642ca86dc5b90a0d436631a8f4b0f25435e1d9837aa12300c401784f489df424427750d5826e080472e50d38b6e0d62868c45f1e99433e26e8370862b080418c831505360a74185856b078a0f0c8438041003d4336015802d02a5432e233845f01f93bde3128ef69cbb0a5472e50c9874e06ea863c5fb090943162d8875a882f192c20b84dea1870104021850e883318dc1478418a1832c941f650bf865638aa85ec3271c5513c62cc84f08d5304dc7dd42ad851e0ab2069c0d301d5171e2d285c6886f18fc26883c1070610dc3544203803600743a441ff840607fc00f42ad8c261bbc38882ad0846193a85dc4d10b521d6a85cc4090c1542de24f8fbc8f27184c3c9508f8c26423a85ac36f09bd1e4e31a8792a167018c2a447458b4a14742be836f07c6137c3a285c4a1633d3c0a950af8b721422856c0d901dd1ce633587350e721dc472c8557060910663098418a1570ecc1ba474d87061d343c04c51894241a2626cc511899429e2b1857704754216842813a8e2f00bc015823289df1c5c85384eea1533b8453f90a7876a0dd2508c5810afa2842852c01b02753b66072813a9aeb18b476c4d01836e17da64fc0c50129314621184271ae930166028d00989b31342108c50980b301464f50a3880a0f0423c50a180be017417a4a49949228fe51f85151489291e28e8a469f4f15f47d3509f8afa147426f87450b8d42763a08742a1370d841bc509983ce0bd284bc3b306ed) (ReplayFast.packedGroup 6 0x24e315911b012625020facfdd0412446c31886672202133c31582a1068a0c9438486d31336161c4d585ad077a38843cc85030eb63c340fa8dd89fbb126c88d809312653cfe58987870f360d1434349f58c62390479f89f490ab3f743158489092a125c19389c70bfa04dc42b88551b920c5a1eec37d07b93f7688d862b224e024c24b896883633f740d85127892e18ac24a89448dcf1b9c34445538642154a862c1f3218944961b78bc88e731ce423c45598c861562891c5450bb91afe06881030d7d1a1633385ad077a1a123a7c66705261d3c3c851218a7e371288fc5a30d113bce20184510cd60a4c07a86431de51d3631f874ca23718ac313911b13d9447606683faa237189c88cc49b133139862898e60a22f18f42a94f47892e1dda2bbc4a50aed1da63b48f468aef17f42fd8327026e0c5c2bb8486a21f16d47d8454d8bf612842a68fb0a2034404316849b13253e061db8f80a20318b431589da8beb1e643cb85030e2217d2878c9c50a3a26fa520c5190a262902276c62509d940ce29885dc89db16d427645f58c6217d27e1c3f71a29396e1d6838e89db1644298902b1a6613b42eb8e5b0cb53b668328ed89ec303241454f2780fa04ea6ebc3d71981300e1dc9032935b309c0b18cc28edf164c20846d1851e18843b74417838a1b42208c6230cf10c56062828a861706ac4f24081855a25ac04089f1107a210409c89c9040f123c4ce413988223f0a040c2ad12d644044e481370c8a0c4c1778417220227244d682ad12d604e404088ee82730ab44b59101139204dc41e863721aa246c14782070f1a1bdc18a81390cea3eec7b04207a2022724156896b21aa246c420883d217e375c45d413993760ce47934081826e08fc04b834721e20d646018207010204e41858318a203124c4ce50f191de0d640518097068e300a70fce1f1fa2142286cc31f12350d9e1a28366a1a3134c88750cf8746433a767c63b1d9d3c3630e8f0ca11f127c8684dd98c3a3762508c57f14213c7e2c48f1e9eeb0eec7ba4fc3865e04dc18b85fd1f861de22a4c05f0a91422e2c485151e3e3e947564f6d89423db420c8fb58ad63ec27b6c55d1f6137362ae868e96c3128c34746f3881e15ac71b45c58922126c501454d8ad611fa20bc2e1123510561db83f885e7166c2a642ad8cd60a4c31b8415082e1bcc17982e10b8a0ab4489c495120d171648985c485e7115420186130c8a0bca2e2c6f30806105c30986370c8a0a4c33582ef0b8a26ce483849b1231244e29b86f30806105c30986370c8a0a4c33582ef1b9a17144838911091e133c48690d90942145448946f3882a1bcc156849513191bce20a86f30efb126c4c646f3882a105c48582e10c8a3734177898d1372123c29b89af136612841b78ff906f235da179d08f0efa1dbc58a8b61024e422c17945c585c2440484744ef8a22171220bc4ef055a125c24a84590c6e0a4c335899b0c560ccc6f58e571326105c4cb44ef8de610541498f6d093612443358803100a263c4c68c510942007400a80191da226542688fb521b2265c28a84ef13253db687f86f3082a0a4c3358837107226e487889c7094231447688ff9002a00644f184d11f6a43644f4851509de276a379c0931eda43fc37951138b264082770c0651dc1244e7688912a213093c87251018efa2c543b750ff86663aea87ec497133542462cb9090a14f0164017802d00ae0bd41634415882a373417c90e29b9b37340498faa9e97108462d4dcd9e96164c6e6867e9c9714547528fa51c95373619e8dcc9f87158c33d47678a3a27d43b385c49dc301741fd45a18b4214647704f4b81263d2c7d5c9f11edb126c4ce4f4b812627ac4d6833d1b9a37ac4ee87451339373618d8dcc8b8b16941f385c49cc316842e24b3b9a12058c60844178c262cec20b4415882a3d2c73082ad1eb712544c74e619cc210527a5c4891cc21dda770cfc31c95234e48a88d304de226a730c4a305f229fe74983510d25105604984151392024c24889f08de7024c4f84417899e3d2c4fa44158c26024c31b8645052619ac20a8593204214dc33f831b066a272448d88bb05de277420282e1162a06343794415867a105c6e6841514fd373604983350666246c88088ba882f105c53fc0931391105e18d8415812618dc149866b080a37ac4ee89eb1b9a267217ec4a31c7d024e7308415012618ac17e867c882b105404987950e020bf419f82931bd629fc20b8ee11e03164c33f4ee1916a3ea448a4a7f91623ea44884707893e3d3220ac0930b360bf433f40939f563d6c04981ed8936229a049cfab0e0e12440f6841505be024c30787990a061e5c17e8637052619ac24d8993099e161424b877108361ddc20184e3131a062c85382c6882b024c30787970e2218dc149866b0c9e126c4c984cf0829024e30787970e2218dc53f85110c9a0b7c0498ea3892207b2049c2fd0c6e024a0f6c49b131d024e0ce82c701da3a8c3048a7f1dc20ed4316859921223db40f490a900220f0c0348f01012607b411d47079f561c1c18f849b120d429e7dd8e370286429a78dc7011c5a3c6a7d5cfab21e318dc30985589f573eac3ae89b89f57271c7d5833f05f21a044e8849f06aa367a7ecc5950b6e3f627d5c495133517261f385c89e373c6c23c4f67899e161c7844f5b86421c1a784c66b0b5e)))) (q (q (ReplayFast.packedGroup 6 0x17e425c883d15d912e61c68f41097212b432b84cc86170c2c4a1438d89a6135c7a0853b095a159c1bb81eb0abe176c1fa84d509b206f432b838d155a1fc46fc8b0c8fe3135401f87f1111e1f247f881ab10e22bcc54d843115e12ab6256856703d6157c2ed85711b222ab441e8e76955b3d0429d84ad0ace07ac2af85db07ea15c46c88df909aa13640de826304ca17e402b82eb190a048c7f68add155a0d542b886071d2e0c5a556c5710ace09947a785670ae2098c7aa8aad066d2b762b885671b22157c56e44ad895a274a56ecadd0469251e2b385710abe09ec13280c10bb512e626984d507723fea256c9470ae2159c26a84d903d606f481e84b90baa09940608f410a76195c7398ff1095a2da2739c119203e3ac225cd03d1e82195c25c8f511ce540f67a0865709aa134c7578f191d7237bc25c433b92d60cec4a1494793a6135426c81eb037a23bc57c903d092a251a81ec4d506153d0626a81eb09a63d042a24feb9e3e44147d44f4393e243644b54e738ace157c2ed4b1d94ae2c741e68b22961b3fac54a4add8c0a15c4303855f09b2135c11b814f0122051c7a14a8b95ba2c341538a8a95fb17e432e427383a602d41394ad795ae137457e4aef89a6136401781e11ce6068256acad509ba2bba7eecf1304b138a67148318958b38a418b4abd958a2af27b3c3bb1f293c4e26c84d71e253d562af85f90cf13d1e2af85f9029a19ea79fc18d11752c165728b05041e298278cc4d309aa018402f8542871b135426b838c9c7b13542698e3d03d239fc030828b1dba3eaa71ec9eb0bf2196c71e4f139df6393277ec3b31fcd3a9626984d51d4a277275bc8ef04de22ea752c51313c939be2e18b049c9713744ee4e3d89a613544ee89e50a264342716c4d309b208840f081a0886f101c21b4e2189a6135c1bc4e1b8cba0eec73f4ad981be2b6229fc4d309aa17e429f81df0cba371e1dd85429a034064559c3b707fd1b7e0f786de947f117c7954a378aca15b42ec49af89461a4a4c3c3bf0782262a4bdc3b71cdd25e63bb89ce91c7238c13788ac92e7359469c820f1759251632a8e08926f16642939072926312dc48bc4b51b75193e0f6864e8eeb1dd42b4878091b314ec29e8068912717ec22648919cae0fea42acdbd1b6a0f5c61347ff8b72430a283c5290a0d1e463198e4a889b00fc021844c8efb0d1478c8dd51b8d1d6e2188cc28eb3035c77e47378086412a37fc1370eb10aae08c8f28842b1e5438087970dde1e6437085030b1207c4148831d0c3e063478f8791042a0aac1ee82af09c60e8c0ea8b368df315dc3cc42dd867a0b7227fce331c3a13fa1c7c3ab071d1bce31d8e208bbf18fc2ef46c786360c7448b462d899e43d2315c4d509a615122f3c6f902ed178637f85e10bce3d522f0ce210bc21bfa2bfc57f0ced0d96287850906ca40f214dc1e50341081614d82050631189e03f82cf0596078c77445f5994a058c60445f39c620a0a2efc5a91c35161e31c85de8aef140c78644df8ce242e222cc3451c4102060408942812701fc02c802f005a015c841407f80fe123c2c3407f88b215dc88d807f08aa18d404991010c56161c26f849b1442443c24a87768aef268422cc4590936161a22cc45922361ddc24a858688b3024c22c862b221e271a22cd101223618ac4f487450b0d01fe88d807f0eee125c88d862b07b6446c03f877708b2024c315857708f312244e3407f80fe446c31583db00fe446c24d85f5093624ca124c51d0a2a277a03fc4590126446c880862d0c4e18ac03f84a305fa092428e817484933b4451f817480ff124404984590de618b422c809305fa189c2518ed10a7e092411f911b220217f4193807f138614746148097134111663be8458882f105c49f43e587ca256a20bc2ad12c90f9615689368493024c88d862b049223b471883db92d20ab44a042498922446c7a38093049216f483f8fb1135d0ebe01c84168493126c46e41718cd605c2123c407025a11e20baced1224105c609683c1218a1c1439b81751e2504ce1a0812d078205c409987050e6e0eba0bac5f308f104ce0ba80970b620f041a081f30cd6133c372871b218a04cc123824907b615f40e383e51c7905c609683c102e21b1c7168701075f11e42f98dc6871b0ebc1c64133899e04ca384c5d70bb203341fc40938b0e126c04946d38c6a3ada049c0930c5627c22c3c587223624cc2fac2ad12ad161e315899b0da612444c744e1812e2f421f7c51507dd116631589b887bb085c05882148713073c27041ed88b21dda099c5891565024e880911b0bea161c04988550eee18c43158709091e224409989810ffa1ffc4988f1d0eba25e43cc897b0a06127c7528dd920d2261c2888d0107ba2362099c62b2236024c2c391010bea1c2424788910b0e446c31891010c5617ec0f6894b10ea3c743ae8799144e140c7528dd90eb628d42888133025e16cc2838a1d07120f7468088f8912326244488893217a28da384c7090b0e024c3158973128a3c743ca8e2d0eb604ac85189f88eb71a0418947098b0e024c315870912e517d62fa8e408e13161c31589c70da717ec0f6458789361244049898f0936161a1eec5b30bee141c0d483dc8b0f17ec4ab81ed826e43a472e4093a23618c488081ed1e7e024a192c685135507d61de8f6683db07d4049832103d9) (q (ReplayFast.packedGroup 6 0x2ad2022c02b09b2135c586400194c202c420a800113aa2bfa000c78f082a11241c7839314c2029c03a80a516820db426984d514aa0bec00085171bde2a645348acb159e2afc5628ac705ae10c45618a2904aa2af475a8e2d1ffa0542000c2fb072629840538075014a00043ab8def14d1000617d878f14aa1054224838f072601d40228049008e02945a0830b1bde2b2c55f8ac5158e0d7421883870d8a1c5400081ae86170bec1c98075014a37bc54c42fb8f1e295420a8449071e0e4c53080a700ea029426a85f90cbe145c18588c905f62aa45578a9d0fe22202464c5f90cbe253456042fb8a2e29542fc865f08920e3c17d8b1709a613544a789531292232450a494d89aa2b2c5678ac5110319244a942fb928e145c52a85f90cbe11241c784d5162e254c4a48b4708622aac17d8a708617145c185894d1cbd112630288810891253628b8a5500ca04747f88947071e25344fe8b411552109454049fd8bf2197c4fe8b4109a62a1421281ed15262a3426e8a2a93fb2c4416a8af2929b2d042fc865f09a6135454289fd168e25345af49fd968210940f68a8d12911e3e20a839314c202cc03a80a516822b245a8817d023a10945474415882a29840598075159204941c9878e929b13744a644158726029420a439394c201d41c989fd098612f456649fd81662d621c9ca61016618141c9844915162d621c9ca610162029c03a8393149627545a084d5159629d457f84c114aa1d5c5558b4707a627f2525ca6101662d444eac421168122061d58ff08727135426b83928f1f02940be42fb807a00b430284c107f23c4c1db8449095101d605780a900ea297452582fb149a41c40ae8a4e85f702bc03a878f14ba295452f80a914961d5c5298a8b14b613ec440803d15b20bea440cb4109a613540178a5111010bee03a80af0f1e02a4525875714a6297452a8a5f1516296c27d85710c0e135452789d514ae0c5c4b182fb15aa2962528c4dd14a1275603a80af0f1e02a4525875714a6297452a8a5f1516296c27d8b4109a613547168a5109ba275256ac2551d1d01d6054807514f923265a0836d119213ec56a407580ea393c3c74a55877237b23c7ca551eba1e3a558cb691562404c55d4ea5816a05da737c3990d49392e1ce86a495af02fc56b40e781ce1a82578caad15e12d2e2df828a9617134c26a851d0a32220a52ac0b5015e2952189c31306a92bc601d803915e128565af8b0b1695284e2698a1309c6264a509c4d309aa284c50a851d141538f603a807d02b137e60f58df89c5304740be4e2196ae0f5c5a54e1b818643726f9c11702f937b626984d51bd937c61cd906e9bdb175473f4b419c422d025a4cb6d1cde2d6259fcb5507ae2d2259cc1171e512c3e302803f00861122586c03d1e052be606b86a695db00f4586438f89aa135c1c7475783b609443ab4aeb897a11fa56bc2551d692a8e25e846a9537029404f4a8b89aa135c7bf4a6b84aa2c6a533c1251cbd251e30385f91c5a0b2c56d418f8426063a41fc9bf031a22b23c7c0a9016a29aa29fc5f90a7e196a271c5150a26279a1c6c78f02ba057c53341c183820ce41c688ef09c6250c2b88607107a0cf4714896a89c7159c2b8803d008209aa1c6c943068e07064a184ad038223bc27185171eaa0e342fc8841107a20fc32e89e5128e09e442d49e595ee3f7241fc38d1c7920ee26984d50bf2386c32d451789aa13640ed81bc86170c2c56044e395da145c57584e306a9145e28b84e389c62a6c193891a8a2f14441c684e315da2a6c0e084d30bf2246c57c883b13ba12b44f2865f0a2e20fa4f2c511071a134c2fc89dd095a2b5c77e865e907f3bf40a58abc90770e3430385f915f20b3228bc0b503aa14441c684d309aa17e44f289dd095a20ec41f8ea515f2145c32f82711dfa043c587478f953205a453444e39eaa27c454582a10c3619941478a9b0636134c26a89e513ba25ac2c28b1306561e3c3c68aa30a061bbc77c84e3083f107c1574b0d805a136426b807d01b2007a575c5670ae2098c5758b3895170be4150857115da3d5454d838d0abe0cdc57c8237029e0d545454af98ace15c426a8ded1be12bb60e088ee95d7135426c8ae183be06f2551c91b1e7e277254dc5f90abe19ec7d547f195362abc27d8aa286173f8c55f41c1847e135418584d509b208fc0e0835915d50e361c687f10bf23bf47f3865900ca019c17a4adf80ca019c1764add9d6e27aa562cac7157e13ec567488f958a2db23f8c88f0fe20af47ed4aad89aa13647e948c9967e137456f488f91920e342b3855f0bf2223c5564a8595c210945424aad8bb2196484c811f1619223e0938aad11920e342b3855f09aa136426b85f90bae176433d8eb903ce03340de901f203a2bdc00f8737111e2b1657c84fb16992ab61c68b6c91930e345b68ea513d521c65b68b4109ba2b923f8c38d09a62db45a08e4b15c912b604089ee86170c2c477438d89a613540f58f410cae12b41c68fe11f223abc78c8e4707720bb443887f10582232430385f91be61332464c5710abe08ec1458b591682298458283cd11911fc67a081eb071a3e447f08f191c8e1fc2438c38d1fc23c640f58f911c8e3d0417682bf0fe3195c58644b98ae2181c562438d9e82195c1c6860509aa00fc021888f089221947298870871b0e347a0853b03d6) (ReplayFast.packedGroup 6 0x4dc3bc471582ce05bc64346e5900a125440c469d970a0f446594649809e01340be42cd80fe0b32314c43f1ddd161e05e8dee8ad304647eb45438006300a073c02301cd14ae5d08bb10c922eba1b1c3b306ea0d8c03d44fd824a12fc239846b209210e403d438580461a7c389838506b60dd21ecc6350b4a0e0c28c84fd0ad20f6222bc0030cb241740f58ed4811b084c0464401873e0e9c6d143298afa18d422b876685eb169439e871b07c63b2a142c3bd0b4a0f620f9c28f05c2001a099c1190ec201fc7eb405b804e3cca02cc3eb07c625d202bc00300d239b40f4865a80ab000c0668de71cda196a018c5910a6241ca017c52b0bad00b62ae856d047500ae0b18b708043059c0b78c7e8007000c57b40059f5206346f0878a80070014001805500b200ac31185870cf6166c14287bb0f4a20a413780208057001485387cb000a015c0178059054200c4016802b1a620a9c17b8d70805700c4150805700b200aa016c0310542001402b802d00b2315c015c2f7005500c6150803100aa016c19480050b0e188c33d8401000601642cd82850c5200bc3dd881d10521e94401818d04de0bd2018c055000a161c00180590c4619ec2cd828506521f0c43e80310f6100ae38b871480430014015802f001335645ce82131a4900161998009000a150a004c1f30b720cbc194862900061fd4004840f02661f0c00180210f7500260f980050c52002402d869d07163b1234ec1f30b720cbc001869d081e1eec099c7f5065218a440b8021903a204440380210f4604ca34ec59300aa0ca40f985b90006002402d838b0a1e0fe42ed833521c9180e1a886008a870ca43148831103a208c40b87911005145e1078d2c800b0cbc00245078d22157433c40078c3e3c3a002c62300b2015c176865d17d6001c002829f0c52016c283876f0a85141e0f986230cda000c003800900b613542dc8ed11d7a38241c544f5831a34ea0f9c1f310790d0e2c985b50bb10ca60f9883d1eda20442478802806309bc314802f006220743e5818d10060dbc69042f587d6348a0f9c2f503e62bdc314881d1052000c02a8059051200c4401836f1ac209bc27a87a4860b188c33e424587a2357a106c07f1bbd07ce57a8837060a07cc02b802d005600bc02c82450636083410885070b0e2dec3e582f7054a2e52122c1f305ea16bc12287cb0a0e0ca43fa8fbd0fb90916314881d03e600bc0c68d31048a0cbc3fa42458b260bd40f981ef0b5e0d0c7d485170e0a18c431c86e510620914411430583e60c1418d8af70c52141c2c3869d0412000c02b802d005e0164301881d05ee063468f82a518811c5e016802f05460a946224715805a00bc69682a918a51a76182831b15ee141c3e5430595ea0c1441b451785223d5a182c30505ea07cc0f785af0cce18a41048003005600bc01886030f9620742c4818d0d3a2e4c69083c910050c168898af683f70cbc2c341f395ea145c41b859303e607ec3d241f385ea07cc1a1851715ea1c5441b8507005a00ac3e58831052218c479b87950e020c1409581588e2b145c57a88370b0f164c2a9c6230cf5145e57a8837066a1e92283c5931e2d13d619a871683f740040fd87f4864716cc28342f580061eea049c62509e5000e57b851701260c8c00187a50fba13d417a88370e8e18f42a942f58f4a00ac0188629103a0bd4401876d06de084c5d342f581260c8c3ee87150fea000c3d282f51f7913d630e8619103a18a441b43238126000c01780310f9618843a787a50f1e207431484a70c4a13cc27a8527106e20a42bd88230646168c2c3478f8f4a06343b6c02f0062200c1b78d348e9f200c24d8517106d1d1e57387f4865b14a432c42f58b5a201a049caf50126200a136c63d0e9d024e41b8629103a20c41b7805900ae0bd402a87470fba0ab4136820905160cb417087cb01261fd2196c02b005e00c46938b9f041e3542136c00306de00ac01782ad065a168c84f87a504da07dc2cd8236865b1fec19687b48e8f1d1c3d2805900ae0bd4016802f0eda0ccc163476d86de016402b82f50f9600bc018818d1a4e0b843ee4757806e3a6a3a4cf1f1f4a3a52049c29501251b765ae8dd08d8b101c3b68e42885705a464540f999962fa464140038d8a20f40018e310fe9000e17c80570b7a000c7d8805b081e11ac36e400380ae015400280031c6204ec07c84b1219903e671880f90c32205c83f88110fba1fd42ac880a81f300140018e310276015c02a90cd000a000c718813b00ae03e4337802d001200c483f84130e921fb43fe886d10ea04b42ac80f518e610ac6154749800a001c3118f5521fe1d2236ec057000a03f43fa87dd10161b7440b471586522b4a36ec0f5005a00c42288aa7186632d42158ef28d8b2c0441887f5055a1f7220ac3831c2d0cb619684148d3b133c34e86dd1999197e1b78dd08c5318a48484517866a10560fb859b20010e4e82683d721810c2e2e183a704e10bee47782d7868a235a118c15302aa08c404a40759da20e42023c6411361000603a8b410002011c54c8149084e2a02023c001008e01d40a48ad0808f000403a8b41008e04fc024c4271505011e00080750c0a181c0748045008e181430380e9035e00042b78f47090a0b5c05680490986096216bc04514ca109c5a041af968227542138a90809305a455b4047871a))) (q (ReplayFast.packedGroup 6 0x2bfc0af815d17652bfe6168169176d253644e894d02ce05945df4af795ee36fc1ce8db095ef0e9c1cc8db687ff16fc1ff4af583c2079c1634ae795ce02bc05b8b9a95cf2e2c0598cfa95972b2c5f280a717150b365738bec8327064c1664af399aa2fcc0b48c8c95cf1c546834ad982c62ffa56acc2102c63302569c10f020a30ba566c03d017601a2542c0a918411e4e28c879293ef27dc28e85ec94eb2a1453a8bb294bf07840f382cc922f297c48b8d14959702bc0548b74958f05e40bd8068958712dc6b24ac184de23aa55fccf11a2a057466044e589ca167255bcbb5186e058c61549a387d60f8c4d14835906a229c1f188a8906b16fc1378835104d2ad62a387ff00d12aa65ef816318ed2a9e0e68662953b00d45e540ab815602c45b94a9980260252549c0d101ed2a4680e813a951b22c413788e6951733140b18c28950b058c0b38c30950700ec72541d984ba076253ac165177129c609d835100fa020e04182648887110c0804a698b3229963128ddc94c7049481d423d873e08f252fc4b31b81297603f82bb0c15296e1118c9e94a7294c52d81d5038e351252dca531a7e072c6aa4a538392075c0e98d4094a3075c86448818c7622024fbc9e707d60f9c4fb494d98e2332c0b18bd8913b22740b6816102d62f0244ec0f902be05745e3442b913a10ac0ae8bce84b7096c76b489d99a610ac5f845d18ba22272467c6231cae19e444ec59b05150bb644e83d107962e9a107c623041e19e42ae868f097e197432c81eb024643fc176420f841e048c0be90ff00be0bb244ecda907a62eb228bc36b1021083e28b820f0c4619743ddc53721ad145e311894c848b2ef41eb8c5e841f188c32e81250cf214dc33e859b1cbe05f40a683330296017c06581a7041e36a45d68d3918c625cc6bc82a707a62272107c5370c4619e42cd865d024a05f402f867d0666069c05e80cb014a052c336865b0abe233c0a68e5f0f762944122820f14a63112122cc4b0a2e294c10782a7048a241a529c4271a69145e28b8d5694a322c45288a53084e35da529ca5314b3073c0e98d2494a713ac0868a5314b2306c0b48cea94b30e7c1b7866294a7109c65b47bb9702109c5d3400980123a0c3dd4a51977a30e40b48c34949f132426285438246032c2a145d583ee116e26985990af10ade03f82b6858b0424218845a800700f4001425383ae00940868f70843303342ea83b907f5060e0c18253076a13a470282c504312936092846a8857057c2154a4b97aa331c0b18c6c9457100c3218efe94530a443a08ea6930700544c14a17830e06f2465c3eb119527f605f80689307004c14f41df8082077c0344047851e011a0c2c18503490016148831d0009249e30e8621124d1b7604b868a8bcf0c7436e42e78bce0b9a465c3e311951bc600386f11ba125de10984dd116125be02c89771305016602c896f07ce25b246dccdb19e2170c67b48d591b60d2c46a49d58a4e387a36ec2911fd63ea428887050e06198428186ef05be1b724d8c06700c611aa4bdc25b1c2215e214dc29b0591186e30d831f222d25d609b87dd0631254e14b81a0929f330479d8d14929b050433e493b83a61b2a327c05d05d9184e309864e91df19f433f85fd1e69237e0328ee681bb121406e80ee91b3164c2da85d69133008c05886a48e8b237c3a288dc906b0f8c46f482f9132025c45e430183e2147c3828300904f265c13788dc9037134c312860a8713075c1c4430b83aa0c2a400c12120751b4636887948fe7149c312865a8f6f188c2948a631f96430c7428659076e049c02a407980f20252328c6111f7219423d9c5310bad165e2cb84108f5b34f469b84fb1a391ea606383fa8f432e245d7843117511d2e77084c68dc70fd476141398272126c4004139904220d44178139004e10442cd85970f521ecc2478f0d0f5a1d0c7b6879b1ca21eda09cc76f0c46008c01387a1104e20042c1848f101e14dc33e881b06363c343a586e30272085c0f887f291931e0470e8e26910303d471a8de890fb036c84645df8692177a43ac957063e241a436d00305521b5442dc6bb0ec1000e001897a8973000c25c483d80063c4a41bc00311b11cde001873689db000c2764139800604e20ffc00303fd20c600190be9053000c85e48238006314240ec003212520660019068902f000c73b48118006418a405c0031cd9201e0018e2a9007000c77d47fd8006379a3fdc0031f8d1fd60018f688b4f000c2d347f18006216a3f6c00316411dae001876a8f07000c3c147dd800637220fcc00303f11f2e0018dfe803f000c00f4069800601a2122c7cb07a609123e5cb9b07962e623a6c74d11811f0e43b886f10c61d3444645df8356177a3ddcba3041e34c23dac5b521a51b9e04283c68bbf177c70e8ece8aff1b9c2bf47b19d1205bc0b38c8c8333019c807819906f510de2d484368e9f00ec3a747a5807637c21d7c027075d0a161f1828485af0d3416b43658ad60d9222cc5ad08b11d362d4874c8f4701fc6fa476182061d820d6c1c503591e462528f4c8f1f01fc772463380fe3b6a164c07f05910b3e03f82ce859701fc165462f80fe18ba2adc6690ab5168631985a08f170d3449d47798c223e9a2b9c56f0ae51db650b8b408ecf000c1dd81e916411d8606880ea8e9f02dc73747479a32367c0b38c268e2f) (q (ReplayFast.packedGroup 6 0x2e40568b74913b261c01581471139261e4c3802b095211ec56a862317fd2b564d88bf70cde20f461c4ab99e4e2d240724ab595aa34524c3cbc702b516ae4c7899511ba261c2d54a9985da00244178b0c94a71954824807b10fa104c17480110fe1291e08a80f8940f170c6d449f3850e0484846846b00fe0eec32d40ab816a02aa467ccc51936170c660402b8b7e00ac4678471050e2f6425084bf02aa055c090811513e6281a278c22309e1281e2378f5d07662d9446583cb140d27ce87f82f3153203ba467c8cf097e00ac0aa8115186e055a06dc65b01b601ea467c02b113b0c145ff472f841e096234ecbfd19b205a464a469980a2015a1c6c05700a20a2218acc2119e205a4660421b818a015a050cc3111b6057455f8b510b863312015c5bf014200ac5e98315024211bc5ec8287094212fc76383bb07663dbc2de81150cde0a2c1108229043613c4198908d00261a644ec8e4f0af20e3455c40e793c23354646816b1a19028618a8121005640fc18a89f3022a12fc09085bf005611c446d8c31119e3d744fd8ae7004601b45e98bd90fae11bc7a480a1072a0ecc397815d172609745ea8a53113a1abc073901b0d3927ee5ce8bb10b862eb24f9c02b050d27864f08ce902ca31f24f0c1611d81230e4618c4a862b16fc01589e1050e2f4c25f8153148e0c524f0c5bf005611c414384bf17b22f4c2df81531eba233c1dd8ab502362bca467cc31188a31042e18e688e5f1cbc6184471876e12f446f8470918731a42e18c629037057c60a472f91b627845df81610b86366a015c66f11862e1446185bf0cde27cc467814f08ca206c08a84bd097e12845c3833113f61cbc5b2802b140d2e1e46185bf0cde04844f988cf022a12fc25080ef00261a647278b870d1a2fb4718824b066e1d4c114883b0af12fb62df900d0506086c55d8578970f048407780131c9e03e2467c9f31362378c4678bfe80570f2c5f683cb07a600ac5c34bc9920e264c4ab8feb114d27ce2df89f3097a0fda4f9c8c313e612845e44c4f9d46266c24789c6979311943378bc9170b3d545c24bc98cde053c40d8aa985da281e751899a90370484855837b1da6006c40d82b901dd27ce4618115024219bc40089b11bc611ac55487371d8e0eec5c288db0296053c12c8c3113e627ec06e8d93119527ee03f82bf0cb527ce17684b713e627ec503815d0706325c2e18cb8970b188c199887c96cb2d945c2815f02ba2f2261dcc4b084e3582461c8c3097e3bbc61d4c459862236c621c15f1841310646d815f180130ee0a98c379eba2bce5798c3717c6058c63e4c398c16196c1588bea955316fc26a84d31b8e2d22465cbed186e2aa2461c4a9178e39342df83f717fe188c2088ba90aba1a4419c8abf0822166c2bd85370c4617b40a98333065e3d741f58059000a2bcc25b88cb118530de0af815d17a1292e5258c3702be05745e14c3797ca05a463f4c35817e015a619c56b018a01e25f6cc8717da05a46674b5196a2336a55dc38d1575268e4d1898b07ce2642618cdf719fd11e624b8478977f2efc673815d195d30be6838c8702d6333a041c35104ca020c2b880e4985b01dc04a4517907a11f428b4c2b826e12a2601c0db05760684305801d0825254e24b8990858f0b2c4a982c697ff2ffc87e899097ff125424d89d097ef014c027846a97e3093c1444be98b7a0a245694517826a11ec28b860a953b00dc54e4b7b810a2dea5efc3b31ab52f4e0338bd297b7014c027846e97b3018402e846e97ab294c44e81ba8a8f0eec2a38bd380c611ba5e7cf6f1e5e11ba5e6c3b31da52f1e6f190dc94f308a453c4ba982362ea25e0c1e913f92efe0b0816518f52ee60878e0e976f157c2b8823a976b087411585789767157c2b88238975319bc7cc4ae38ac63bc2569c55d21f5146628e85191415239e5698ae2845f0eb41c8421f843e08ba2f5c1f10bd522de5d488b68e5f07a439747458e8a239a5d4c89f055a2282560cac1116d2a4680f8a90974f16f41324301825a0c025cfc9630a2625825cacb6f135529065208b9518aa0a9c6974a4782a6089c0aa4a41972a0a941518c42947b29045238a3c8bdb17b44e54b959a52313c1548d6c807300ec01c803517ed2e3e00a8b9496fb0094014802316f92b9e5738b8e973705940b18c0e953b00ec54e4b1782ba337a571cb17185a041c61d49e193c205840ae8c9293c3335c0b28c6c93b3278457189d897272e4c082810f1922170c6504b9980fa09740514ae7816a2b9a5c7cae7017202c45c74b7b802e0f1a4a6c025004e008c5bd4017802e429214fc187053d10061cc840081f3253407c4b95803204ea5c9c105021e3272101c4d70405278628e89e0970b2f6c0b18c728e2b2f3438a8ca896e700a405b8b84913b00dc5b940f981f222745e9816f18d52b4e0858ad29717419400f4185830a069426c860a87d7243c1f58906970b0e7c3654b73807600e4647402b82ba00aa5b8c04103b601a25b4c0bd1be52d7e6008cdb02d2326a5aeccff1802058c64d4b5199fe057464d408386a2020c09d47b18f623054686816319612bfe1da83a91f292ade57f8ab6964302cc0538c2093ef31e40b28ce28f2716fc4fb8793139d2a1605b8a84962f04340858103190127f601e89fc9623407404a4b0d98363024614897717e92c062de8ed895ff) (ReplayFast.packedGroup 6 0x6f400085bf050e132c1db911c882725ec3c244018b7e06f420083b717b20fea200c30f037a0004265826908023a5c0a9440180023b4418781bd0b7e132c7ac853f140a054a187c1bd000216fc092901108de1f5c1d9830f179e3a4412a8400861f06f480885bf00023b442a3812508de0ecc461830f1876109c2e18dae88030bb442a898a852b02c40598d64841b307c65f816919dd06f60de807f00021a3c2b3866f0802121c53f856d052a0c5c072820d0c660ba432b855d09ca12a4782801d026e104a272c65707663b4c86b82c320e512a6000868f037a1004749848705d215742b685bf04722fa47b7911d1bc603242654487800206f4200842b8f1e29fa200c1bd00020c9c53f429f961a352a114c29f19f902ae0558aca837b00040de82290d1e15b42ae8e930b7e0da41c6c0c905120a0c0a08f7286d33dbc797911d099611aa14fcad9193108a60de80010d2608a40ad830914fd08a611483bb149a06f4000868f0a223e2c09286930ada15747688e93028205ec11c87f506d23ebc1c682ed053d0e3609b8350853f002414f43698a723bdc0078ac6845300040de90571f16083c347856d0aba3a4c0a08239178e08a42a68c4e845327ec32d822914ca3f3454c42bb82be30920dec15300021a3c2b58ed1045e06f42fd862521ae188c50884870ca61a4c19c8e930b7e3e2c79c829b01920a0c14481e1005a0cac15d430f98c6109c6d442bb85da21544fc88f112da1dcc48e429b80023a4c79c8f8b1da208bc39789fb11b612c4036829b1b7906f60a980010d1e159c2ae8ed1045e3a4c2df8f8b1e722f1c258817b175200ac0de865713f6236c0368229062a0a6e4fd898707a2022c3598725080221541f642298cae352486b41bd8b7e00047498bc702f600ac347856b0906159c5d484651e723e2c092856d0aba3b44117865b0fea14442df82ed037a209c14f8855046e210c0f28ac6837b3124213869c809310ac67a402b88ce11941c64001805600040908049050e0364077814509423aec62740778cde1a3403b4049805600040a1802b0002012457680d90cde1bac3178e3109423c9a024c0010056036409080ef00fe19bc024868d05763bf47f281bd1f622fdc28b41bd8576136426a80010056036409080ef028a1fc4269860705360ba40de8f3d0cae3f9477e84a9097a08a214dc07f0536196a15dc7f10056000406c866f0b7e18bc25084bd057601ec5298b750be641ea15dc001005619bc024862f097a12843f8868d01b20484077807f028a16ac2df865b05760b24304807709ca128455442bb80fe036415d81e50c16300c1b48b7509ce0c3a3f8c001005605142df87f1176e2ecc7fe883a8fe300ac000866f0b5618bc373c4a1189d18be06c89f318562dd403d4049800200ac09e80488beb002445345ab828a0c12278c5f51a0508a61768871111e282a03bc60b061a3b62000c2291eba01dc2df8001050e12845e98f210a6e313a0eec811059d01de015822900ee00040ee845b97b202520eec2290056404c2d584a1097e12f400082f30a7e19bc373868d08b618bc115802b025619bc2df8bcf1c62077222dc21d08b62f7c27846e78dce16aa238ca8b1a3508a6000802b0b7e08a42d584a1002e409c45e8537113a1fc4238489d877641aa238c02b202600042df84710b5612fc45e815b066a2f4c5ec889c917b16ac01582290942005c2df800108e242ac554489d851614fa2d5c001050d08a611485aa8fe32f6474b474d993605946ae46e7897e012401545ab985600aa2bdcaf7150a1b2a29fcc3115162d742e18ab4857b3a8c3e14001805622742508001028e0c146274001913a00ac250853f097e000432a865708ce12f4809866f0af61a342ce82bd21fe020a2cece9915710af644e84670056404c25f80010cae195429f84a102b6005c855857b0d1a0af41a8812b0cde16fc04183310b3a07765808a7d1562058c568408397d61d4c0ee8082857b13cc53482bd066d15ee34885bd0ae71bac3d8453f913a08a625f815b097e00ac71886eb2026087e18487b08093404c3d840018056404c44e84bf000216f4375868d0f61000644e84bf02b600ac44e84a10d220c2400b84bd0002189484b86e716fa409c329862300fe17e425f901311ce19bc19b820914f20bb457389fb011e1abc57b8bd500822e6454e80cf0cc6070c3f84001913a12fc0ad865b113a1a4425f802b2026239c2338465097a1284258866f0b7e0c2400b9027043e253411484d316823fcc000853f1ece070c0248b410d962dcc1cb8b448453227401584a10d220c2400b84bd0cde0394855865b0b7e409c11485730506093c0f48f670a6e2aa22b9c89d0056128423284bd097e1a447938467019e077c538429f918a22f43a688be845319bc32d802b113a1a4418480e516ea3e6c14684a1002e12f485590271e4e3b642bd8565063604ac1988229053e2e9c28782ed0b56255a10fc57303ca2a4478c8ed9043e139c7028f66956702a40578b78913b16fc44e8de315652c3616a8cba913b2c346f1802b185a2c34015889d0ca6051c7918bfe96eb11ec8424b0d913a0eec526815b0056227433785bf077611ac7c884a908f63e6c80986531bc6293456a830d0a222c347d68b7517fe2e1e199833905da2f225bacedf17fd2c3629b8bfe95ab3a5c3d849878166))))) (q (q (q (ReplayFast.packedGroup 6 0x98c2da86011c7e103c21c843f0136188c1078593068601dc2ed853d0561026e01082631c7e10fc21c86010b6a103c231809b0bb2176c329853d1f4601dc158c00315e5098e13180591399098e01090f304c61dbc02c848913850a66311824c84c711e48798020813738fc21e8323087216d481586010cde118c2b185650b2a435c19b836b00fe38241a882b105320a5c6c8865b15c2007c41b809b04c90086010876f17fd061e2b1856b0bb50616174806880430164010832f0a8d04c64b288b5122a265c4d38345086d008602c831b0a8e19b419983350c4615fc20484df0cf214dc1fb855d0ac6435c0c286e51c0e121421f843d0256051c0a08131026a0dac00f818706aa24fc287826313be028c01084e51c661e5438082ff12de25cc452402195ba00822bfc0590ad3270c2adc48f132d151e4f489cd0932265a273c585116100162c48004886f16b42c781f11f521a1472c85e90e65085610a8e3280b3016421b8e2d09ce134c26a85bf16b2151c3c990d08a8f2d645a0836d09a613542df84611cfe21c42f64539911e220a12bc25706ad09366e68678817f02fc6c9824c8a3312ac0a98c3320b110de2df8059086e0cd428c862308c2150429c853f807a30d229cc5bf00b210dc19a851908c2188c29f8539087210fc21e85370a021ec229fc54101921a647b045018c460cd4141866d0a0239fc74281e7187110de12c805914ce139c29c843f094a10dc74c813706aa1ec229cc4e7134636f228cc54120323954239450184ae093c28744e78b7e3e0402c424b8496095c2bc44e5867a0d2446a44a9895213940b5816d17a113965f1816f18f912a660a8cb102d233a221bc9a3157d0e361c68bdd02c631d21c6c15f02ba2f2a050cf5513c902464d68d1880b30164050843f023610dc83e8090814301647758bff086e01642df8537216602840a288c30a6e435c213838c886f01642df8d008857168c2bf43639dfa0d8a067c399019d1006334843687d7076c5f8439383d21742162c39b05890e162c987b6867718fc280430b82062a4a134c657204508c622f90b683bf029c1c24055876e0152072c5b10ab5033e0598392810702e4185402197f600845e1816517c901665ff80590caa195c3368f550822158c041840921e6137c2428569028230e402f829b15a9020e02c86550822033c7aa866d0cae4114041814d090e051c134894505620cbc118408380b2195c82284110aba033c336865508c60394199832f041e1a440a9859d01050396255809080b316fc02c81450296039433884091c1a393421f82b907ee0282072c05904b2033e3368b8480b301640a380cf1c1a096402c814d08c619b43118f55090e3f5c57940cf80b2051c02c843f029a30da02ccbff00b21024338904508c611842df862307d643cc7aa84111d0a1eec29b842b0dca0394200855d0ac611fc21e843f06d6077c0a080ce83bf3a5c03e805f003e061c7ca40cf882215942ae80cf03be099419d43eb80b2102424285630821016612c8e85082215942ae8623208a3d54336846308c212a4347805901ca0cbc0a0813b00fa033c0ef826506ae1d1a02cc4110aba1a3c288859b0a6e1eec199832f02a640c41aa87db05f636641768c1507d601642f68feb105d12a674285110822166c2ae85370c4641143dd8f550cda12ac7048691060e2e1a19dc3570f610bee17d82d7067508c67049017130608c2243c3351e9d0ae63298f9b057221f2215c66d1d0a10442af8f9a880319cc783438d9b5e281c6b0426784ce122424b88f884cf23d424888fa83ff099c0ff4369998633d40b48c26805714640154317862e2e941e58baa862f0f441e98da684c715742b2826285370c341aa4239804a2cda114c57d0b0622c203ac0c11d6900ae7ff8a0e800300ac143800100ea04841128075000204f40a581bd189e3a2c24141bd9b9a19fa015c0010b7e01d409082290056050c74981bd1ede11aa015c5bf000201d4114802b1d260da2015c68f0ada157474981210192052c1c6802b1cbd08a603a8001045205247ae811502860122114c075062e000408a829b1d261bac347856d0aba051411c84111d261a4c2df8dfd026e08a470a849111c50c5e000868f0ad6120c2ae830f8822313a14dc075027a000434780750ace15ac2b6866f09061cbc0bd8a530536194c43e8e5d14fd0aee0048f528537196c31290d7053509a661888db188a31042e182ba80eb3bbc03a41bd9d2603141418227005501d60008e93037a01d42df8368837b0c5c1db8001037a0c3c03a826920d90c5e00081bd061e01d476885bf09963d647ae853e861f06f418783b70b7e1ea2187c001037a3d7403a8af30a7e051c32b84cb180a10ac55a8d8d07d60a946334075837a030c00085bf00ea0c3c0f38e9305110c3e0de80c300023b442df80751eea437426180919b7a3ddc6b440758b7e00040de80c3029a437409f807500563a4c5e7402b9d261a3c015856d0bfa0c5c53f4075837a030c09290dd098601d40008ed10b7e151c00088c31b7a109c23783b31b5e170c6b0407580021a4c7498351037a030c0928001027e1a3c2b584830ada3a4c79c90dd08ca01d410784c3029a3b4418b8f930bfa182414e865b0a221fd41b5831510aa0c3c00f8091106a2d7a187c84309361f0a134c269018e132a0dec401061e) (q (ReplayFast.packedGroup 6 0x1540018e730af609ee34e827a8af712f4048444983d60c3c56d8bb70abe07ac062830f0bf219ec5ff80450cae07ac0f381270e6e2bc456d85f9168200a425884650a7e39cc5b8873115a211242bd43539682134c5948b6d14c225dc57242bd8ace134c2af84d50bf2176c478865a846f1ee459441eb808a159c2af85f9046e0d4c2ec865b1ffa166c15e83b71efa07aa2cdc5f90abe0114187867b0ade18142cd82bd857a0d4e1a987a9861e157c2fc867b17fd0d4e022830f0abe17e433d856f0c0a0d4c2cdc4bd08fe313a1a9c5670abe176c7f082bf907a313a11bc045057e157c2b385d9046e0edc18787a902b50afe18780451682181c269865705963fb42cd4237861e08dc2b3855f0bb62d2415f883d168217e433d83530796109c54742bd9692159c2af85db057908de18780451682181c2698657059608dc2cdca871fe91126085810515010e3e2af841113c90d4e2e28a18861f0d4c0a28e4d0abe0c3a1a9cb41084e2a5215fcb4109a621441b788848043117c01042bd9682134c13c42378ace134c2af84d5128e07942ed8dc683d715c42af823716820db426988e6808b01142cd855f08222d04269827b13c9011657e84cd008a29546e94045835e01142b8855f028a1334576856709aa136408f90ad1fa609947338449071e154c17484d30bf2196473d84c90a223abc40b80e903d6135415e41eb826e12841a982fb16662a842188b2e81d32d04269884506de21a2022c5f90cba1334022811f09a613542fc86591cf607ac757881701d2055c15f90b481d317e432c81eb14aa3ff408f85710abe053c11a80e8808b17e4022865c81d3031c73d8b10808b054c26680c70c0a181c2fc86591cf607ac73980e9008a2aea47acb4106da2c745918a5714da033c58f431f8fee1f3418f883891e307946e3438d8cb2293c32e42b9967e29da111c2231f6d059e1c68a4b05722d940e98167005209c2475c81f1066145441248e790e22c14458462b80a6014431542ff8fb60bfa346c5b511cd0e365b283a1072e0e346884167821e23aa0b0c68d02ce05845f148eb820e044c64442b9857223ac5f38169190123ae0af815d1789232e5b283cb119523a6863867891cf17747c485da80b3016400045c38b8636ea470c1cb1505236e844806722392356559878f1721170e2e18dc2908f159442348c59582279a223c5fb088d22fe0688756917b170c1f8464f92b226a415689348c7f017c3274217831a162410b44158c7e10521c2c5b30709229647189c28f6716443d9434991ba26741a489328ecb270c4df876513892276486893905c2271241ac63b0c7a20d21f2c3e5136d223e49c82ad13891d163a288e890f309bc47047458e8a23aa1f5c3eb03d242ba297ca3d149106d60da852f0a11212e15689328c97183c32548358c6225221edc3db13d920be31286588faf149c3eb8e2e8ff716ec0db850e833b067449b47f595be19823f8c51d1e3d0bd62c082f48cef2c4c73586768faf3b245344201840244521b5c36b0bb509de2db827721011eee2b1856b0bad1ede2e18db68f2717ec32d448d891a164c6e5478f9566029c5f9478594f2174c12582808ee71fec242424993b2275c12489e68e67074c0ea8d6e8e5f078c0cf46738ce630ba326c9b912b60c7c485462f8c9a3344684816b191117562ea81f71fbd14ce29a853300d105b63178d090c5e33440b68bee80e701b40398b788e1338442e985cd20bd1c066098ce502d232b234ec497092a215a34cc34512ad1a3666a8bf302da3432339c67302c20574654467399c2059463b464d9dea27da317c62f19c6057c608462f82c2059c5f045f3982632b40b18d0a8bdb198432e86251f5911061bd837900ce11022e8c42718c9152665a8163182d08ae030854883f308ac0fc45b1869624fa16ec0c7185906a60d482dc89cf163427345ab8c623e7c326459d8c2219322cdcb63096a2b422bfc0ef0b4d061617581848a8f17ec32c4519906e1962280c1d50d4912ce4988d1709663452272c0c700f1137e4e8895f063e243a23cc41713cd064e14b819288c7279c49f82e112290dae2d9827d22450cd61a28fa91baa3cb2195c5b521010c966da8dc509f6353a183cb8f002e037c5c542ff8b6e3aa42ec42b998de2f5c0b18cc8856f04841d9847285630edc830427d87760edc2ee427b90f20dbc425427993ae0dbc4cb402184f23d54010427980420964372883c80ef14fc00185da804300843b780768043008487b41319cb2416a03bc059139a0086010832f00ed008603b8479081204c4339802108c20cac09b8a6704f2129482c85630ad6146415c870884f301dc09b8e0c826301dc19780590a8d01de03b81310c0200842318e3f1cbe10fc2da8a6b081e11841a8827904f62a44579413180ee04c40108461066a0a0c2de8e930d2210e421e85370a0104c603b90f308f101de03b876f026108561a28214826301dc010846308c20c6c7af827d04ee04c213ec0771ebe125c13e427f9e3a24a213ec33708f219c420482b700620c6c2ff89691172276c0f884cf0b120c944cd426384f209ec03441318442026c01888390fee1ef459e881e813709f413f806880ef01dc311805913d60c6c76f8333026101de02c849713d10086010866f00ee098c2da86011c7e103c1838e090c46096203bc02108c6) (ReplayFast.packedGroup 6 0x34940ec8d428b5315c40b98f5d16b9166e01280231896050c5ce458b874a0e641cf8d671ac635842bcc43d1d9115c62b88759189615d62118d668ae318a46b4410b820a042c64d8759189515be1e880ce825f0a740978eaa88170fd47f4422384461772022c45f0ade15d40228571093e3a8c2b78571093e28fc4e3856f147e102a2b8c45f09910116330804500fe088a022c45f0ade198409185dd146e0fcc1fa84c10f962a5c022456f8ede15bc62743079c260c1c0a9456f8a7614a41188de51c6d15b601f8af28447048c3a940c5818a088a200c1ef0801159e62e8b7f18c2033c5dd443597f20b545e842db85b6191c21a455f8002132200bc4a1002e128c1c5451b920a123c48144d1990a138a1bfc37f0a363d121fcc3f90201066e0cd803088ef16a426883c10cd616340f885eb08ee1d7a2a9c333131a266449982ad12ae11542a989970aae27d44c945538666266449982ad12ae0cbc7804333931a0b2c199876f132d0cce4ab863b0cce100c1994551882a2652199c623060a14dc76f831b0666264c11488a7120e133c30e8a2885970cbc18240e18202038416543218fee20e419087a68877092c2ed42cb8eb23efc16543cd8b2a0f32206c5910a66175a205c48f1335046625c8e111cc901160bf840b081a0464330843b0ac201122a1c58d0b162302289c88f12b910de18e8436881b10341d58f7f1cea102a023c513008d14fe4ab884b133113662f28734889303d44a0434d869a1b72100c2010891097e747825f09b101160228f8c891b01142464539808a1e12297c0450e11145e0228a5c89fb01145da44e5808a1392183c045060d092e022824a89c701147cc4413808a104a26ec04514f1036e02280da89b301144bd4183808a060a03cc04500f1135e022887c8267011409944d5808a13f2269c045128912e60228550893301143194457808a4052161c045058501ee022807a889b01148244449808a3f3a1fcc0451f2d0fae0228e08879b0114700438f808a15e21a9c0450c1505b60b680fb0c5d0c3e515872d0f010b3e1c18726859315942b685d6857f11b43d840bf9636011405f42bd8936265a15cc34b12810ac65798a6b01cd09ee43c88aa847b17f432e40a1873e02820b0c33902c108de1d388bc846b017c1f5421b8ee61e220ffc0870f1d077e25e82b0836b16ec0da4035806a077a0f3c6710a2d07963ed81fe8383190c36241af804a08f2074c5fb08ad01de1db8890808b01140e08053009e01dc23981e680ef01140e0862b008600f403b85670ade1814269855f09aa079c25f84c308fe03a47aa85d714fa14bc0d78b3f09262172050c3cd016640e459283f080ef01145a0836d09a6135426c80770142014402080430c5607945628acf10f6220c55e81a11dba223424c884e83cb028402284d309aa23ac0f241f989ba220a0f2c045014218ac01f803d155e058c53d40a1814201de02286050382079403b84bd089a2f6a074c0450c562d9a03bcb4109a617e403b80e909360dbc72b888883cb01140e0862b0ace157c2eb81e481d3010c022862b161e03a402084d510a6213c22a8b4683cb07045a0803f007a07940d783cb15922a940b18a7283cb00f40218b41008a18ac5ab8a7b0796388442141c19eaa0afa0d7c045142501de01f8043008a18ac58780e9142a134c03b8b0b0eda221a03bcb0f008a18ac021803f09a6135443588851116138c50a4057819a0edc405404580ae06bc026805300ee011426183f8835f1ea45a08057007a01dc0218045097e2d5415c83cb108501de3d4804500ae2c3c021803f035e130403b41af808a12c402b8043007a06bc0a481f880ef2aac0744057861e12e40e0804500ee049402b80cb076e01a42af85530ae2181c2fc80550cb6079411a41c1808a01dc092805701960edc034830f0abe154c2b881850ed6070203bc057008a17e403b86588383078c25c821a80af0e3c187855f0aa612e402281e7024a15c430385f908ca05ec02b81c1057a08d6164821b846a08da0e0c5670abe01140f38465024a05ec2fc80570bb612fc34781c1061e12e432b8b4906aa16c459a41eb92420dbc49241e7968210845b140778a861972022c30f0abe17e433d8077008a2d04269827a808b0c3c0f584d309b2079c3038045059238942fc865b14aa01dc021803d096207e65a0836d16b22d3453082ed019e29f2022c077008a003484681eb15b6079c03b830f150e1f440fc87d50f9e07ac2fc81e70cb629541f08b5883f301dc02287d109aa1f64021845f1ca61f4a03bc30f00ee157c2fc867b13c901de0f585f903ce196c0f48a55008a0eec41d830f0abe19ec2b3860709aa135c258845f08ce396c03b8aef0136086c16488f509721ee20f3c1eb008a17e4093865703ce0b3c7fe81f9019a2ab402a873716820db426984d510e214e20fcc0450cae112429f80450cae0b3c7fe830f0bf2049c0f58353008a0c3c2af85f90cf6195c2b385d708920b3c7fe81eb03ce15bc030828b176e050c0fc82588a7f2b442b3855f0bae2db45ac84b710fd0d4e10d83528893011432b82cf1ffa0c3c2fc812703d6117c232853f022a0d4c0a18aba86a72edc1a942cf861e07ac30384d309b21124167857b9c4a056a224c1eb061e20740f58adb061e157c2fc80450cf6079c0938b4109a62edc0628449076e))) (q (ReplayFast.packedGroup 6 0x6de2508fb50905022e04590f30146084c48c8291133607dc4f481b709be0c7c045882309423fe4335864d000226ac0ff81cb13d907fe1de83e30002006430a863507b2278c7c381ff06fa0e2c142806507561c6407e8b531b7210bc65e41f7836e137c887808b842606dc26f8355011506de2588bfe8147084c4b4408b8f7225a405181f7063620e44f885ff011626ac73289e9044219342048e37093e28ec4cd856b1032421c1f181b71b320f6c2b082308443022c73289e9135607dc2168ecf0f321e5c38d86f713360a145ca85bb04d606a44a040a3936625a473c831b1e860a4441c88ed1356028c24f864d1d9e18ec3cc877d025608847ae82548147206400a80a2811719c47ae808b04ea393c74c8d931c7a055c08e80dc84ab3ce40ab422192d2266c47683bd012e0882051c0a30f1508b6523815484431a2c53783cf1e11084e24d887483ff1fec1a841cb8a9a0e320e2c22f1ef219620d1c10f016a24ea0c8c6991339063e1668b9b0e290606686881b19d105660aa902f02b1045e12a848c81e3037c77140d3899a132c1f5904080e7034c0788073181200fc57987b106121fda069c0d3180e01346f780731812052c5de8c27097e0602078c2f900e6302401f8bd1009e0134028805301e205043d88a91022e1f7a0c0c4231845045e07a835521c62032078c043183a2f8c01f8bd10ada309c0968649102a12fc7dd8c2308622032039c11700e5023670a806e80e701cc87f883880e703c45f9807302922ef40208bf9007e2f440078051011a21b45fa819f05e604ce41c811789362012046c0f117e601cc0a48bbd01a6301c00782090e5e2fd415487cc80e7045c85a8b7901e22fcc08b813318360f4c09e8be300e6034c603804117f20a84160808d17e9045e5bc8043183a01045fc803f17a2003c5de811717ea06440c081a3185213ec2868824830300440298377177a00fc5e882a10ec21aec391804117f2045c5fa80d3180e0acc08180f117e60c6c0218c1d00a213ac26d8d7509d230a40e584fb073a2264291806f0b7e3d8208bc21310d903c608b80f1032204ce008805306e9045e0208bf9007e2f44027804d00a2014c08b8bbd02662acc05a806f03022fd44368209162106060058a5a82670a8401f8bd1022e2ef43b086bb0d6e009408281730636010c60e804117f2003c27588e1185206045fa81330d42071c037818f0323109c60d418f89d215ea099c043183a00441cb813283030a8401f8bd1022e2ef43b086bb0daa00940828043183a01045fc804f00a213ac0e28181031e06443a786a516f2136c61083972086306a08bc2a1007e2f4408280d3180e010c60e804117f2004402982c117ea07fc08b8b7904260a541d74117807e05cc08b41ff82e600fc559811782862bca069c041007e2f4421a8117044207fc0698bbc83ff00fc5e881ff0292050c5f9815d17c507fe5bc8023008630740088053045a07fc12d8295872e0dd460d425b8442010401f843517f207245e8810709d60b8a116cb790442045c020803f086a2fe40e48bd1020e013c275813d17c6035461380f70d861af437e8dfb00de397c26084bf1842308c1d28f8e8443003c02882a104b62fd40cf8221045a302415280f084430144150800f04b62fd40cf8117008200fc21a8bf903922f440838043183a13ac5bc8023052a2ef418582a50d823024110806f0162226454183971852068c60d4295854242d212dc03f054e0a8c5de8c09029605de0a28af2822f00fc5e88043183a013c029842d0862308c6138aa3007e2f440218c1d0862308c2168041086a2fe40e48107009e014c08b86fb08de191417241339ec6306a08bc043183a30841cc8041007e10d43cf8bd1184e10c46118bf90392041c275874f0d4a2fcc25f87e907d21f8a078d0b51779034e35f830a80fb072416a875680e3173429c406f81a601c40378cff01e201f45af810b817a38a2078cc4b00de33fc03e80d316be02f403890dd0ae903ae36d8fa081a701bc67f8071027a312c0698c01206215d2069c06f19fe01f464d813d189604fc5ce80f11aca05046ac810301a601c482884230d5e359c35c90dd01d64014150863f1aad03c60378cff027a312c7c5857481a701bc67f807d19360354068857119b501f608b807d1cce336a03ec11700e22da46f98fa11aca30040618b9d00fa1abc828407d80fa312c5848071209e04cc6ab810d1be6045c7d08d65014a2da427580250d72294480580d31ad634941508c3b09d24022045c23315a62b8c2ea407d81ae3b8a038c07102ee022c64d8423189601f408a408b80e203c412d8c4b01160a542c5408b896203c41f6810b1ace096c62584211ac235941d2811d19b6166c6b185a902922e74011806d019e022c60086af0d6600f405e8e7120ee1c9416281c307e214847238d6a8b530f442c5459b8216359c12d8c4b0842358403e8ec88b1705245ce4571827a312a1f6c13d1896096e21181779ace042e25f8d6881e313046b4407d80fa1d6464d407d80de33fc09e8cdb023a03c40b58b5f1ad23574251825b205a004c0778e5d06a901c667f806f82e615c45a88b5d0b36326c6b490711aca162c03e8a9b006e1d340858b0716062b0c36585a902ee16c45ce86c90d9a0f44356870d1e22022c1f683f10b0601c403785c70b4a1d8a2d8c1d10396) (q (ReplayFast.packedGroup 6 0x3b84266423189460a62113c0c1082508866108f3901f61bac55f402f8b660fcc017421d864614a403f832d0cb610f44d88de305d61cda10dc79b1c81002e00583068427002c20640578016015a105c00b0a650806005821a83ff002c84e41f9801614620c2c00b0309079e00582628137002c04d41e5801607920eec00b03b906c600581e6835b002c56341ab8016293a0d0c00b12e903a600580e88277002c3b3405580160152099c00b1bf1044e005883681ef002c27640ad801620c204ac00b105101f6005881880ef002c40b407180162042034c00b100d014e005880280a3002c3fe404f80161fb2026c00b0ed5010e00587828083002c3ee401f8016007a01fc00b00d100f62a48d0e806716d41c740118f262baa007c57d1cc1002e007803d007e002c3728011101a03dc01e800f0dca002c021803f0896130c02440118dca002c007803d007e03dc01f800b007a0124372800f0986010c01f800d9b821d6c6da400b8dca04cc095800b001e004426090ff05e614dc00687cd0f4e207c3fb831d099e162440482910b5a17ac1de88048023003c008804d00a613240a08f0107f50036027804d001a0cbc87f82f30afd00460268095006601da005c6e5108202b4887811305fa16d400780710cde0134006800b002201441e3813b04020f3403e8041007a0d3c1304113801e00f401f8e3f01ef1304579407d8ffe03dc03e888d10c621bc089833a80fb1ffc249884f131a1eac421807d0f7e163420040f790ee21cc3d7885d1092150c3f387c10cca07bc34d407180e202b6007804d00a60fea019c04f00a612f401940719eda14dc3ff866f001e0134005801100a2014c2da876f0b263c0430083c7071e15140388a36812b0134029876f07f501f6056898c80e7041c03e400f801e20b4372807310722014021803d092620544048855012a0f8c24f8db1101a03dc21884bf1b7501ce01e8073008643fc17985370f9a2dac3d3881f031a34dc69c83d71011044e3e3888d03561fba007c00f1011025601e8073008600fc089400f801e010c01e803f00e602540b781139bae32ea04acd9b07ae365a019c89308dd003e404800f012a068401e8073008621540898033012e06b471887c68227010c01e8855001e02540d085b5009e06c419585950bae144408987ff008a1dbc25087c28363003c04a81a10b6a1ecc19c81b110ae21343d58593204207ec31187cf000a1fe20d8c04f009a014c0288b1100220ddc17641a1912a21943b78032812b003c01e8073009e0134008805100a602540d08865012e1f242db82770f66084c42c41a1812a068440441ad807a01cc027804d008600fc028805301ee05f42508a91062a0f5c65d816919d906862da87b31c7e010c191803d00e606843fb80971c621ef20d0c675007a01cc027804d05f2209440f809701ee185c3de817d04ee12843ef87a706422054149864108ed02560078841012a014402987ff0d1a20240278043007a215425081139cbe03da04ac05100a61ffc346804f012a0bf472f880901ef00f40218ebf00e600fc55a816307ae32ea04ac095131a124c43340958ffe010c01f80951086213c1c18cbb015b03d43f040958ffe010c01f849310ba21cc1c18cbb01ea1f9a007c095001e2024019c593204214dc029801106ee003402780ef007a01cc021803307ae09142138da4806707fc008805306ee2dac6d48d39008636c401e80730082014402985451b7e089c0fc400f812a00f4039833900a2014c4048e390f321e543a880f7035a044c007888903fe1514110888c801f1a5c281833900a2014c007803303fe1512019c5ad0cce010c020803f15ee142c4108883099e16141c480331982353416a87ea806700f40398043008200cc01f80ad07ae0f5465d8d4b053e0bc408382430361003e30787510cce00f403980430082014402984f70a8a088410e82271b620f540d0800f0ced068601e807304ee025c3e2400f80860104007805109ce068445890bb04161eb2113c3d709f6353210ec21d1e89088628a83ef043b0f5c6df421386ee2c4417641ad867238e43cb87110b5a20cc02180410c6206b430785ab0a22142c47541ad80860104444859d1d5a1444285888c81ef20e474f8825012a03dc4194113812a20ca07bc591067238e43cb87110f321d4404a803d00e60134028860f043a044c07b823f04420a04288806f048213fa089c5ad0b56144411040f78eaa0ce41bf86390b223a7c26d803d00e600fc110851111923d1432584ff07ae0e040898cc104260b540d68d39204a36a407b870f09360dc207bc6bd0db23dec07b41ada00e1b3c0d64221809a010c02080510bba2ba43dd824b0501087613b87bd007a025c03940958672010c020803d0646025442a8db51a9e088443084fb0f320c94281853110be376442140958dca08743b78863008a087402183230ede21bc42b888d067208843cc875102fe1a0400880530f0214442ee82270f7602541ba82ec844f1a04257421d8d021b9402284af008a0044029837500860c8c19c82210f2e1cac3cc875102fe1a0402082310a2217743dd809505da263442788431462108420a4095809a002c04a822709fa087438b82568463126c4c6884f0f02210a110ce511c722182109ce950fbd07fe02180410b66143a0fbc5a50b91072e0ab89bd02b5) (ReplayFast.packedGroup 6 0xec24f84991e4e13c202acd03007632940888d8d009612f46c483cb073e00a46818087096200ec6528105006e2cb45d181570396036403f816509e2360c56b806f034635c415a80d31e7a363c00481d50cc5012e03589790242363401d8ca51a06041401b8b2d00aa362405b804b0bf610e42358801072a0eb41dd8d851b0e363c32d802906ba0f2c0548d3103a21c2c867404b80d625e4596804b00f635c205ace9702ad012e02a8d8900d625e4090803b194a340c0828037165a02d42358801075a0eec6c28d871b1e036c01483cb03ae01fc02581ca816b340c02a8d89016e01ac4bc81211b1a00ec6528105006e2cb421e846102ba361c66e839902862e8c0e5802300fe24ec06d82031ab1015603589790eee04846c6803b194a340c0828b2d076e11ac21c807b1ae2043409082a100fe145c02a806f14b202d4173406b824236346818b2d096e36241db846b08e610e4035807b889a01ea035c1211a0612dc6c483b708e6057c5d18157039641c403f805500d5057e01d8ca51a0604460a180d6821b423406c80d782ba3372054c44d1e7900ee01d8d8c8113071c6a3403b8152057c6b8808919ba044425f843f15f21a9c62b810d0d46361c01d8fb31b12035c0c18e1b1745035e6b881c903a6075c0e780731a8e35646c78d3101ae36120c1c1af14c63612088cd8b0eb2037a044c0a9202604f404440df8846315a054cd030152037c25a8d8a81bf044480981548153037c6c380a903063b2408a90e68307037c6c383ad01523d9435340df8c52037a0afc0a91f7d0446054811481bf02a408a8d8b0736340c01d80a9010e3efc62b80251a06362c08890e70d9601ce6b881cf00e634c2054c759087e022662b84231b15021e05780a903062e8a035cc091a0635c4037815f09e2363466e806b1a8e090406f86a71b16008c27581d31a06043c05a8e670886019402e8d8707360a5413884b107fe1c72035c0df0d4e362c681806f00d6021c01181d3016a399c2218d870f4a0a5435784b10e3a0224104800911be149470241839eba302206ac2d503b2351a039cd71165a07240e981d71a8e35640c18d8e804f041c01b81cf004e062c25f813d029233745d180d5014e01cc3508d470d5a076c15d40a78166029c6c490611811077e1d9828d049e077a146c28d097a36241d383991b1e361c21e9040851b049c2358473087a195c6c3839d1b1d077e652805b18ae0ecc14f80b11a06077c27890a11d2d077e0ef805b087a361c2168103006e0b7c01383b316562cb459384d30cae0a346c7837503a20d6c34f88bf083a10a4389838702ca13e427d82d88163040c01b8127031612fc026847300de04fc18281cd174608cc00480b10cc6126c24a88d0853f10e409383b302aa12fc239830506ea0d842428258849f0ecc809843f049e1d640aa405b804e0ecc1278d0303be2cb401b805b024211bc322815d19ba03641b180ef1ae20a840e78bb884072f04278405b98ae0ecc1278d03020a00dc0ef8b2d04a2049c820846f1b1e2f3432a805b06ea0d4c35d816502ba1d846c18cdd05420c34101425198ae062c6b88afb1ed6216a0efc0b7015236240ef8c08849f12fc52641b987ae415c60440d7853e078406b80d90372094412784a8853f04ec1b690e6809702dc1cc804b1eba0f5c6044299891e126c51a429580760e6c0d1427583c2013a139c3b709862932135c4c120c1076e0ed804e84c729d461e422784e61ba4752421d89320d520fec20f060a016425941c597122de40b18b90836b0d1421b417186820f0409681710bde178c2f485f10e7105f62c985d681872b7c0614131a21a0d1409840eb8192422426640c38c7e3f541fd81230999028e11385bd0cde028c4b181b504d6103c06186250fe6149c717852d17d63b240fe82c309e5030e2de822704d63ec405189630d220714075896f07ee030c6f7817d21ba17b408e8dbb1b52109463140c380c2030c1bd82ec81d72a5c294824f01d617720e2c5bd044e09ac7d8840f0146258c0da86910d1e071454b85290646093c2ee86db075600fc10e846b0c7e19820e2c96f07ee0714131810101fe11b4009805d19e2027c6214263836a2ad47ae825d05da2bfc28441c592de3f0a051c0a3038a256c83f895d0916257a0e2c0a30b7a103c4ad40a38b7a089c05181c50c46098c7d8829e84c7126c4c241c5885a13dc33783f9038a25641c18cbb04c63ec407a892e84c710b427b81c50cde0fe41c18cbb01ea0a8a051c2270cde0a94051895900fe12c421683e104c609d432d86590db63ae423540a3854a089c2588295085a13dc051895907c20e0c13182991fb23f0419b8d86854b089c258866f12de0fdc13a807f12b20a6621684f70eea0e0c2888db1072208bc3fa4275885a13dc1fc81c504e90a5621684f70cde188c1fc81c50ede25bc1fb8275998236c41c18298844f126c13a8968822f164c08b82270bb509d613a8f6d052909d687f82f312ce09d429b82a505523c0418d851b05460b8414782b3091e25f2159c48f06de1bc445142a9891e25fa152c42d000211541778d7b091e2272151c48f12590a7e14f849b13010a7e2498968853303d4495427584ea0a5624a897884eb41fc4ad426b891e2572131c5110a521dd44b1426186ae0bec686425b868a447a12ac07f09c509162a9899c8487)))) (q (q (ReplayFast.packedGroup 6 0x1dbc01886e7008a12bc028876f15be0dec01c831b00d2022a01ccadf0dc616dc3b7817f00ee14f409981ad21ce133401c85cf066e139409b815280ef1dbc2a38fd900ee439c19b8137090a28243dd86b1009a054a03bc11f03fe42b4041405180fe0ba41758077011900c6330853b0a7a06b4022800d099a19842e78051221e14f403b85b702fe00e4272803101da04a423681528073046405683548063011400684cd07ea19842e7821900a2443c2948f79003a3eb411e85b7047e1dbc0bf85bf09ca00c40d0813704be054c0558759153a059a018c355066e02d417f400d81120fcc1fa8039030a0034264801d21be01147df8e8f014a12bc1ac8087069202bc2108030810f1dbc24d835901f2021c05488f3015e108420d81eb06de2cc44a886670c7a1b446f440af994e302c0b18d04815325545178a23148623fc07a8097224902963b786e6807319143308529027202240228f7907ea044c0df82190b9608f4006801d21be1dbc7478039014a3ec462740a5899212c4257835903420bec052898d093626e2052c0a5022a11b46268c4702da114c2118421034630fa052c12901f228040a280ed0842022c6bf400d81120fcc00680a90cc1003604484c11c7e0fd41f980e90ede01140d581230f96013454b8a09072211fc052898d1f7e0032044c4cd011202bc1118660815f02bc2664089899a022433080af8a7602a629e81ac811b133409186e303f1022626681231f061b8c089401d803a34ca043c13705f500c659d8caa803b021c25380f700620114227846708ca42ac04684bd00361ecc819859f0b6e026c0f080c5003a27f486580510f6a02a4044818f07a22ddc5c18163171902a64c68403014f24cc440899c8113025417d4087894e00c4298808706e6022404684cb0086066c0cc804903950296247849b0532289c51c88f9143a177c4a5408d8062130c13a90328113132433081e30359021e855837507621312027c04908ca119c02284b10996053404381e70136032402790e503c2052c54b80311e720e4486b83170ace109c5d28da71b42033c60c40878996119c2ee817b022501262328467008a0fd403b84bd022601240288467022628dc504846508fe18243c981e30f96062403e4057830a195426b40518ede313a024c2730ede05fc04d80570ba6173429784e500a2021c0a987590091021e0a28a0514be087c19b40839412121203dc5b71fb2102c089407385060232035c1151e52054202dc3370f72002202acfad21be1772028c5fd0cb500760cf8e87003a0dd4253404b84f626d201dc07f036100de33481c0806b19c40f24027847a17f409d865a804b04ec02884c48013008c6c5800901bd008e01380351a06021c258803b194a002462b8103004a00dc278815d02ca33746c18d8d00462b5c6c4806f0096015449d81bb0d4a35c439086bb084e049c3b08d8505420ecc0ef82691a62363c0f18237159a0f445d14055806a340c01d8ca502ba33740118d891b1a0e641cf8d870af23612025c1c7039a351c0ec8d30806b02a4013c03b0012009c27880350176056a01ac03b194a340c278815d1d2e3372013cd8d004e029486e40278012315c2138d8507662934216812508e6009c6c4803b194a034408180250d46361c1cc803506161d5c360804b00e500d60138d890d46361c1cc800918ae109c6c283b3149a10e4216812508e600ec6528055037204fc5d180351a6202c4128403587320ecc01d8ca50012315c0818025006e09d403780351b060d1c16980831ae2195c6c7403587662cb401a86570caa078c1618bea806b00ec652800918ae040c6b8807301aa00d46044055824a00240ac404b807632940048c570206009401b804d0cae01bc6c780b9074e1402013c02700123e2c0aa40279f16008e838803b09e1002602580091b12032c08e90471b190026025803b194a01ec66e8009017a05a460440098012302403d8cdd007605a46524009804e01ec66e83df0012012c6c684bf029220045d18d8505da01b4059839f20722634356804b097e05245d18023023a00ec652803701e61a840e18e5f0b0e00fc03783bb0e65009e02d8d8b074a2e8c05983d100f6337481a803b194a00dc01181090d5e06ec66e804b007632940b48c090076329466e8f39004e05ac6c1402794d60974044806e801300246c280270842362a013c02708ba0184714804a804f012c09e8cdd00123614014842d0076329401b8b2d02922e8c1e98d8d097e135402a80a71ae2009c81a81071a621abc0dd827503a601ba004c04b00d60024054c4bf1b190026596804b00d604f415b83051b1a052421c90ab00360d84846848500fe145c06d813b04660024466406b80d6363203dc13d009501ae025813d19ba016c5d18023007632946c58109006e05a40b58c091b0601ec05484c100d6362479c8a6b0d5e02cc12e806f011206ea054c10b009501ee1ca83a504d63622035c06d098240dc6c4405b8292012a02ac3a1072e362c21e8d86809700ec6528d0301ae012c6c5803b194a340c082803701b212d40a18ba3004602bc0b284f11b0641c456b8d8900de0e941e881a31ae23cf46988009154d012e681803b194a035c02a8d851b1a012c25e8d89028614140e5806b07660484237807f0076329459680db0a2e1f946988d870732016a035cd8d01b2) (q (ReplayFast.packedGroup 6 0x263c4e4890d134225740da88ac8007000c2c98033090210640129071007a13240228a050121009626584c5030e1eec09280248067127c0018f010b26010c04e82f321fe14dc2a9803521be0fd425e84c1011a026c0a28e9700660f4c62d84231b5500ce0e282ab01062e8403181a70065026e26085931e02023487f88e902a638447098af2811b051c35888e8806b127c2a985930ede0bcc29b866d006a133486b8bd306d62f6414085b700f20bb201acf010b2605040a680a711d1000e0218003007a127c2608034807b12040a0877e806b154c29b82f3013a43fc01e8141027a04fc182877f097e0bb41bd8fad0882019c7fb8a411ec20f4401a403d8aa614dc046814d007a19e42b1848513fe0bb201ec5fb014e1212001c0430a6e0bcc33680a100063eec24081530aa63d7401e84cd21ae232c81484570026188c22d403d8142054c7ae8fbb05e6419c770801301fa2bca001c53700860bcc0508003093e154c04d853700860bcc0508003093e154c0548f2921be41c416e84bd038a0f4c01e842318b5017e033805f07f5026e26690d7013601d4182409ba1ae2f6404d40a980ca0174770837b0137169c03ac14705d9000e2658ee1099201f429b82f321fe19b405486230822117c27185630aca11fc304809b0312132c2648091000606cc03a40a9808a0892050c0a1090205143bf40a1a1fe384c29b849f0aa60284856808d01ba053c0538e1115e5029e84d82ec814b09e45b240a18242090a04ec2f321fe14dc483889b1222163c26790eb12020d140f880a1122a3c0418d809c814343fc875890103e2133c2c78b5b0d8e0276342890881373f347d78792808743fc29b82f321d6249c4ce80431f76246c4b588bb13ba26ec32f866b099e100c3a18fc51285023633e90ed0cfd010e4ce82f321fe43ac29b812b011a0c14780896b008627aa046c12b133a0bcc87f90eb0636023448d896b11760a4432f81f1220d023629b89dc810f0a0c452806e810b184430a892281073ca408a8152808727bc48d8043117501ee03680a0803b061c4238593003901de7e084cc80e30d041c180971819008e01184a10abd00de3068f6d0a6e0bcc2df84cf00e21d1483f8eed07ca144c19c864f08aa01dc147803680ef0f042d2889f060224a2038c51d1eda0bcc29b82290dbe22a44568171114100b62de8f0b00590116022849f0d5238dc8718fbb1c2201dc38384c306aa1d1a022c071211e011403d4071893e01c404184c71d023832041c49f00ff03c4706407180e243cc354835480e301c403f86a907f901fe24f8693095901c6038849f1c6e3eec7fc8085027a01fc041870708ba06b2041cfbb093e04f471b85630d5201f40a081931b0219fc045407f9dd20bbc0f1814103b901c624f84ca8047127c04184cb093e01fc71b85631ff23eec09a86a9211e04f40a08707004619fc04580710c4d020e03f85bf093e020c0bd84c31c16112a041ce371c22127c048807f8b7e01ee24f8fbb01e23a043a58e6680ef03c474084c880d7028c46b405785260cf42038555048e101c8884017802e3b12028cfaf1d0e1762026c7f104361d0a021c1f105220c740268303143e1c141de85a50085013e251824c809b0a443f881f1063a441a024c6e10a06133c0f8831d1ba23c7c66682170b820f2428f4043863a2c9c28f403b889226e201cc161030100d626086610a5617744fd89e680672e041538b968007132c0018090804f01e40e5401d8cde00ca008c595047500360068465004e004426181ad0a7a1772008c027001a004402485dd0a7a14a432984cb108e061c00e90d70ede05fc0228c4f1ef200d42428353028e04dc01d86d721f20cda01ac0350ede313c00680110092132c23d8609221e009c2ee8653008a05fc26885290a22007486b8359034219cc17d8039008500d63b78c4f001a004402484cb08f6443c01385dd0ca601140bf84d10a5214440c3801d21ae119c03d803521aa0d5433980391512010e6828b17194d00e602283cb13162634499830f132900d688784cb08ce037485880828023009c006846508ce1dbc0bf80390b6e01ec0268c4f221e01a400886530a5214f40218187108e132c027847b02ae2b341aa8034809f12141a981350536285c84340118bba28240084039801a119c3b78045189e443c034803906ae055c0358572809b11940bf86570bba0fd402b85a68073027400e800d21ae0114887806906ae0bec1168a05028600e40574027809e0034233846503ce007486b844f0ede0114627910f163601a417d835700a2281401380af0be6106c25e818f0796263446e899d0b5e029a013c465097e130c13a813b03b60134013807d05920622028c46708ca079c58d8045045a130c25f813b0f76120a027c00d08ce11940f38b1b001a119c232809b008a014408a8f292052004c64f8153097e013a028c00d08ce1194028876f01360cdc03b804900fe0c240278083803a435c233817f008a12fc2578b65084e2adc26b80dd0ca61eea03fc045009e12fc257813701f101de0528e3e80a30034233846503ce007486b8045064e180c193835705f63bbc02884bf02821c02028c0f9015e051401cc42704c500c62118f4a801b007401884c521be0fcc1fa84c9001a16dc0bc811303ce198451b81850f960994816801301de36b2018c00d003a) (ReplayFast.packedGroup 6 0x3e4e984951339001e001801b000e168c00e800f004e1e646f48928804f001c001801d001e257c4b082f3114208a4281873d1e3e2e7c4ac81f704de235c2dd82f512ad003e17980030052443445788b104b622a43cc83e70e7a003c013802f112e16ec17a88a6805f07d445340299cb21e7412d40278b460bcc4b18131116500762cb8016800f001c2ab800705e60a8400b876f116a27ac4b28f25221a39643ce8e3313be27542cf8688800f0bcc00b876f116a20ac4f5801313ae133c30f818d003a25947928291063a07c48868feb0e0a1c0c00385030dde09b420f8dd0803b43ac2b44007831a162430f81f1063a0a4438287030a061b843778dd1199a0f7400382af0746074c11c401ba1d612aa00bc0130006273c24a8998802719140018979002e007400984a509123d6a009c01302e6007400d85bf002e191415080030cda00a41fb82f320a6245c2b1856b00b240640134029802e006c17980290c8a0a8417785bf005e38ec1418489113a354a014c01700360bcc0178e3b005100be32284890a2500a624488e28027005c00e82a10052004c2448d190c8a000c775802f00fe1e42017c6451139004e24480170036007417984a50c8a0a8400989a107ce000c456858303da00ba014c017003a191400d82a100060bcc01484a50912004c45689a103da160c1f3802f8976168439f89c10e7a16e42778e1e80531224150801700360074322802905e6000c03e802f0032016484690191dd6169a017c4a519f21e44706835f1c263acc626401d8a6e006c24a8993131a0ca44c5401b8c8a122400d89c321d611e200dc6450542006c00e8029802637ac1978512803b005c322800321de0a1c00b85b50b260a8417990eb0a6e014400e88a109ea258200ec5930b6a0bcc1508051055a24f415684f5113d006e00181ec802f020400d801705e60b843228929066a22da00dc017003a1dec3cd8f2d068a006a00ec6310006184a00dc77b0f3609fa00bc64505421224875832f1bd6004e00989c5002e26fc0c682ef113a24e484589c1003614443a4401b800626fc4e486310ef2270c2d9850905a212ac6954017937e08244e2889d127218dc00b818d0b12000c0f68650802f26fc4e2851121e214544e189c10686180446c85f7019a4422009c2f31159002e33480568007004c001803d0016279c00b855d21c2105a00bc003007a002c00b801305e6006c23c832f05ba23ba00dc003007a43fc005801316c214dc00e806f05e63db400d82ef08c62c64043804b080e279c31a88d305de021449f8463051e2c545d08741116a275c376821103e5006e00d84788017007400b8003007a14dc87f82f31eda19b42c98f0105fa16d430083f500aa438401a80791c7e130408b800b02ee00c200ec017000643fc1798f6d0cda033400e85931e0216d430090e100f238fc260800b1d3a092c5bd82b0802f00a400b8003007a14dc179866d0b263c0417e85b50c0205f40f48037005e06b42668bd9050244241b2843a806f15147f783b5099a00ae0a580308053005c00ec013000600f487f82f31c921504141907f127e118c07f8e7d1945006e7188002802f004c001801d1eda005c24789c2802f265c009c53721fe0bcc024801702f21304014814b029203bc00d801906f2069417685f5002e00a40a5804300921304001803d21fe052429b817901de006c1bc82ed131a05ec01b8013013e04f47ce867f05e63cec2df84b105160e4c0338235071600ac3d0820d1b6e033c6144029802e05ec01b85bf0a6e0bcc014828b00ce0dec0184029806e00c4001803d00de14dc01b8017009213042df83a90052230c026c4230b8500a61da906a802f00dc2df82f3099a236c01b8043099a005c026802900dd013602e80c70105005e01b8003099a012401e85bf0a6e43fc026806100ba031c060822b15e611c4856824902b60cbc00b404d806e13342df82f30052236c0374029806e000c26685bf007a43fc770805f07f60bdc01b8003099a00f42df853709620ec41d583b921b609246e18d7d1b5e36dc68d8029052901260018ed1007a16fc29b89d902e9010e00180370a6e43fc251804f088e17ec7098445075200c201bc003007a16fc29b90ff05e6000483f84a3009e0a0c0de806f06360cbc54688c5006e234a01ec2310086000402180030822157434784bd0c4614dc6ed850706720b2c182876f21fe0bcc01e807521fe000c29b86230ede19b402184d71bb608c42688305041e054c24380a480871dbc87f8f1501863caa01ec91f12e2283400288c6806b12f400190791c7e3b82012c4bf0061000e012803d000600d42c98f0121c20c6c1b38956806b0bcc01e803521fe14dc4cc8907114e264c0268996807b081c0014031806217446d540358a6e000c87f8025040e241c4c982f305960ccc453895708be0d142f34025891e000e0018035138a0bcc0128537007a0ce487f890d139226fc456804d1386164c870895d06ae3fac2db8e44807b1a5401a82f3004a000c29b89c9138a25741a290ff115a26fc486854f1fd62d3c4e185111d0e177201ac0030a6e0b2c3b790ff05e600d2019d10d00921c12012c03305e6009487f80030a6e00d64e489bf121a257445689c3221a1c14024898e806700941ef80030a6e0b2c197831106721d944e440259e0243fc00182f3065e))) (q (q (ReplayFast.packedGroup 6 0x1a41aa802c8013005425f8009003200ac01d40198012005425f84a1003100b62548f5d05da26340c88076803302541898a891b2a10846ce4009802a12fc06283b5105e00540628373076a127c764806700ca004425f84c10ce212c400c80690012021412a90a9012601bc46785c300e610c41f2401980ce01840a5814d0032021c5a5823f04120cc42cc8ff7017e00b401ecb8108462eba016cb21007a3d4c01680470d5d00f66768be30ade33c2016cb2100da3d4c35586b508462ef462f8c6307ae026200cc8c3009a01ba008c015097e1304008801900d202ec0bd8179029600c40628025076a01e483a80b4804b3b4c6ad84848033004400c80150982127c250817b02f202bc05a80790162026c58d825720aa12a200cc0190292005424f8011018a12fc260804109620bb44c6802508aa2662012cdab19e62ebc03d8dba8033004406280250029004609b8015027a12fc01880150022050409e84bf0982010400c802d035a0dec050807915ea004a016c06706e6004c0a08ee9058d006600a813d097e130425086710166022417d8017805a3162008c015027e130400b8375076a0de40308065017201e405a8053028241d40ca8010802f005409e8024802b024403e8015205a006400b86a9026e027a00bc01706aa024403e8015205a0064771803c802f024403e80c7002e00840db80010196131409e8009010a0a5c3d1819721be00c204fcfc906d10246022807d002a024404f80c109950246048807d003240a426440cb836e12840a084c8819304b420386350526002c07a833d1e361bd439482da818f01d404bc0971f62001a062d09b13fe1212061c4dd09fa056a01ac0350b4d02ae2b180bf1c2202aa05ec04f07c6016a047c8d5011e071205dc0ad00e900ee01d8008811311f425080a506ad00ee18d803a803f16fc00f404181120102006c00d00810046008804081730b2402040938b7e024a05bc433008102d61098040816709dc02040b18f760102057c20b008102ae0c38040815309f402040a78dc60102052c4b90081028e7328040814314d4020409d8b9a010204dc5b70081025e2da8040810f16fc14440798bba0102039c7b71b61007e039809b010e01e409b801e80f338c4039809b00f1021e02b849711c901ce04d8073012e3cc411f804107ee268c04e80871269027602089a307ee08fc04e899f01ea253c70c8220813b01044d183f7047e021a04bc13700e5024e075828a811b043c1134041857a010200fc34f003d022e2938e2f212a1f5c7648fd10125021e04b822080ef3a846cb4071953e1dc2025c029009e05c40284033806601740c6805e80931ec48098038808f35ec6328db304a6370a01ecd9f184e05bc6614037863601a2016c4231b3900167768601006e001473189af007a021c51288f714660e0c04b8693008e3ce4260809b0059011e023822f00ed011e60e8d1301f61bac4f0403d806e00140438a1a806f001404e89af1cc6001424880490096011c01b803d07820b3c7468246805b25fc47b8a1b005a0d0404b8ec9181e302c1e58a02805b25fc51288f7143601c45194005935e000400e8691011a022c043814102f604fc002802d15a5021e2508692800b021c24880048137026c00b8ea2813b026c00b85c4813738c404d8021014213347478005025e040404e40a19c623ce40108f3b013b013c00184e100ad026e01080010081023615f8038811700e479d84a8807701a40424003800600ea042c0030115020e00182b88103000c2ff407f80062e5203cc00304cd01d60018c4e80e7000c12c406380062dba02fc00313b5017600188b880b7000c4cd40598006250202bc00311d9015600189e280a3000c4b4404f800626aa025c003145901260018a20808f000c47e4043800627c2020c00313d100f60018988806f000c522403580060cda019c0031231007e020820504020c641e183c5053a007a017c00313a100a600189c6804f000c4f64021800643cc627401d9d1e3ce4266401ba0e2415c2664017826e06da009c00300b5003e00189b8800f000c5ff400580e6000e002800321fe244c4874005802e001c007801b0026188c17980030ede141c1fb833903fa001445a401b8c46000c3b780210a95004e00782f30036004c013401b802e001c0078029003600740374029800643ac3b7896500430fdc0fe401d85e6257471881fb1149006e179801b12ba38c40fd828280370bcc875876f12ae028c14140138a6e004c24789928027005c00380130036398c19c8385099e162424789571c62237441381ef01ca262a00dc48f1329004e3348537002e001c247899312ae18842028e3103f623744cb80471265003e00182f3115e005c00386230ede0c1429b8507139a0cbc02c89cb0672179c4af4007802e000c00785370052004c23a876f000e00744e689910066272a003c00f002e001c29b80131ff20de4017801b0cfe158c23f8409004100be00380131c1a008624a824480371dbc0a081470036245c18b80210665006e00183f68027000c00991030912004e009800f131e006c3cc84691271006e29b89bf05e620fc2bb4013805214dc00780170026006c409880f138626fc0fd838512ba08544e0401b8036156a014c2f3000622bc013c495114d003e001800e803b000c885401b8ede005a003c003000e) (ReplayFast.packedGroup 5 0xa4027800100860034007863b0006025402884590f32140c38d801300ba002405e83bd050a0d341be807f00ae3b340ce85111bb2017a009c00500520004021800d001e18ec027809500a211643cc81f100121c6c0278001008600342d1866700060ef4142862d06fa01fc717805e801b00140148045000d002e19c86ff0101001624780088007000c000c681003e0002001c003005e125400440038006003c02280748007010c013875d00b100060218003005e000c8228003000a004c01080011b761144007400580520084007805900120efc028833d0015000e0028021002a002402c806b06720034001400b8c8603d4064800a8007003c00180290c8603241df800b8016009c26c8246802b0034004858100950026004805a801b128400a4009803200344ce8017131e125c4c880090045005e4998619001a267400b89570ab200844c64019801a031c4ce4017801a267400f80c6801b016c4a9800d0922016a006c017001a016c016898e802f005c1a58932802f016c30c800d092210ac18d8069131d0036499895700b6003430d8906801b24cc00b8007001a14fa00bc00712ae0cfc149863d002e016c34086671c461e5c30c8075008a26341aa80e1080603d403840178662229c4ab8933067e016c18d858d03e217842d6898a8027268c04b40118022005424f8013002e11b400c4017802a127c0158013022a0094053801b018e005c01c803500760d5a00bc013002a127c155847d022a009405384cd0056005c33880c7096200d410480a501120b5c00e82608027006c00a802b0f62031c57986710112004c23d821c804b006c0158017002a127c33884750962113c25e800d17b20124018883506722bcc55a86870f2e1cac012808918590096579812b11aa07141e8898d12ae385c1cc83f10e3e1ab439d808f0ed2127200ecd73011a01bc04e80c28037004400a849f003612f40068bd9006e00c474b82b08037004433880ab0056006c00e80a5004a004a01bc011002a3d7424f800d17a62f640548e97168600fa018c11b08de038c1dd80b0805700b400a8017093e0034015402d801a005c00a849f006200dc016403b86aa028a018c8350f1a1e1c3cd8e510d0626944d480b7133d00b688c8dcf1316263422a8e270f2e02dc39585508057003c02780271c4e1e5c39580b700c61b4a012c095018e00641aa80e68033025400a849f018e04540a98f5d06aa00e200bc00d018e12b2004c009026e005424f84c1097e002409f813d1672415c2508355002e064400c8cc102de308200cc3d10079002600a84bf001200940188009002a127c7018025097e130425081150296)) (q (ReplayFast.packedGroup 2 0x4021800d001e002405e83bd00063e1402a4003817a0004021800d001e18ec0278009077a0d3402b80130b46000c2dd80050106022c379805f00661be2002c005005202f40008043001a003c31d804f00120ef41a680570b76168c056800b00a21bcc3cc87970e361bdc142837d00b206a42874013800a) (ReplayFast.packedGroup 0 0x75000e0044004849b009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23291 : (runProg 6 (evenMask 217) (s23291,get4 s23291 0) p23291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h47 h64 h78 h79 h91 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23291 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z5681 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2082 u102 102),(R (R Z6981 u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z214 65),Z4674,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1229 u96 96),Z6102,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2344 u110 110),Z7191,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3211⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5327 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1471,(R Z6484 u47 47),Z1471,Z1471⟩,⟨Z2639,(R Z7441 u47 47),Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z5564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R (R Z6747 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u53 Z2756 53),(R Z7738 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R (R Z4449 u32 32) u96 96),Z35,Z35⟩,⟨Z1113,(R Z5748 u103 103),Z1113,Z1113⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7026 u64 64) u128 128),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5102 u32 32) u96 96),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1288,Z6198,Z1288,Z1288⟩,⟨Z2430,Z7246,Z2430,Z2430⟩,Z3352⟩,⟨⟨(R u68 Z587 68),(R Z5361 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,Z6544,Z1509,Z1509⟩,⟨Z2684,Z7504,Z2684,Z2684⟩,Z3691⟩,⟨⟨Z913,(R (R (R Z5600 u32 32) u96 96) u103 103),Z913,Z913⟩,⟨(R u4 Z1833 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R Z7800 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4468 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z5860,Z1135,Z1135⟩,⟨Z2228,Z7083,Z2228,Z2228⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z367 68),(R Z5130 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,Z6306,Z1328,Z1328⟩,⟨Z2489,(R (R Z7282 u64 64) u128 128),Z2489,Z2489⟩,Z3427⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u15 Z1567 15),(R (R Z6626 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2714,Z7576,Z2714,Z2714⟩,Z3763⟩,⟨⟨(R Z969 u91 91),(R (R Z5627 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),Z6902,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2866,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2866,Z2866⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4536 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R (R Z6026 u64 64) u128 128),Z1176,Z1176⟩,⟨Z2276,(R Z7160 u47 47),Z2276,Z2276⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5238 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,Z6382,Z1398,Z1398⟩,⟨Z2582,Z7364,Z2582,Z2582⟩,Z3531⟩,⟨⟨(R u15 Z708 15),(R (R Z5515 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1692 65),(R (R Z6685 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3823⟩,⟨⟨(R u68 Z1008 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,Z6927,Z2032,Z2032⟩,(R u57 Z2914 57),(R (R Z4324 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5691 u102 102),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z249 u14 14),Z4688,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1233 u96 96),Z6130,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z7197,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,(R (R Z6492 u64 64) u128 128),Z1476,Z1476⟩,⟨(R Z2661 u123 123),Z7456,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3601⟩,⟨⟨Z859,Z5582,Z859,Z859⟩,⟨Z1805,(R (R Z6763 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2760 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4454 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,Z5802,Z1117,Z1117⟩,⟨(R u46 (R u42 Z2155 42) 46),(R (R Z7036 u64 64) u128 128),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,Z6214,Z1305,Z1305⟩,⟨(R (R Z2449 u79 79) u103 103),Z7259,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3359⟩,⟨⟨Z595,(R (R (R Z5418 u32 32) u91 91) u96 96),Z595,Z595⟩,⟨Z1533,(R (R Z6566 u64 64) u128 128),Z1533,Z1533⟩,⟨Z2697,Z7516,Z2697,Z2697⟩,Z3718⟩,⟨⟨Z917,(R (R (R Z5605 u32 32) u96 96) u103 103),Z917,Z917⟩,⟨(R u68 Z1848 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4141 u102 102)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4484 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,Z5869,Z1155,Z1155⟩,⟨(R Z2239 u123 123),(R Z7115 u47 47),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3072⟩,⟨⟨(R u68 Z377 68),(R Z5137 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z6326,Z1336,Z1336⟩,⟨(R (R Z2503 u110 110) u128 128),Z7296,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3470⟩,⟨⟨(R u78 Z689 78),(R Z5478 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1571,(R Z6642 u47 47),Z1571,Z1571⟩,⟨Z2718,(R (R Z7611 u64 64) u128 128),Z2718,Z2718⟩,Z3780⟩,⟨⟨(R u4 Z978 4),(R (R Z5631 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,Z6909,Z1931,Z1931⟩,(R Z2883 u64 64),Z4252⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4600,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z6042,Z1180,Z1180⟩,⟨(R Z2289 u106 106),(R (R Z7172 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z436,(R (R Z5243 u32 32) u96 96),Z436,Z436⟩,⟨Z1435,Z6412,Z1435,Z1435⟩,⟨Z2602,(R (R Z7369 u64 64) u128 128),Z2602,Z2602⟩,Z3548⟩,⟨⟨(R u15 Z716 15),(R (R Z5519 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2743 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3829⟩,⟨⟨(R u68 Z1015 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,Z6937,Z2039,Z2039⟩,(R u57 Z2920 57),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4438 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R Z5696 u102 102),Z1090,Z1090⟩,⟨(R u121 Z2128 121),Z7004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z262 78),Z4714,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),Z6150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z7227,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5346 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z6514,Z1495,Z1495⟩,⟨Z2666,Z7469,Z2666,Z2666⟩,Z3641⟩,⟨⟨Z888,(R (R (R Z5591 u32 32) u96 96) u102 102),Z888,Z888⟩,⟨(R Z1816 u103 103),(R (R Z6792 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2780 117),Z7769,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4458 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1122,Z5821,Z1122,Z1122⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z5121 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,(R (R Z6230 u64 64) u128 128),Z1315,Z1315⟩,⟨Z2454,(R (R Z7264 u64 64) u128 128),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R u78 Z632 78),(R Z5429 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1543 78),Z6581,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2703,(R (R Z7530 u64 64) u128 128),Z2703,Z2703⟩,Z3727⟩,⟨⟨Z942,(R (R Z5618 u32 32) u96 96),Z942,Z942⟩,⟨(R u68 Z1857 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4162⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4500 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z5974,Z1161,Z1161⟩,⟨(R u42 Z2243 42),Z7123,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3076⟩,⟨⟨(R u1 Z389 1),Z5176,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z6346 u64 64) u128 128),Z1340,Z1340⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7302,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨(R u78 Z699 78),(R Z5497 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6654,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2728 53),Z7635,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3789⟩,⟨⟨(R u4 Z986 4),(R (R Z5636 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u46 Z1939 46),(R (R Z6916 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z2898,(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4620,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1207 u32 32),Z6074,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2293,Z7179,Z2293,Z2293⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z493,(R (R Z5247 u102 102) u103 103),Z493,Z493⟩,⟨(R (R Z1443 u91 91) u96 96),Z6422,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2609,(R (R Z7387 u64 64) u128 128),Z2609,Z2609⟩,Z3568⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5528 u102 102),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1735,Z6715,Z1735,Z1735⟩,⟨(R u117 Z2748 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3837⟩,⟨⟨(R u53 Z1032 53),(R (R Z5652 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2056,(R Z6943 u47 47),Z2056,Z2056⟩,(R u57 Z2927 57),(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4444 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5703 u102 102),Z1103,Z1103⟩,⟨(R u42 Z2140 42),(R Z7013 u47 47),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z304,(R Z5061 u102 102),Z304,Z304⟩,⟨(R u121 Z1271 121),Z6174,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2362 46),(R Z7235 u47 47),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3337⟩,⟨⟨(R u68 Z580 68),(R (R Z5350 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R (R Z6531 u64 64) u128 128),Z1499,Z1499⟩,⟨Z2671,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2671,Z2671⟩,Z3683⟩,⟨⟨Z903,(R (R (R Z5595 u32 32) u96 96) u102 102),Z903,Z903⟩,⟨(R u4 Z1825 4),Z6821,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2786 117),(R Z7784 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4464 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,Z5837,Z1126,Z1126⟩,⟨Z2216,(R (R Z7067 u64 64) u128 128),Z2216,Z2216⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5125 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,Z6286,Z1320,Z1320⟩,⟨Z2472,Z7276,Z2472,Z2472⟩,Z3415⟩,⟨⟨Z645,(R (R (R Z5435 u32 32) u91 91) u96 96),Z645,Z645⟩,⟨Z1553,Z6594,Z1553,Z1553⟩,⟨Z2707,(R (R Z7556 u64 64) u128 128),Z2707,Z2707⟩,Z3741⟩,⟨⟨(R Z964 u91 91),(R (R Z5623 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6892,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),(R Z7834 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4512 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,Z5994,Z1165,Z1165⟩,⟨(R u42 Z2254 42),(R (R Z7144 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,Z6358,Z1363,Z1363⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7335,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5510 u32 32) u96 96) u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z6670 u64 64) u128 128),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩,⟨⟨(R u68 Z999 68),(R (R Z5640 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),Z6923,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z2907 u128 128),Z4296⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4652,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1215,(R Z6092 u47 47),Z1215,Z1215⟩,⟨(R Z2321 u47 47),Z7183,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5290,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,(R (R Z6446 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2621,Z7425,Z2621,Z2621⟩,Z3583⟩,⟨⟨(R u78 Z797 78),(R Z5540 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6730 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2752 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩,⟨⟨(R u117 Z1056 117),(R (R Z5661 u102 102) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6970 u64 64) u128 128),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u121 Z2932 121),(R Z4376 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z5683 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6983,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z218 65),Z4676,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1230 u96 96),Z6110,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2345 u110 110),Z7193,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5328 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R (R Z6489 u64 64) u128 128),Z1472,Z1472⟩,⟨Z2646,(R (R Z7452 u64 64) u128 128),Z2646,Z2646⟩,Z3593⟩,⟨⟨(R u65 Z840 65),Z5568,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6755,Z1782,Z1782⟩,⟨(R u53 Z2757 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4450 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R Z5752 u103 103),Z1114,Z1114⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7030 u64 64) u128 128),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5107,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1299,Z6206,Z1299,Z1299⟩,⟨Z2433,(R (R Z7247 u64 64) u128 128),Z2433,Z2433⟩,Z3353⟩,⟨⟨(R u68 Z589 68),Z5404,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1518,Z6546,Z1518,Z1518⟩,⟨Z2689,Z7506,Z2689,Z2689⟩,Z3692⟩,⟨⟨Z914,(R (R (R Z5601 u32 32) u96 96) u103 103),Z914,Z914⟩,⟨(R u4 Z1834 4),(R (R Z6847 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),Z7801,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z3923 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4472 u102 102) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,Z5862,Z1141,Z1141⟩,⟨Z2233,Z7089,Z2233,Z2233⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z371 68),(R Z5131 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,Z6314,Z1329,Z1329⟩,⟨Z2498,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3428⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1568,(R (R Z6628 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2715,(R (R Z7577 u64 64) u128 128),Z2715,Z2715⟩,Z3775⟩,⟨⟨Z970,(R (R Z5628 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1914 117),Z6905,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,(R (R Z7848 u64 64) u128 128),Z2878,Z2878⟩,Z4226⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4548 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z6028 u64 64) u128 128),Z1177,Z1177⟩,⟨Z2278,(R (R Z7162 u64 64) u128 128),Z2278,Z2278⟩,Z3105⟩,⟨⟨(R u65 Z428 65),(R (R Z5239 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),Z6394,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2585,Z7365,Z2585,Z2585⟩,Z3534⟩,⟨⟨(R u15 Z710 15),(R (R Z5516 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2740 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3826⟩,⟨⟨(R u68 Z1010 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,(R (R Z6931 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2916 57),(R (R Z4328 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4434 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,(R Z5693 u102 102),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z7001,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z250 u14 14),Z4696,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),Z6134,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2350 46),(R Z7199 u47 47),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z557 4),(R (R Z5343 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,Z6494,Z1479,Z1479⟩,⟨Z2662,(R Z7458 u47 47),Z2662,Z2662⟩,Z3613⟩,⟨⟨Z864,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z864,Z864⟩,⟨(R Z1813 u103 103),Z6781,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4455 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5804,Z1118,Z1118⟩,⟨(R u42 Z2156 42),Z7037,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z5118 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z6222 u47 47),Z1310,Z1310⟩,⟨(R (R Z2451 u79 79) u103 103),Z7260,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3372⟩,⟨⟨Z599,(R (R Z5420 u91 91) u103 103),Z599,Z599⟩,⟨(R u78 Z1534 78),(R (R Z6567 u64 64) u128 128),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2698,(R Z7519 u47 47),Z2698,Z2698⟩,Z3719⟩,⟨⟨Z935,(R (R (R Z5606 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨(R u68 Z1851 68),(R Z6871 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4144 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4488 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1157,Z5954,Z1157,Z1157⟩,⟨(R Z2240 u123 123),(R (R Z7117 u64 64) u128 128),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z5141 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z6330,Z1337,Z1337⟩,⟨(R (R Z2504 u110 110) u128 128),Z7298,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3471⟩,⟨⟨(R u78 Z690 78),(R Z5486 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u15 Z1572 15),Z6646,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2721 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3783⟩,⟨⟨(R u4 Z980 4),(R (R Z5632 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1935 46),Z6910,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2891,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4608,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨(R Z2290 u106 106),Z7173,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z5244 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1436,Z6414,Z1436,Z1436⟩,⟨Z2606,(R (R Z7376 u64 64) u128 128),Z2606,Z2606⟩,Z3550⟩,⟨⟨(R u15 Z717 15),(R (R Z5520 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1706,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1706,Z1706⟩,⟨(R u117 Z2744 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩,⟨⟨(R u68 Z1016 68),(R (R Z5649 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,Z6938,Z2044,Z2044⟩,(R u57 Z2921 57),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4439 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5698 u102 102),Z1093,Z1093⟩,⟨(R Z2131 u106 106),(R Z7006 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u78 Z268 78),Z4716,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1248 57),Z6162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2356 46),Z7229,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z5347 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R Z6524 u47 47),Z1496,Z1496⟩,⟨Z2667,(R (R Z7473 u64 64) u128 128),Z2667,Z2667⟩,Z3642⟩,⟨⟨Z892,(R (R (R Z5592 u32 32) u96 96) u102 102),Z892,Z892⟩,⟨(R Z1817 u103 103),Z6794,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2781 117),Z7771,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R (R Z4460 u32 32) u96 96),Z88,Z88⟩,⟨Z1123,Z5828,Z1123,Z1123⟩,⟨(R Z2210 u47 47),Z7048,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5122 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z6232 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u46 Z2465 46),Z7266,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3380⟩,⟨⟨(R u78 Z633 78),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1545 78),Z6582,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2704,(R (R Z7538 u64 64) u128 128),Z2704,Z2704⟩,Z3735⟩,⟨⟨Z944,(R (R Z5619 u32 32) u96 96),Z944,Z944⟩,⟨(R u68 Z1859 68),Z6884,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2833 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4165⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4504 u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,Z5978,Z1162,Z1162⟩,⟨(R u42 Z2244 42),(R (R Z7127 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3092⟩,⟨⟨(R u1 Z392 1),(R (R Z5195 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R (R Z6348 u64 64) u128 128),Z1347,Z1347⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7304 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5500 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6661 u47 47),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7640 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3791⟩,⟨⟨(R u4 Z987 4),(R (R Z5637 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1942 46),Z6917,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2901,Z4280⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4632,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),Z6078,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2294 u106 106),Z7180,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z500 15),(R Z5266 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1444 u91 91),Z6430,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2610,(R (R Z7391 u64 64) u128 128),Z2610,Z2610⟩,Z3570⟩,⟨⟨Z758,(R Z5530 u102 102),Z758,Z758⟩,⟨Z1741,Z6716,Z1741,Z1741⟩,⟨(R u117 Z2749 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3839⟩,⟨⟨(R u53 Z1038 53),(R (R Z5656 u102 102) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2073,(R (R Z6945 u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z2928 57),(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4445 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R Z5728 u103 103),Z1104,Z1104⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z7015 u64 64) u128 128),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u57 Z2953 57)⟩,⟨⟨Z310,(R (R Z5075 u32 32) u96 96),Z310,Z310⟩,⟨(R u121 Z1279 121),Z6182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R (R Z7237 u64 64) u128 128),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R (R Z5351 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R (R Z6532 u64 64) u128 128),Z1500,Z1500⟩,⟨Z2674,(R (R Z7488 u64 64) u128 128),Z2674,Z2674⟩,Z3684⟩,⟨⟨Z905,(R (R (R Z5596 u32 32) u96 96) u102 102),Z905,Z905⟩,⟨(R u4 Z1827 4),Z6823,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,Z5838,Z1127,Z1127⟩,⟨Z2219,Z7071,Z2219,Z2219⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5126 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R (R Z6290 u64 64) u128 128),Z1322,Z1322⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1564,(R (R Z6597 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2709,(R (R Z7560 u64 64) u128 128),Z2709,Z2709⟩,Z3743⟩,⟨⟨Z966,(R (R Z5624 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z6898 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4520 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,Z6002,Z1169,Z1169⟩,⟨Z2267,(R (R Z7151 u64 64) u128 128),Z2267,Z2267⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5234,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,Z6362,Z1364,Z1364⟩,⟨Z2560,(R (R Z7342 u64 64) u128 128),Z2560,Z2560⟩,Z3505⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5512 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1659,(R (R Z6672 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u53 Z2736 53),Z7655,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R u68 Z1002 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),Z6924,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2909 u128 128),Z4303⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4656,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1218,Z6094,Z1218,Z1218⟩,⟨Z2334,Z7186,Z2334,Z2334⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z541 u79 79),Z5296,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,(R (R Z6448 u64 64) u128 128),Z1450,Z1450⟩,⟨Z2623,Z7428,Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u78 Z799 78),Z5557,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6734,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2753,(R (R Z7726 u64 64) u128 128),Z2753,Z2753⟩,Z3858⟩,⟨⟨(R u117 Z1058 117),(R Z5673 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6973,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u121 Z2933 121),Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5685 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6989 u47 47),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z219 65),Z4680,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1231,Z6114,Z1231,Z1231⟩,⟨(R Z2346 u110 110),Z7194,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z551 4),Z5332,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z6490 u64 64) u128 128),Z1473,Z1473⟩,⟨Z2649,Z7453,Z2649,Z2649⟩,Z3594⟩,⟨⟨(R u65 Z845 65),Z5570,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6756,Z1787,Z1787⟩,⟨(R u53 Z2758 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4452 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,Z5792,Z1115,Z1115⟩,⟨(R u42 Z2151 42),(R Z7034 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2974 121)⟩,⟨⟨Z334,Z5111,Z334,Z334⟩,⟨Z1300,Z6210,Z1300,Z1300⟩,⟨Z2439,(R (R Z7256 u64 64) u128 128),Z2439,Z2439⟩,Z3355⟩,⟨⟨(R u68 Z590 68),Z5406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6564,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2693,(R (R Z7511 u64 64) u128 128),Z2693,Z2693⟩,Z3696⟩,⟨⟨Z915,(R (R (R Z5603 u32 32) u96 96) u103 103),Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z6860 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4480 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5864,Z1151,Z1151⟩,⟨(R Z2236 u123 123),(R (R Z7094 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3052⟩,⟨⟨(R u68 Z372 68),(R Z5133 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z6318,Z1330,Z1330⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3430⟩,⟨⟨(R u78 Z684 78),(R (R Z5452 u91 91) u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u15 Z1569 15),Z6630,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2716,Z7586,Z2716,Z2716⟩,Z3776⟩,⟨⟨(R u4 Z973 4),(R (R Z5629 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6906,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4232⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4552 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z6030,Z1178,Z1178⟩,⟨Z2285,(R (R Z7166 u64 64) u128 128),Z2285,Z2285⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5240 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R (R Z6398 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2598,(R Z7367 u47 47),Z2598,Z2598⟩,Z3540⟩,⟨⟨(R u15 Z711 15),(R (R Z5517 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1698 65),(R (R Z6688 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3827⟩,⟨⟨(R u68 Z1012 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2035,Z6934,Z2035,Z2035⟩,(R u57 Z2917 57),(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4436 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R Z5694 u102 102),Z1087,Z1087⟩,⟨(R u121 Z2125 121),Z7002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2946⟩,⟨⟨(R Z253 u14 14),Z4704,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1235,Z6142,Z1235,Z1235⟩,⟨(R u46 Z2351 46),(R (R Z7201 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3257⟩,⟨⟨(R u4 Z560 4),(R (R Z5344 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,Z6498,Z1485,Z1485⟩,⟨(R Z2663 u123 123),(R (R Z7460 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3620⟩,⟨⟨Z882,(R (R (R Z5589 u32 32) u96 96) u102 102),Z882,Z882⟩,⟨(R Z1814 u103 103),Z6784,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2762 53),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4456 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,Z5812,Z1119,Z1119⟩,⟨Z2189,Z7038,Z2189,Z2189⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5119 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R Z6224 u47 47),Z1311,Z1311⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7262 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3373⟩,⟨⟨(R u15 Z615 15),(R Z5423 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1535,(R (R Z6568 u64 64) u128 128),Z1535,Z1535⟩,⟨Z2700,(R (R Z7521 u64 64) u128 128),Z2700,Z2700⟩,Z3721⟩,⟨⟨Z938,(R (R (R Z5607 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨(R u68 Z1853 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4157⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4492 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5962,Z1158,Z1158⟩,⟨(R Z2241 u123 123),Z7120,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z379 68),Z5165,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z6338 u47 47),Z1338,Z1338⟩,⟨(R (R Z2506 u110 110) u128 128),Z7299,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3472⟩,⟨⟨(R u78 Z692 78),(R Z5494 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u15 Z1573 15),(R (R Z6650 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2725 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩,⟨⟨(R u4 Z982 4),(R (R Z5634 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6911,Z1937,Z1937⟩,Z2895,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4614,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z6062,Z1182,Z1182⟩,⟨(R Z2291 u106 106),Z7176,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5245 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6416,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2607,(R (R Z7382 u64 64) u128 128),Z2607,Z2607⟩,Z3563⟩,⟨⟨(R u15 Z719 15),(R (R Z5521 u102 102) u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1712,(R (R Z6710 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u117 Z2745 117),Z7691,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3833⟩,⟨⟨Z1023,(R (R Z5650 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2052,Z6940,Z2052,Z2052⟩,(R u57 Z2922 57),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4440 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R Z5699 u102 102),Z1098,Z1098⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z7008 u64 64) u128 128),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z277 u102 102),Z4732,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1268 121),(R (R Z6166 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z7230,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z574 68),(R (R Z5348 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R (R Z6529 u64 64) u128 128),Z1497,Z1497⟩,⟨Z2668,(R (R Z7478 u64 64) u128 128),Z2668,Z2668⟩,Z3649⟩,⟨⟨Z897,(R (R (R Z5593 u32 32) u96 96) u102 102),Z897,Z897⟩,⟨Z1818,Z6795,Z1818,Z1818⟩,⟨(R u117 Z2783 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,Z5830,Z1124,Z1124⟩,⟨(R Z2212 u47 47),(R (R Z7052 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z5123 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z6234,Z1317,Z1317⟩,⟨(R u46 Z2467 46),Z7267,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3382⟩,⟨⟨(R u78 Z634 78),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1546 78),(R Z6590 u47 47),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2705,(R (R Z7545 u64 64) u128 128),Z2705,Z2705⟩,Z3737⟩,⟨⟨Z950,(R (R Z5621 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1860 68),Z6885,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4506 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,Z5982,Z1163,Z1163⟩,⟨(R u42 Z2245 42),Z7131,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3094⟩,⟨⟨(R u1 Z398 1),(R Z5208 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z6350,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5508 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6662 u47 47),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2731 53),Z7641,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3797⟩,⟨⟨(R u4 Z989 4),(R (R Z5638 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,Z6920,Z1981,Z1981⟩,Z2904,Z4288⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4642,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1211,Z6082,Z1211,Z1211⟩,⟨Z2295,Z7181,Z2295,Z2295⟩,Z3158⟩,⟨⟨(R u15 Z512 15),Z5285,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6440 u47 47),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2611,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2611,Z2611⟩,Z3574⟩,⟨⟨(R u15 Z765 15),(R Z5535 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6719,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2750 117),Z7707,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3840⟩,⟨⟨(R u53 Z1041 53),(R (R Z5657 u102 102) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2076,(R (R Z6958 u64 64) u128 128),Z2076,Z2076⟩,(R u57 Z2929 57),(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4446 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z5730 u103 103),Z1105,Z1105⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7021 u64 64) u128 128),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R Z328 u79 79),(R Z5076 u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),Z6190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z7242,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3341⟩,⟨⟨(R u68 Z583 68),(R (R Z5352 u102 102) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,Z6538,Z1505,Z1505⟩,⟨Z2677,(R (R Z7500 u64 64) u128 128),Z2677,Z2677⟩,Z3686⟩,⟨⟨Z908,(R (R (R Z5597 u32 32) u96 96) u102 102),Z908,Z908⟩,⟨(R u4 Z1828 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2805 u102 102),(R (R Z7790 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4466 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,Z5855,Z1128,Z1128⟩,⟨Z2220,Z7073,Z2220,Z2220⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5127 u102 102) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,Z6294,Z1325,Z1325⟩,⟨Z2485,(R Z7280 u47 47),Z2485,Z2485⟩,Z3422⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1565 15),(R (R Z6600 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2710,(R (R Z7566 u64 64) u128 128),Z2710,Z2710⟩,Z3756⟩,⟨⟨(R Z967 u91 91),(R (R Z5625 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z6900 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4524 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,Z6006,Z1172,Z1172⟩,⟨Z2273,(R Z7155 u47 47),Z2273,Z2273⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,Z6366,Z1367,Z1367⟩,⟨Z2576,(R (R Z7361 u64 64) u128 128),Z2576,Z2576⟩,Z3527⟩,⟨⟨(R u15 Z706 15),(R (R Z5513 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),(R Z6678 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨(R u68 Z1004 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z6925,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R Z2910 u128 128),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4658,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1221,(R (R Z6098 u64 64) u128 128),Z1221,Z1221⟩,⟨Z2336,(R (R Z7187 u64 64) u128 128),Z2336,Z2336⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z543 u91 91),Z5308,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1469,Z6462,Z1469,Z1469⟩,⟨Z2634,(R Z7431 u47 47),Z2634,Z2634⟩,Z3586⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5560,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3859⟩,⟨⟨(R u117 Z1059 117),(R Z5675 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6974,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u121 Z2934 121),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R Z5688 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2943 121)⟩,⟨⟨Z228,Z4684,Z228,Z228⟩,⟨(R Z1232 u96 96),Z6126,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2347,Z7196,Z2347,Z2347⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R (R Z6491 u64 64) u128 128),Z1474,Z1474⟩,⟨(R Z2660 u123 123),Z7455,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3596⟩,⟨⟨(R u65 Z851 65),Z5579,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6758,Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4453 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,Z5794,Z1116,Z1116⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z6213,Z1302,Z1302⟩,⟨(R Z2448 u103 103),Z7257,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3357⟩,⟨⟨(R u68 Z592 68),Z5407,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),(R (R Z6565 u64 64) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2694,Z7514,Z2694,Z2694⟩,Z3716⟩,⟨⟨Z916,(R (R (R Z5604 u32 32) u96 96) u103 103),Z916,Z916⟩,⟨(R u4 Z1837 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z7805 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4482 u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5866,Z1153,Z1153⟩,⟨(R Z2238 u123 123),Z7109,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3068⟩,⟨⟨(R u68 Z373 68),(R Z5134 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z6322,Z1335,Z1335⟩,⟨(R Z2502 u110 110),Z7295,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3462⟩,⟨⟨(R u78 Z686 78),(R (R Z5453 u91 91) u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u15 Z1570 15),Z6634,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2717,(R (R Z7596 u64 64) u128 128),Z2717,Z2717⟩,Z3778⟩,⟨⟨(R u4 Z976 4),(R (R Z5630 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6908,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z2881 u64 64),Z4248⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4592,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z6034,Z1179,Z1179⟩,⟨Z2287,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2287,Z2287⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5241 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R Z6400 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2599,Z7368,Z2599,Z2599⟩,Z3543⟩,⟨⟨(R u15 Z713 15),(R (R Z5518 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1700 65),(R Z6702 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3828⟩,⟨⟨(R u68 Z1013 68),(R (R Z5647 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,Z6935,Z2038,Z2038⟩,(R u57 Z2918 57),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4437 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5695 u102 102),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z7003,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z254 u14 14),Z4708,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),Z6146,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z7220,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z5345 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z6502,Z1487,Z1487⟩,⟨(R Z2665 u123 123),Z7463,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3632⟩,⟨⟨Z885,(R (R (R Z5590 u32 32) u96 96) u102 102),Z885,Z885⟩,⟨Z1815,Z6787,Z1815,Z1815⟩,⟨(R u53 Z2763 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4457 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z5816,Z1120,Z1120⟩,⟨Z2193,Z7042,Z2193,Z2193⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z345 4),(R (R Z5120 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z6226,Z1313,Z1313⟩,⟨(R (R Z2453 u79 79) u103 103),Z7263,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3375⟩,⟨⟨(R u78 Z631 78),(R Z5424 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),Z6574,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2701,Z7525,Z2701,Z2701⟩,Z3722⟩,⟨⟨Z941,(R (R Z5617 u32 32) u96 96),Z941,Z941⟩,⟨(R u68 Z1854 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4160⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4496 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,Z5966,Z1160,Z1160⟩,⟨Z2242,Z7122,Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨Z384,Z5170,Z384,Z384⟩,⟨Z1339,Z6342,Z1339,Z1339⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7301,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨(R u78 Z695 78),(R Z5496 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,(R (R Z6652 u64 64) u128 128),Z1594,Z1594⟩,⟨(R u53 Z2726 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3787⟩,⟨⟨(R u4 Z984 4),(R (R Z5635 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u46 Z1938 46),(R Z6914 u47 47),(R u46 Z1938 46),(R u46 Z1938 46)⟩,Z2897,(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4616,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,Z6065,Z1186,Z1186⟩,⟨(R Z2292 u106 106),Z7177,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5246 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6418,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2608,Z7386,Z2608,Z2608⟩,Z3566⟩,⟨⟨(R u15 Z722 15),(R Z5525 u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u42 Z1729 42),(R (R Z6712 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2747 117),Z7695,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3835⟩,⟨⟨(R u53 Z1027 53),(R (R Z5651 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2055,Z6941,Z2055,Z2055⟩,(R u57 Z2926 57),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4442 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5702 u102 102),Z1101,Z1101⟩,⟨(R u42 Z2138 42),Z7011,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z301 15),(R (R Z5060 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R (R Z6168 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z7231,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3331⟩,⟨⟨(R u68 Z577 68),(R (R Z5349 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R (R Z6530 u64 64) u128 128),Z1498,Z1498⟩,⟨Z2669,(R (R Z7482 u64 64) u128 128),Z2669,Z2669⟩,Z3651⟩,⟨⟨Z899,(R (R (R Z5594 u32 32) u96 96) u102 102),Z899,Z899⟩,⟨(R u4 Z1822 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R (R Z7781 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4462 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,Z5833,Z1125,Z1125⟩,⟨(R Z2215 u47 47),Z7053,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5124 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,Z6270,Z1319,Z1319⟩,⟨(R u46 Z2469 46),(R (R Z7271 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3413⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1548 u96 96),(R Z6592 u47 47),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2706,(R (R Z7551 u64 64) u128 128),Z2706,Z2706⟩,Z3738⟩,⟨⟨Z956,(R (R Z5622 u32 32) u96 96),Z956,Z956⟩,⟨(R u68 Z1862 68),Z6886,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2836 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4185⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4508 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1164,Z5990,Z1164,Z1164⟩,⟨Z2248,(R (R Z7136 u64 64) u128 128),Z2248,Z2248⟩,Z3098⟩,⟨⟨(R u65 Z415 65),(R (R Z5222 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6354,Z1358,Z1358⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7334,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5509 u32 32) u96 96) u102 102),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6666,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩,⟨⟨(R u4 Z990 4),(R (R Z5639 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z6921,Z1984,Z1984⟩,(R Z2906 u128 128),Z4291⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4644,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1212,(R Z6090 u47 47),Z1212,Z1212⟩,⟨(R u46 Z2302 46),Z7182,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R Z3180 u64 64)⟩,⟨⟨Z517,Z5288,Z517,Z517⟩,⟨(R Z1446 u96 96),Z6442,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2613,(R (R Z7397 u64 64) u128 128),Z2613,Z2613⟩,Z3575⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5538 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1762 u106 106),Z6722,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3841⟩,⟨⟨(R u117 Z1053 117),(R (R Z5660 u102 102) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6964,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u121 Z2931 121),(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4448 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R Z5742 u103 103),Z1107,Z1107⟩,⟨(R u42 Z2145 42),Z7025,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5089 u32 32) u91 91) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1282 u91 91),Z6197,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2428,(R Z7245 u47 47),Z2428,Z2428⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R Z5359 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1507,Z6542,Z1507,Z1507⟩,⟨Z2681,Z7501,Z2681,Z2681⟩,Z3690⟩,⟨⟨Z911,(R (R (R Z5599 u32 32) u96 96) u103 103),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2806,Z2806⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4467 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z5858,Z1129,Z1129⟩,⟨Z2222,Z7074,Z2222,Z2222⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z366 68),(R Z5129 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,Z6298,Z1326,Z1326⟩,⟨Z2487,Z7281,Z2487,Z2487⟩,Z3424⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,Z6602,Z1566,Z1566⟩,⟨Z2713,Z7567,Z2713,Z2713⟩,Z3761⟩,⟨⟨(R Z968 u91 91),(R (R Z5626 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z6901,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,(R (R Z7842 u64 64) u128 128),Z2859,Z2859⟩,(R Z4208 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4532 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,Z6022,Z1175,Z1175⟩,⟨Z2274,(R (R Z7157 u64 64) u128 128),Z2274,Z2274⟩,(R Z3102 u123 123)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z6374,Z1394,Z1394⟩,⟨Z2581,Z7362,Z2581,Z2581⟩,Z3530⟩,⟨⟨(R u15 Z707 15),(R (R Z5514 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),Z7661,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3809⟩,⟨⟨(R u68 Z1006 68),(R (R Z5643 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6926,Z2030,Z2030⟩,(R Z2911 u128 128),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4660,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1224,(R (R Z6100 u64 64) u128 128),Z1224,Z1224⟩,⟨(R Z2342 u110 110),Z7190,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5312,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1470,Z6474,Z1470,Z1470⟩,⟨Z2635,(R (R Z7433 u64 64) u128 128),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z811,Z5562,Z811,Z811⟩,⟨Z1771,(R Z6745 u47 47),Z1771,Z1771⟩,⟨(R u53 Z2755 53),Z7736,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3860⟩,⟨⟨(R u117 Z1062 117),(R Z5680 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2081 u103 103),(R Z6979 u47 47),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2939 121),Z4416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23291 ok23291)
