import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30010 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375413) (lf 101165404979226) (lf 90119)) (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 9371873833230728282170) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 16845766704) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885787659) (lf 3359079) (lf 101166881374256) (lf 2885787659)) (node (lf 1417261) (lf 138546787336220) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 136355548954736) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 6936669403027247153164) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 1089566) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 131948912214046) (lf 132503030849681) (lf 132503030849681)) (node (lf 117661905731730) (lf 1144031961552732246) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121131109) (lf 990879888481452046) (lf 8121131109) (lf 8121131109))) (node (node (lf 12483518602) (lf 1089626) (lf 12483518602) (lf 12483518602)) (node (lf 1515577) (lf 9371864819434403758126) (lf 1515577) (lf 1515577)) (node (lf 8523620431) (lf 16845537300) (lf 8523620431) (lf 8523620431)) (node (lf 17114808510) (lf 846758099175309332) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1597575) (lf 3547567) (lf 127553684439066) (lf 1597575)) (node (lf 8412526037914533249156) (lf 131948911771676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 1044959920871243838) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 103366441533496) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 11543085086) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849541) (lf 8486529206778466173004) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980732527781374738436) (lf 11678031918) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1117018059967332382) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 8855473106447699329120) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 104463134605326) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020865789331144716) (lf 16644087928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 12080332852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288929) (lf 1130491477735243802) (lf 6510288929) (lf 6510288929)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3178833) (lf 990899680899006496) (lf 122887)) (node (lf 7046766631) (lf 13690830876) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 16107044948) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 1859664) (lf 614443) (lf 614443))) (node (node (lf 113809185431691) (lf 3506557) (lf 990910677894496316) (lf 113809185431691)) (node (lf 25841409253391) (lf 1080962874132037662) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 8412679181188222074958) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 14765096972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 98961684070407) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426865689) (lf 124803965648908) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 6493947549655459119124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595983) (lf 1026933973798649934) (lf 2080595983) (lf 2080595983)) (node (lf 1548349) (lf 98962086985780) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1022413883174158368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 792716003158392854) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3359067) (lf 104464611000356) (lf 1384583)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 17046683738) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 5682263784414951669772) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 229381) (lf 14765555780) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 16643981342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1144031961552699476) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 7305586271203111387150) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 102260219002885) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 810743596478529582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9150593986187843141784) (lf 124804099866638) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347516) (lf 87970862596116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756950164750401552) (lf 1117010364392734806) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 9298239976024551850036) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 90166597910564) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7010483408616565243930) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3178809) (lf 103364428267546) (lf 286731)) (node (lf 55528894341157) (lf 1144052852273938437) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1144016568389943354) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 1044959920468590648) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3309929) (lf 104465416306736) (lf 11476770955)) (node (lf 33538124849165) (lf 1035953265466703900) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 139654620758136) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 693631313797922828) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 139646903238686) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 1035945568885194782) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 64327403610133) (lf 9372026971011221946454) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 90169483231246) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 15033171975) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058262794264) (lf 1080959575597416494) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8523571287) (lf 1022408384944848918) (lf 8523571287) (lf 8523571287)) (node (lf 3293443) (lf 990896381558767636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3293509) (lf 6936768493214165762080) (lf 1335443)) (node (lf 10846892702916925472774) (lf 1144008871808172060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 918844288368394372) (lf 117661569302606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579048063144) (lf 1022435875822960708) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552835723) (lf 3375481) (lf 118759604551736) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 1080958476085461022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9150621000632472748108) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 96766418878476) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 95666437783598) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 1144046255204073502) (lf 1466515) (lf 1466515)) (node (lf 118761685926086) (lf 9372026978707803340900) (lf 118761685926086) (lf 118761685926086)) (node (lf 7986798679) (lf 107761669537806) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121435) (lf 16912539772) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559979) (lf 136351522422836) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101296856) (lf 1130506870898262042) (lf 15101296856) (lf 15101296856)) (node (lf 3244303) (lf 693636811356061718) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3293521) (lf 14765260832) (lf 1171591)) (node (lf 3825606697) (lf 737308) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 14362034262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 15235481688) (lf 2056429) (lf 2056429))) (node (node (lf 927820697673220230) (lf 3408255) (lf 107764890763326) (lf 927820697673220230)) (node (lf 105015240155303) (lf 1008908577555300382) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 1026933971449757774) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1085498367919587504) (lf 6124985643284297842702) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 1035926879268028468) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297449857048) (lf 15234859020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121530463204868280) (lf 693635711844433940) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228112407) (lf 6040485893) (lf 4228112407) (lf 4228112407)) (node (lf 33539064438813) (lf 1144013269855010868) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 1022425977802244128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 7969840199041750106134) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3490139) (lf 127554355527716) (lf 1384581)) (node (lf 3959808043) (lf 1080977167783411740) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 136354475212896) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 6936642381429482881036) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 5637373957) (lf 118760544075846) (lf 10805715087)) (node (lf 26941189365777) (lf 112156226453534) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418129) (lf 1117018059967332436) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 6125012664882062114830) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1080966172666970117) (lf 1269787) (lf 1269787)) (node (lf 12416606359) (lf 113261375242286) (lf 12416606359) (lf 12416606359)) (node (lf 138553499295948) (lf 16845488142) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 990882087907393556) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15033704592) (lf 138547525812314) (lf 15033704592) (lf 15033704592)) (node (lf 138551150149804) (lf 113262180548666) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214755541699262988326) (lf 15235055652) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227943) (lf 990882088310046746) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 104463939911706) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 245788) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 1022425979681292348) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3539307) (lf 107763951239216) (lf 13624270987)) (node (lf 97318390292645) (lf 1080990361923141660) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1144026463994544204) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 6936696424625011425292) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 11543814188) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 125351037190174) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486509076) (lf 1144039658134208602) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852433461) (lf 91268994875406) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 15301927012) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 9371981913024715604014) (lf 16711622825) (lf 16711622825)) (node (lf 8523571231) (lf 1022425977131155478) (lf 8523571231) (lf 8523571231)) (node (lf 3383707) (lf 108861583835156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3260743) (lf 6936804522011184791584) (lf 106501)) (node (lf 11745419427) (lf 1026919677798285340) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878649892996) (lf 126457662455886) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 16845930564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891447050372) (lf 3473785) (lf 8560145037491505184828) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 927837185984806942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 9372062994310682837068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 103363488743436) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 1116988374025961518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 783720899202629676) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211594469526) (lf 2056291) (lf 118211594469526) (lf 118211594469526)) (node (lf 66527500640313) (lf 9530114062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214846487) (lf 17046757502) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 8855355988668131672116) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 1130522264061280282) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 6789122477532624715798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3473749) (lf 792723699739787300) (lf 204817)) (node (lf 11879653543) (lf 16107044892) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 15571116136) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 9059942428) (lf 127556100358206) (lf 1187857)) (node (lf 131404458762415) (lf 13825064990) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813011087502) (lf 8412724217184495861838) (lf 113813011087502) (lf 113813011087502)) (node (lf 132506990739632) (lf 990873291411587086) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5972959257) (lf 1144013269854748677) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 1144008871808499756) (lf 134702591025301) (lf 134702591025301)) (node (lf 136903762043081) (lf 1022401787338113038) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040507) (lf 6051252713483388846100) (lf 1040507) (lf 1040507))) (node (node (lf 18144022470673) (lf 131950321729620) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570810925) (lf 9371954894725486215220) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 1044959918857977888) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646737) (lf 3318163) (lf 8560118003799113007142) (lf 1646737)) (node (lf 11611234467) (lf 126450682986524) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 131956697071716) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 990873291277369356) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 125353251864604) (lf 14496235600) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 963883575726948382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 1144040757645852756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 693632413309550606) (lf 2056403) (lf 2056403))) (node (node (lf 50029859659795) (lf 13825515598) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819259543) (lf 123156980039726) (lf 12819259543) (lf 12819259543)) (node (lf 16913244364) (lf 1022418280415428628) (lf 16913244364) (lf 16913244364)) (node (lf 1139548161054703804) (lf 91269397528596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 1080987064797626464) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 123157785346106) (lf 69823216705567) (lf 69823216705567)) (node (lf 1071984270166999238) (lf 124805710479398) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3440941) (lf 6936768489915630878746) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 10335420442) (lf 1597573)) (node (lf 125905692598437) (lf 117653515780124) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 13690945612) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915945) (lf 15235252284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 3457393) (lf 118759067680816) (lf 1155085)) (node (lf 103915728511141) (lf 1135039055815114780) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 1080976068271882316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 87970325725196) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 1116987274514333740) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 1080987063388209182) (lf 3959840787) (lf 3959840787)) (node (lf 5973401623) (lf 1144052852273938522) (lf 5973401623) (lf 5973401623)) (node (lf 16980549861) (lf 7305739393590442262542) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 16107044869) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 8523472927) (lf 1044959918186889238) (lf 8523472927) (lf 8523472927)) (node (lf 3260681) (lf 118757188632596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3457357) (lf 8560136014899087638560) (lf 1155205)) (node (lf 1384489) (lf 1008908577555300380) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 139651802185806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 16845946950) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 7969885255928744820796) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 1135002771930857502) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 1026933971449708622) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 107761535320076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 12080685108) (lf 14429659287) (lf 14429659287)) (node (lf 33538661720085) (lf 102266124582956) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603545) (lf 1022405085738827788) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496542763149099064) (lf 5903633724897170210836) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 17044242358287) (lf 1144026464464650316) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 8412643138097551884340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 15234973722) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 990879889018322966) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3178841) (lf 8560118002699601379364) (lf 598057)) (node (lf 12416524453) (lf 927853678659469340) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 15435874394) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 6124958620587021942796) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 98964972404764) (lf 1044942872669454404) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 15033171998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 9372062995410194464846) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974947) (lf 5903633721598635327502) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 12483338298) (lf 12416393367) (lf 12416393367)) (node (lf 134702322458773) (lf 9372026947921477763116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454570696) (lf 1022420479036063758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089211) (lf 7010483405318030360596) (lf 2089211) (lf 2089211))) (node (node (lf 10625473221738958618640) (lf 139646433132551) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 9371972909123995729972) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 6051252716781923729434) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379454317793767374980) (lf 3391845) (lf 8560172046994641551398) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1080981565829988380) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 131956831289446) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 5903633720499123699724) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 139646903238684) (lf 15571058792) (lf 1812111379)) (node (lf 97318524526761) (lf 1117005965339246622) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1144052852273938516) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 1089620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465954128022) (lf 136351119769646) (lf 104465954128022) (lf 104465954128022)) (node (lf 8523620443) (lf 124804502519828) (lf 8523620443) (lf 8523620443)) (node (lf 2089087) (lf 990888684977258516) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1117018059967332359) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 1022421580829409328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178801) (lf 990888685379911706) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 846761397710192666) (lf 155655)) (node (lf 1351717) (lf 1144046255673950320) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1080966172667183162) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1022420481854636088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3408231) (lf 7010609521500759752752) (lf 1812062219)) (node (lf 26941055131685) (lf 139646433181724) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 138554572243056) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7010456379322219577356) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 245767) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 139646433132574) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972369477) (lf 8412724221582542372950) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 87970459942926) (lf 8121131093) (lf 8121131093))) (node (node (lf 102264984453258) (lf 1106010) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279119913) (lf 927837186387722286) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510207007) (lf 1022401787874983958) (lf 6510207007) (lf 6510207007)) (node (lf 140204511707326) (lf 990895282047123476) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1204363) (lf 3195205) (lf 990882088712699936) (lf 1204363)) (node (lf 8412526040113757855876) (lf 136347495153692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 138552156323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803273) (lf 15235268670) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 104465953177656) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 927836086473162782) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8855464088253328293964) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 6936768482219049484300) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840614172431630340) (lf 11677319175) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1144039658134208542) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 9372026976508780085344) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 7305793436785970806798) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478020867438799912972) (lf 16912449541) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 94905178115550791936065562) (lf 123157382692916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510223393) (lf 1022407285701640218) (lf 6510223393) (lf 6510223393)) (node (lf 3260685) (lf 6493947550754970746902) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3211601) (lf 107762877497376) (lf 188423)) (node (lf 3288670245) (lf 13825064988) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 16643981396) (lf 118211393151171) (lf 118211393151171)) (node (lf 109412288176133264657432618) (lf 2056272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3539325) (lf 118759872987196) (lf 113811198713999)) (node (lf 34637770711055) (lf 1144013269854748702) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747535) (lf 9298122896727891165262) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510795824) (lf 127552744914956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 1008905281503756340) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740197) (lf 11543461932) (lf 101716973740197) (lf 101716973740197)) (node (lf 103971162662587912732344344) (lf 120955675107340) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905574121688) (lf 6789095454835348815892) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 4228112411) (lf 1144027563976278094) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504365) (lf 1026919677798547508) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 1022418281220735008) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293463) (lf 96767089967126) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3391835) (lf 108862657576996) (lf 1646727)) (node (lf 8560118009301034123428) (lf 113255738097692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973352521) (lf 125359358771296) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 1089564) (lf 127556503011396) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 16912449566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 131948912263252) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 990874390923231246) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 102263507599418) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 102266258800686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454455960) (lf 1022435872199081998) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065756220) (lf 6493992585651732906004) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805772432) (lf 1135024762902249558) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198964) (lf 9372026952319524274228) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 124805576261668) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 720660608143589402) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3211577) (lf 7231979445490303877146) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1144052852273938439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9371981919621785370682) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 15235219512) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3359083) (lf 7969876242132420296752) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1080989262411497500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 139654889193596) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 990876589812301836) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 139646432690183) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 1080981565829988382) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308436063486623812) (lf 9372081014206750490710) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 6789149494732342476814) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 15301640197) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1144009971320127534) (lf 12416622761) (lf 12416622761)) (node (lf 6107619359) (lf 1022418280549646358) (lf 6107619359) (lf 6107619359)) (node (lf 3416479) (lf 104463537258516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3342661) (lf 792721500716531744) (lf 1597587)) (node (lf 10847144904496058220550) (lf 11677319196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 13825163342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 1044959921273897028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3408249) (lf 14765457464) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1144008871808172062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9371981929517390020684) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 95666437832750) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824099) (lf 1144050653250650142) (lf 12550824099) (lf 12550824099)) (node (lf 118761685926038) (lf 9372026979807314968678) (lf 118761685926038) (lf 118761685926038)) (node (lf 2039929) (lf 7969885230639977381902) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 17046683653) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 138550545711156) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101296800) (lf 1130507970409906202) (lf 15101296800) (lf 15101296800)) (node (lf 3260687) (lf 990876590483390486) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3342673) (lf 127554087092256) (lf 1237127)) (node (lf 7046832169) (lf 15033171996) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 123159664394326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 16846094424) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 12751339582) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 1080966172666970142) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 1080977167783510094) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587504) (lf 6493920524759159963662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410069) (lf 1080962875541815348) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 136350985551916) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 16845471756) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904768684216) (lf 990876590349172756) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 4228112399) (lf 123154228576340) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860077) (lf 9150548929844295155764) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 124805307826208) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375389) (lf 990895282181341206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646725) (lf 3539291) (lf 6789194543922755797030) (lf 1646725)) (node (lf 3959775267) (lf 1144027563506122780) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 138553498501216) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 7010429357724455305228) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 8926167068) (lf 14765572166) (lf 11879456911)) (node (lf 62125695688749) (lf 1008918473160097822) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1144039658134208596) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 6493947546356924235790) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 1144016568860000314) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308711) (lf 11677630510) (lf 12819308711) (lf 12819308711)) (node (lf 15034196172) (lf 1022401787740766228) (lf 15034196172) (lf 15034196172)) (node (lf 139104664395965) (lf 90169885884436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123156108083344) (lf 139646903238746) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 12482936890) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 16845668388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 90170288537626) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 990899680496353306) (lf 1138821)) (node (lf 125905692565667) (lf 112155286552604) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 9372080998813587701818) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 124807186874428) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3285391) (lf 8560181059691454447664) (lf 11476885643)) (node (lf 103915728511147) (lf 1117019159478976540) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 7010483400919983849484) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 94563637493765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 126450683035678) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1144040757645852762) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 792711605111881742) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 15435874309) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 8523538511) (lf 124804636737558) (lf 8523538511) (lf 8523538511)) (node (lf 3178761) (lf 120956211822612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3342663) (lf 101165807632416) (lf 172037)) (node (lf 15503515811) (lf 1080962874132037660) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 124807857963078) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3187075) (lf 104466221613116) (lf 918828891648401540)) (node (lf 1433647) (lf 95663551791134) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9372081008709192351820) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 990896381021896716) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 1144009971790233646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 98967589650476) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 118756785979406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636831121423) (lf 112159112200268) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276699) (lf 9371864822732938641460) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 124809334964250) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 6936696430122569564182) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3490133) (lf 990888686051000356) (lf 335889)) (node (lf 12416524455) (lf 16643981340) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 5460875833932270125068) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 95666437472284) (lf 891820483728162884) (lf 1140973581)) (node (lf 131403519221903) (lf 688158) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 9371954909019137376334) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 8559955861018387841038) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 1144013270325116980) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 1080958476085837868) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043033) (lf 1130488178395004942) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 6493974571253223391252) (lf 1007707) (lf 1007707))) (node (node (lf 53328528793629) (lf 136348368306260) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810909) (lf 8486529193584326639668) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474179749) (lf 15235022880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 10066984982) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384601) (lf 3342687) (lf 101166210285606) (lf 1384601)) (node (lf 12550774955) (lf 136347495596060) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 136354743648356) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8559955859918876213260) (lf 8389501005) (lf 8389501005))) (node (node (lf 792721505079378060) (lf 126452763508764) (lf 1802320) (lf 792721505079378060)) (node (lf 91882494582086001678942224) (lf 1008919572671741982) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 1117024657037197396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 7969687072256372719630) (lf 2056371) (lf 2056371))) (node (node (lf 50029859659787) (lf 13825064967) (lf 50029859659787) (lf 50029859659787)) (node (lf 12013854871) (lf 125356003328046) (lf 12013854871) (lf 12013854871)) (node (lf 138553499295948) (lf 1022420479438716948) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 6936768486617095995412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2885984291) (lf 1144037459715145824) (lf 2885984291) (lf 2885984291)) (node (lf 69823216607263) (lf 125356808634426) (lf 69823216607263) (lf 69823216607263)) (node (lf 1071984270166999206) (lf 1022435873809694758) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457325) (lf 7231916395095520575514) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 990910675612794906) (lf 1138823)) (node (lf 125906229502117) (lf 6040043548) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 123158993305676) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803301) (lf 16845865020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3482023) (lf 1044956071641022512) (lf 42333143965709)) (node (lf 97318390243469) (lf 1144046255204073500) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 1144026463994593356) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 6493992581253686394892) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190542357) (lf 1144008872278605868) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289668610479358230546) (lf 1144037459110920222) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 48934106488855) (lf 8486529217773582450784) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 10477894764999764770828) (lf 16107217008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 32439015923739) (lf 112162266251316) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932064948254) (lf 15234940950) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3293449) (lf 1044956069761974292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3490125) (lf 103364830920736) (lf 1220741)) (node (lf 2751782949) (lf 1080966172666970140) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 737364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 124809065988176) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 990900782289698876) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 12080021534) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1080977167783460942) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 108861046964236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 918833288956182580) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 9371783753541599313964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 6789077440436839301140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870935) (lf 113258623828046) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 8855364995867386429492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 16845586458) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 8560009908611962896406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 101166076067876) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 112155823800348) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 16107044954) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 6493893502061884063756) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 98959536390151) (lf 13153992772) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 15301640222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 9372081009808703979598) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 6124994650483552600078) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 12482723847) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 9372062976718496792620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 1130507969604599822) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 720657309608706068) (lf 2056379) (lf 2056379))) (node (node (lf 87046200935750735069642768) (lf 1008923973335646294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021037) (lf 8855473082258443518004) (lf 139100906021037) (lf 139100906021037)) (node (lf 8707908163813707907236) (lf 1022420480512458788) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326241) (lf 6493974574551758274586) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138699) (lf 3424613) (lf 11140726822) (lf 1138699)) (node (lf 11745452171) (lf 1144031961552699420) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 136354877866086) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 6493929530858903093260) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 139646432673799) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526737) (lf 1144027563506122782) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 1008923970718351446) (lf 6107619411) (lf 6107619411)) (node (lf 1126034062429536434) (lf 6936696425724523053070) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 102264984453258) (lf 688135) (lf 102264984453258) (lf 102264984453258)) (node (lf 101167016493206) (lf 138550143057966) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510305311) (lf 124809334915092) (lf 6510305311) (lf 6510305311)) (node (lf 14093884496544902529086) (lf 96766955749396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 1080990363332509798) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 138550948364346) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 124806381568048) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 96767358402586) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548871) (lf 3506485) (lf 990895282449776666) (lf 548871)) (node (lf 55528894275619) (lf 1144046255204073479) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 101161714188344) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3424615) (lf 990895283926171696) (lf 9597722763)) (node (lf 24741897609229) (lf 1080987063388209180) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 139654083887216) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 7231817308207136849932) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1105950) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 117653784674334) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369429) (lf 9371954913417183887446) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131061) (lf 6936714440123032567822) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 15033171973) (lf 102264984453258) (lf 102264984453258)) (node (lf 1405154423310975000) (lf 927837186790375470) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523620383) (lf 1130488178931875862) (lf 8523620383) (lf 8523620383)) (node (lf 3162371) (lf 8560136008302017871892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3227973) (lf 90170691190816) (lf 1335435)) (node (lf 1368103) (lf 139646432690204) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 139651667968076) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803241) (lf 16845881406) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017453136398098436) (lf 3506547) (lf 107764488110136) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 94563637493790) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 9150611993433217990732) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 7231916387398939181068) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 11678048302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 1117019159478976542) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 9372081019704308629600) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 882783597659455502) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022454295) (lf 16912523388) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 125356405981236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 1022418280818081818) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 6936669408524805292054) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3244369) (lf 10738073632) (lf 319495)) (node (lf 3825541157) (lf 688156) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 16912449620) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 124809335472216) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 3359103) (lf 14765490236) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 12482723870) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465167) (lf 9371909873022863589454) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074417) (lf 5682263785514463297550) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048106303450790821912) (lf 124809334849548) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905574121656) (lf 6936669407425293664276) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 34636696838159) (lf 1144027563506122759) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504349) (lf 1080962874132299828) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280644) (lf 1022420480244023328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 101165136543766) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3440987) (lf 11006509092) (lf 1187973)) (node (lf 3154485291) (lf 1008919572671741980) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 126458870415456) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 6051198665889813790732) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 1105948) (lf 1044943972181082182) (lf 5436219409)) (node (lf 1450033) (lf 17046683678) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 139646433181780) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 82472901722126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1008908580038639674) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 8855274920576303972398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388194831515674) (lf 124809334865934) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 6936714443421567451156) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 123156108083344) (lf 1144031961552699399) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 9372080995515052818484) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 8560009910810986151962) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3227961) (lf 855768596964950042) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1144052852877934716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 9298239979323086733370) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 16845832248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3391851) (lf 990899681972748336) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1117018059967332380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8412643151291691417676) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 84671790792716) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 783720902088310828) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 1144031961552699422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486623764) (lf 1144037459110920282) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564565) (lf 7305658328797149446158) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 15301910628) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 9371909855430677545006) (lf 12416622745) (lf 12416622745)) (node (lf 8523571279) (lf 1130507970141470742) (lf 8523571279) (lf 8523571279)) (node (lf 3449251) (lf 8560172037099036901396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3162439) (lf 990888685782564896) (lf 1597603)) (node (lf 10847144907794660253702) (lf 12080021532) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 123159127523406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 1044942873944719428) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3424633) (lf 127555697705016) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 810743593928343582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 9150666036628746534988) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 7010609501709550452748) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966248267908) (lf 1008901982968873006) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824083) (lf 1144052852273938462) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 9372081023002843512934) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440295513) (lf 8560181040999756775438) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18144022421519) (lf 17046741118) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648939) (lf 139650057355316) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101264032) (lf 124804905173018) (lf 15101264032) (lf 15101264032)) (node (lf 3293455) (lf 8559982887014198624278) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3375445) (lf 91270471270436) (lf 1368199)) (node (lf 7046897705) (lf 15301640220) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 125358687682646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1859804) (lf 1941675) (lf 1941675))) (node (node (lf 927837190414786694) (lf 1105925) (lf 118760007204926) (lf 927837190414786694)) (node (lf 131403519221927) (lf 1144016568389681182) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 1135020364117262414) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990128) (lf 6936642382528994508814) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5972893717) (lf 1116991672560844852) (lf 5972893717) (lf 5972893717)) (node (lf 134702859493557) (lf 138550008840236) (lf 134702859493557) (lf 134702859493557)) (node (lf 136904298930391) (lf 1022398488803180558) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 8559982885914686996500) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 125353251864660) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 1080962874132348980) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 1022435873407041568) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440925) (lf 103364159832086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1253521) (lf 3162463) (lf 8560081975002093977638) (lf 1253521)) (node (lf 3959775243) (lf 6040485916) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 139653010145376) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 7231790286609372577804) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 5637373959) (lf 127556637229126) (lf 10805715085)) (node (lf 62125695688745) (lf 1144026463994478622) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 1080990361923141716) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 6936669404126758780942) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 13690830853) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819308695) (lf 117659421818926) (lf 12819308695) (lf 12819308695)) (node (lf 16913268957) (lf 1022405086275698708) (lf 16913268957) (lf 16913268957)) (node (lf 139104127525053) (lf 6494001592850987663380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 139646433181703) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 117660227125306) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777063) (lf 1022413883576811558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 7010510430214329516058) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 107762474844186) (lf 1204357)) (node (lf 125906229436579) (lf 113254932398108) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 113263388508236) (lf 55531042021443) (lf 55531042021443)) (node (lf 136905372803303) (lf 124809335242812) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3408241) (lf 108863462883376) (lf 13624369291)) (node (lf 97318390292621) (lf 1144040757645852700) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9371909871923351961676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 720652911562194956) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 1008900883457245228) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 131948912263198) (lf 3959857203) (lf 3959857203)) (node (lf 5973401671) (lf 1144046255204073562) (lf 5973401671) (lf 5973401671)) (node (lf 16712114405) (lf 96766553096206) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477269) (lf 15436128358) (lf 33537319477269) (lf 33537319477269)) (node (lf 136901614280857) (lf 102266661453876) (lf 136901614280857) (lf 136901614280857)) (node (lf 5839118367) (lf 1022435872735952918) (lf 5839118367) (lf 5839118367)) (node (lf 3211529) (lf 1044916484390387732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3375437) (lf 846764696245076000) (lf 303109)) (node (lf 15503581351) (lf 1144013269854748700) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 136353267253326) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 1022435875957178438) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 3219847) (lf 990899682778054716) (lf 43433863667727)) (node (lf 26941189349415) (lf 1080959575597105182) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 963883575726997582) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9372026984762097385646) (lf 104463000387596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777031044682629126) (lf 837768490630152197) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538930286613) (lf 8855247897879028072492) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 1022399588180606988) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164280) (lf 14765113358) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214846479) (lf 1026932874152804428) (lf 2214846479) (lf 2214846479)) (node (lf 105015911211163) (lf 927840484922605620) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 138003474497562) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 7010483406417541988374) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3539285) (lf 8560081973902582349860) (lf 598033)) (node (lf 15637749927) (lf 16912449564) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 15033172058) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 5682236762817187397644) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 95666571690012) (lf 8560181070686570725444) (lf 2214731791)) (node (lf 105015105872015) (lf 14362001438) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855776895118) (lf 9371981930616901648462) (lf 130855776895118) (lf 130855776895118)) (node (lf 958547) (lf 81373390077966) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 1144013269854748679) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460773) (lf 1144008871808548908) (lf 134702859460773) (lf 134702859460773)) (node (lf 136904298930377) (lf 1022405085873045518) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007675) (lf 6789122476433113088020) (lf 1007675) (lf 1007675))) (node (node (lf 53328528777241) (lf 136347495596039) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570745373) (lf 8855464075059188760628) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705543946405) (lf 16845635616) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 14765178902) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646745) (lf 3514795) (lf 103365233573926) (lf 1646745)) (node (lf 11611234443) (lf 139646433132572) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 138553766936676) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 81373255860236) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 131950321729564) (lf 15570108496) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1026933971449659422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1144046255204073556) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 990876589946519566) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 13825531982) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819161239) (lf 126455514972206) (lf 12819161239) (lf 12819161239)) (node (lf 6510305367) (lf 1022424877485293588) (lf 6510305367) (lf 6510305367)) (node (lf 1139548160517701820) (lf 7010555462912068419604) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3422855203) (lf 1035953267681312868) (lf 3422855203) (lf 3422855203)) (node (lf 12819325103) (lf 126456320278586) (lf 12819325103) (lf 12819325103)) (node (lf 1071983720075411622) (lf 1044959919260631078) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522861) (lf 792718202181648410) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 118757591285786) (lf 1204359)) (node (lf 6641602578041397330052) (lf 123151745007644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 125358016593996) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 104460249071678) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 3359091) (lf 14765391920) (lf 42334217805837)) (node (lf 130304007577765) (lf 1144050653250650140) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 8412724216084984234060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 6936714439023520940044) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801187861) (lf 1144008872412823596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 1035953265466703902) (lf 1482931) (lf 1482931)) (node (lf 5839052823) (lf 8855464099248444571744) (lf 5839052823) (lf 5839052823)) (node (lf 16443547829) (lf 990895281644470286) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478020867438799962132) (lf 16107044871) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665770) (lf 113261777895476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 16845553686) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 14765162516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3539277) (lf 990896382364074016) (lf 1351813)) (node (lf 3288670247) (lf 1116994970222805020) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 15033172052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 15235514448) (lf 811083) (lf 811083))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 108864268189756) (lf 81605370723245044590043142)) (node (lf 34637904994319) (lf 927840484519739422) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139655) (lf 1144027563506171982) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454063665) (lf 9395896332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 98961684070405) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1022418279878557708) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238713) (lf 82473304375316) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080595991) (lf 963883579015348302) (lf 2080595991) (lf 2080595991)) (node (lf 9224218816401005428890) (lf 9371873829932193398836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1022407286104293408) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 87970996813846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3227993) (lf 7010609514903689986084) (lf 1187975)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 16643981402) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 7010402336126691033100) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 102258473926661) (lf 8560262135479863541828) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 15435874334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 117653784674388) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454570648) (lf 1022425976594284558) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 990879888884105236) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 1026938371845161046) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 9150620987438333214772) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 1130506871569350692) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178789) (lf 6789122479731647971354) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3457381) (lf 127554489745446) (lf 1006739467)) (node (lf 12550758563) (lf 123151745499164) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 138553901154406) (lf 5302214667) (lf 5302214667)) (node (lf 16175177933) (lf 82472767504396) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 102263507337246) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 117653516222494) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 1080981565830021206) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 7010483402019495477262) (lf 2007157) (lf 2007157))) (node (node (lf 10403070090) (lf 1106004) (lf 10403070090) (lf 10403070090)) (node (lf 104465954029718) (lf 139649654702126) (lf 104465954029718) (lf 104465954029718)) (node (lf 8523620439) (lf 1044959918052671508) (lf 8523620439) (lf 8523620439)) (node (lf 17114808558) (lf 6936804515414115024916) (lf 17114808558) (lf 17114808558))) (node (node (lf 12013838499) (lf 1144040758115811430) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 139650460008506) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642343) (lf 1022435874480783408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 6936804518712649908250) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 8560136011600552755226) (lf 155659)) (node (lf 55528894308389) (lf 1144050653720461432) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1008908577555562554) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 124806918438968) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403029131) (lf 3457383) (lf 103365904662576) (lf 10403029131)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 138555109113976) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 7305604284502109274124) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 123154362794014) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 1008923970718318622) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 9371981935014948159574) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 7305649321597894688782) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 15033475168) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 9371873826633658515502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107619407) (lf 1022405086409916438) (lf 6107619407) (lf 6107619407)) (node (lf 3260675) (lf 103364025614356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3260741) (lf 91270202834976) (lf 1597579)) (node (lf 56628003282983) (lf 11543085084) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840344261) (lf 13825114190) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 124807723745348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112709673787531) (lf 3252619) (lf 12348686392) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 94564040146974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 8855473095452583051340) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 792710505600253964) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572884127876) (lf 918829990421299246) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 1144040757645852702) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 9150621013826612281444) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 8560172033800502018062) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022454287) (lf 16912449543) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559987) (lf 131953475846196) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890961569) (lf 1022420479841370138) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3260753) (lf 118757993938976) (lf 581639)) (node (lf 7046766629) (lf 14362001436) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 17046683732) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3383707) (lf 127555966140476) (lf 783705509597364358)) (node (lf 97318524510351) (lf 102260219002910) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302181903) (lf 1008919572671840334) (lf 5302181903) (lf 5302181903)) (node (lf 132507124990184) (lf 5903624714399380570126) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995749) (lf 125355869110316) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297584074776) (lf 1044959917515800588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905573990584) (lf 7010456383720266088468) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2080563215) (lf 117656670355540) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 1116991671688134708) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 1022424878290599968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 7305757412386998288406) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3473755) (lf 14765293604) (lf 1253509)) (node (lf 3959791659) (lf 1026933971449659420) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 131956428636256) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 6493920523659648335884) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 112159112134684) (lf 13288210502) (lf 9731956877)) (node (lf 26941189365801) (lf 927853678659469342) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 1035953265466703956) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1026922976333217797) (lf 14564139161) (lf 14564139161)) (node (lf 12819308723) (lf 112161863598126) (lf 12819308723) (lf 12819308723)) (node (lf 139103322218701) (lf 15234875406) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 7231862348601457147924) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15033704600) (lf 123154362794074) (lf 15033704600) (lf 15033704600)) (node (lf 1135011022429913260) (lf 112162668904506) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 87971265249306) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 990896381961420826) (lf 548899)) (node (lf 88255274414894044227608580) (lf 95660598870044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 9372026955618059157562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205353373736) (lf 1022424880169648188) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3457387) (lf 8560172052492199690288) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1144039658134208540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 8855365009061525962828) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 6493974566855176880140) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 11543085061) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 123151745499166) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308434414017740820) (lf 1080989262411497562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564533) (lf 747675608838094862) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025429) (lf 15301640199) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 1026916379263713326) (lf 16711622837) (lf 16711622837)) (node (lf 6107553823) (lf 1022424877619511318) (lf 6107553823) (lf 6107553823)) (node (lf 3514795) (lf 107762072190996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 96767761055776) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 98961684070428) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878448541828) (lf 125358150811726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579047833768) (lf 15235317828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3449251) (lf 7231979464182001549372) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 11677319198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 9372026965513663807564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718415) (lf 990895281510252556) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256524826167014998022) (lf 1080959577006932014) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 118761685827734) (lf 9372081028500401651824) (lf 118761685827734) (lf 118761685827734)) (node (lf 66528440164409) (lf 108861181181966) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 34636831121431) (lf 17046683655) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 7600977391653600460852) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844512) (lf 137999044706330) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326223) (lf 84672461881366) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3424597) (lf 7231916400593078714404) (lf 1630343)) (node (lf 11342766245) (lf 15435874332) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 131955757547606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 2056412) (lf 1958115) (lf 1958115))) (node (node (lf 927837190347636870) (lf 2013495303) (lf 14765506622) (lf 927837190347636870)) (node (lf 105015240155279) (lf 13690830878) (lf 105015240155279) (lf 105015240155279)) (node (lf 130855776895174) (lf 1144027563506221134) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124957360) (lf 7010429358823966933006) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3825475609) (lf 1116991671687872519) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 1022399588314824718) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 84672327663636) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470681) (lf 126452763508820) (lf 18144022470681) (lf 18144022470681)) (node (lf 33538661785629) (lf 1144013269855060020) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644037) (lf 124809335013408) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490077) (lf 104463671476246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384593) (lf 3277151) (lf 96768163708966) (lf 1384593)) (node (lf 11745468587) (lf 125351037141020) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 126459138850916) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 666609716033650700) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 123154228576284) (lf 1044953867785797712) (lf 11879456909)) (node (lf 62125695688721) (lf 113255335444510) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553310987325458780586000) (lf 1117019159478976596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7010456380421731205134) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 13691297868) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416508055) (lf 11677679662) (lf 12416508055) (lf 12416508055)) (node (lf 138553499295948) (lf 1022407285298987028) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 7010510426915794632724) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1026943869269082208) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 12482986042) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 91266109538342) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 91269800181786) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 108861986488346) (lf 1335429)) (node (lf 99517413531813) (lf 5637390364) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 13690896460) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 1044959920737026108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 11811815472) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1117024657037197340) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 1035940071327088716) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 990879888347234316) (lf 8523735143) (lf 8523735143))) (node (node (lf 29139004465171) (lf 1026915281966759980) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840803) (lf 139646433181726) (lf 3959840803) (lf 3959840803)) (node (lf 7986683991) (lf 1144050653250650202) (lf 7986683991) (lf 7986683991)) (node (lf 16712114357) (lf 6936804512115580141582) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 15435874311) (lf 33537319477261) (lf 33537319477261)) (node (lf 1116994424494424216) (lf 8855274923874838855732) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523538463) (lf 124809334931478) (lf 8523538463) (lf 8523538463)) (node (lf 3227913) (lf 9932767252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3440973) (lf 990895282852429856) (lf 565253)) (node (lf 8486285992611741450374) (lf 12482723868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 138552290541646) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 15235334214) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 107764756545596) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 1116988373152940062) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 113255738146894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8560172032700990390284) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 12080021509) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 9371756731943835041836) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1022401787203895308) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 127552879132686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228128799) (lf 1117004866700378188) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150620029098) (lf 927840485325258804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1044959918455324698) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 720658409120333846) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3424599) (lf 96768029491236) (lf 598041)) (node (lf 11879653541) (lf 17046683676) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 15301640282) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 98959536390149) (lf 972885277557784644) (lf 3288473615)) (node (lf 131403384938639) (lf 737310) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855776862350) (lf 9372026966613175435342) (lf 130855776862350) (lf 130855776862350)) (node (lf 958515) (lf 5682272792713718054926) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 12482723845) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460757) (lf 9371954890327439704108) (lf 134702859460757) (lf 134702859460757)) (node (lf 136904298930329) (lf 1022413881966198798) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072827) (lf 6936696429023057936404) (lf 2072827) (lf 2072827))) (node (node (lf 53328528777233) (lf 139646903238740) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399665325) (lf 9150611980239078457396) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 1022413883442593828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 127553416003606) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646761) (lf 3375461) (lf 104464745218086) (lf 1646761)) (node (lf 11745452195) (lf 117653784674332) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 139653278580836) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 5682272791614206427148) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 136348368306204) (lf 14765719640) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 1080977167783411742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 84671925010446) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 688133) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465954128038) (lf 131953073193006) (lf 104465954128038) (lf 104465954128038)) (node (lf 6510305359) (lf 81370504888340) (lf 6510305359) (lf 6510305359)) (node (lf 9335178535360133824700) (lf 792714903646765076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422871587) (lf 1117018060839911524) (lf 3422871587) (lf 3422871587)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 15235072038) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 7969786158045244817434) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 14765211674) (lf 1335431)) (node (lf 8412490009117514285188) (lf 126450682544156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 131955086458956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 124807321092158) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 127555160834096) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 1144052852273938460) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 9371954907919625748556) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449731119) (lf 7010510422517748121612) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 810743599364210734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 1080989262411497502) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 9371972933313251541088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 103363622961166) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020867438799962124) (lf 16643981317) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665754) (lf 12080283700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288977) (lf 1022405086678351898) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 127553281785876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3457359) (lf 104464342564896) (lf 1613957)) (node (lf 3825541159) (lf 1144016568389681180) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 15301640276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 127558583386192) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3473789) (lf 12617121852) (lf 96216999387275)) (node (lf 61027123601455) (lf 98962086723614) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465223) (lf 8265105228598277226574) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992464) (lf 118756651761676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 98964972666932) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 11543412780) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 1022420478901846028) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641107641) (lf 5903651739295679725588) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696870927) (lf 1008919575289135182) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227823600260169882) (lf 963869282075836468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930430971941) (lf 1022408385615937568) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227927) (lf 7231916392896497319958) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3277145) (lf 103365099356196) (lf 1253511)) (node (lf 15637815465) (lf 1144026463994478620) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 16912449626) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 78074720927756) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 102263507337244) (lf 118760409858116) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 16107044894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 1008923970718318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 7010438366023221690382) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 918836583665713157) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962432152) (lf 78071970005006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756268) (lf 8560009907512451268628) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10625756950164884619280) (lf 1035945571099918422) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916332548268) (lf 9150666023434607001652) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 6936696432321592819738) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3506533) (lf 8560118009296671146032) (lf 1812045835)) (node (lf 12550758539) (lf 126450683035676) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 139653412798566) (lf 6107521091) (lf 6107521091)) (node (lf 16175177901) (lf 5903651734897633214476) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 245765) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 6040485918) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1135024762163773526) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 720654011073822734) (lf 8389599349) (lf 8389599349))) (node (node (lf 12483518610) (lf 737285) (lf 12483518610) (lf 12483518610)) (node (lf 104465551376534) (lf 918829987535618094) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510272543) (lf 15234924564) (lf 6510272543) (lf 6510272543)) (node (lf 140204511707326) (lf 101165002326036) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 11476983971) (lf 1144040757645852679) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 927843783860142138) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 15235153968) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309875) (lf 990893083426488346) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p30010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47d642c87bb91661eea8f0c55700f1472e0b191ca937b194432d8049009e134c8f0874123ea47dc4de489f9176227c37251f79c8638e42608d68937b1bc4025804f0a5a26f4725851b1c7147d60258d9ca3e747cc59c83c7166547ce1e583d1172947c61c98078941b28343df51efa3d604848f6c85b0f6722d43d951eb88be15228f4c9e90f2907863eb81e0a3cf1fec43887aca3c3013402586f306f5477e07b8130a2b7456c2ba85770af233128add15b19a6161c682515b8b12163465f4cfb998e164c67d4c4b98da31542c48c4a93c719444f186cc8f3f456c3cf51dd809601341bf48a1915e22843724ddd914e217267fc7d3199b22cc3d24a0d914e1f5a4f1d1cf072a27d437389e30e8e0e4c31286e70e8e0e3c50689a900f128362de875b060a088c5fd875b07c22d345d583c3041237724f1d1df13ea473c312875913c6283468c865b0ca2155c2a680791a1603ac26a858719b5278e8e7862513ea196c32891dd0aae15344f14cc3908627a645a879e93c727a42c4858d13c6330c03c80eb09a927a64f48cff00f2164c07584d5199947768f28c6aa3a305948e5c0f100f13326025804d06f50e5632883951983186c36349f58ca2270631186c6872b0e5470d89c10eb62fca4e0cc75079a29321cac6e7072a1d1430a86230c4a1d1c8e5865123ba478436689c10a9a477a4e0d1d10cb619446608079227601244fa89dd1c72134c21b89c09983390c32d865101d635a426a84c5198233228f2c59d23bd478e3cf88b50f79478637383950e8e155c8efc56d1c9d47768e5875918ed33062c4858d1981476e02d820d1a631f7c3ca4395872a1944366479980b61e6442f4395a396473c8e88d3118ea0f041ca51d980b613cc8e9d1d30f2d475e42e91d3914e21121cac7410c2a188c13085f70e9a264463791d3118e22dc3b187650e1647341ca91d5860a01e28e9c75918ee1c9434b8c570de222042f284330b1214a462651d19c86196c01f8039096638c46a584951369473e32886c68fc3229c3f051cb8dde19443ad86e70c36472c36485d905320f820c0c16700f105fe0c0802302fd473663a8675168d472e37787170c361d141a485d8a3930dfc1bb810902b204f28e3c81d104221aa8e2c7590d521dfa42bc8af10ad449e3aa816f224d2316410881c910f226c443477b918a204c3a8877b0dba0e728e1d11d116d470603b8310a37f08d416e51bd81d603228ddc4370bc946e612e8396a36f027420e849ca36b120c25751b388e201e23e3c7d311661f1a8d8c7d9235f1e6402d51ad8fae2036453880c902321c440851ab8bde18b28d4c67d0d8d469e447864291731a8c3be478b8f1622e28d2d1910cc10fe63ad83f90d621e0a430c8c710c1441e038807503c9157622381e88ab31d6c883430d8ab201d42ae4309861a01bc18451a38eb60fdc3c151a18d4a19828cfc48b091200ba8cec7510ebe45d48cc519b888e133a8ccc7510e4a1a5c3bd51978b6e1aac22385f4a32b120c8a347698ce61c243b4519384aa093c2ec488b8b6e16ec11b47918f22222c32148698c8622dc463888a8f1f1e3c43448639176218a8c8c487090a00ba8c7c02b02f9103604a840d022200ba8c6c3db0d120aa28c5c2c9061d46262fc85e6a30f16e42dd802ea30b22fc41cc89b1071460e2b386870ee94606360917f917222ec44a51478d16451a8bec69122f71d443bd51798b6a1c6434085d8a2ef09e416f5175a2ce2312442c8af110922364468642a2e703bc18751718c86219c44d888ea2df126c8b6c861118e20d28b5c167072d45a64309167918e22da3fbc89b0fed459606780cd004601b409e51638712016c407879991261e628b0c3290df604341bc515f8806112a166c04d0bda0b3411b4365807a093c0fc822086b70d6c3768364a2bb03c40f640ad80720a7c05641dd829203e408f81dd0f66456e45a87d4a2b3036c0ec4105820e041437d5157863e0eda8aac6a7016602b433e808b04f619828a9c31d06f1454601d87170259453e01d815f00f145360fc821ea297013c204848308914526128824f0551451e3ad82730cc1451635584830cc144f6137913ca28701341298078824b040c09251418206057c092513f82c6078a89ec6ad05b944ee027846d00f144e682586bd208944de14f8310a26b0a94895513382060d3c0925131a25602bc34582a8a25f0eac0bd512d81da078a895c03901591f7e45a87de872b0e5430d8ba4a253058c0f5482d916620b23b3c791116e1d9a893c3a30dc61592892c0ef015d1e3610483cf0f19448e3ab86810e321dc2319c6330ece22dc3c88813113a0e7431f86e48c6718cc31b86e5073a205e45088af102d4486080812a8f1b1074386809d0b62172443d878d0fe220dc14786410939447e036855aa23b231c409428f8cee0a3a882c5b10e1e19c4882511b863e0d8a88cc86109f210743c8884d0a15445e2da85d6a22b1efc45387a8a2271d441f8816b0792099c1d0511188de1d0a887c3250df54436385867507a21d82885c75b064a0eda40ac8bb10290a3e04e828ea2130c541ce5107864a09e41db510584121722881c7a511662102880c6431192223645d888ca1ff100c2348715085943f63a98175074143ee46388c483d316dc35682350be9079e0f3806d03d118a603680730621189e31380770c51) (ReplayFast.packedGroup 6 0x224c3d147ab91261eaa418c893108d20be4498830904b229c41247e9914e1fa23dfc8a70f7d1ed645387b49043229c41748079042201a3fac8210fe91f4641087d090a721d4429483b90ea20ea3e7c8750f9d222644d91a690f7226c44c4873915e22b2401c8af1005213e457884e90e322bc43d481f903e21ca415c81f1055212e40f884a9067207c419431b90e20c6a436c87111111fee43887fa8fdb21c43f647e390e21f8a3cdc8b50f35208e45a88228f9322d43e4478591661e123ffc8b310d91f9645987e48dcb229437247fd91461b923cec89d0dc9190e448864286371ffc18d479b8ffa0c6a02dc79d00b51e563cd805a8f271e5402d47878f26016a008c78700211e263c48010a4831074337870d093a026415782030b91462634785b323110e763aa839c874b1d541d2439f8eaa0e7a1d1c75507451d7e3a7875e8ecb1d3c3b245658ea615922e3c5b10b8d17262d885c88f1b19dc3c65231809248c2910c5b924411dfe3ac877ea37b01248de49f58b6e27d291fc67d2161480e33e9202872b1d5c1ca48b98eb222e2166c251059902b607780aca32716d48c9515f809e457a8c6c2732319460e3ab9182a2af1d6c8ab514d849e45328a0c03b2281049601d8124846f013411b444d809e1132228c04f08a1112e027844a8893013c224444f809e113a3c0c7590f011df63ac877c8f071d643c1421f807a087a1dfc75b077d1dce3ab8772816300e405840af807202ba100c5bb0401103e2dc840e825700ec09541278076049a065c0490195033e02480ce8beb16dc2fa51218076448209ec04b0279033602480cc818f012406340c980920322059c039016504a601d8128825b00ec09645d98b6a17622eec5b50bb917ce2db85f28be316dc2f8421d807a0872111c03d0445088601e8220885700fc2154429807e10a2217c03f085d10b601f842c886300fc21843b78eb60eda1dcc75b07710eee3ad83ba877b1d6c1de510d8e9e44322edc5b50bb5177e2da85de8eef1d5c3bb47758eae1dd23b8c7570ee11dbe3ab876ea4571d3c91549e38cf2278a445c04d111543fe01f90fe8f0b1e140084091818e023c0488660a0fb41f435e907aa47b427c84c8731210148ee22685b908161bea91cce791e7206347d0427f8cb209fc13e86fb246f13f427f802e9027053401b8812a46b1a5c2f352338dd21d0a918c091019148be13c83f505bd48b638a861b0e850a2e3388209051548ae3a987511a313e267c49229809e14ba90ac5bb0cb2088415550779e420aec83b5111872648522ebc7152222175a913cffb03123aa2912c6eb0e8d3e26297852b0816112a759ceb31f12064c81e522382ca07b2910c46b08de103a8f0c55523c13a2e0c381931d15487e0ad81590e8d48762a9852ca437155c2d652198d4a485e24184d4a42b0e4403c52138c4a0e443a252118aaa16b2907cee71cae063476351d3803600740be481d903a20848e947678e9e1d9a906d0fb10ed3f7e336870704d20fbc7ef5061841241827efc69d0e9e3f7a905c14b22c5482637585230e8d481e383866d0ec31d3c3b051ff8b6e47fa3f9c89b0fe5481682f8f87066e4282901c039007e12e2900c18d1b3d1d8e3a78762a21309a488451ff8c2a27d2149c2930cc147f630a91f78d421b1a8f9cf6123df3a640c68fe6a2cf42bc4d650b18d4a1b32857c9010b2226027efc7610ef7459c3bd4e919d2242c241fc89b107d3a462e090ae9d03223c748818d1fbd223e0c381931d01204e28391ee8ecf1d9c40944938a421bea247c66f0e1e16c43aa8269062a0e744098819118e226c43b888f0b8a190c249848f1a8147a62d3915ca3a7232c8cc51cf8516449643d88af0fe138e638b8e389c9719543664817902e1b9271cc03b007a0c741c783609c6308246ed4e25a3d2016a706c2c7059e0efa6f5c05b23d202926cec6a50d8d36060328069060d1dfe351877e93eb1a842f949e38b6a1c5430d85d690fb226c43e4395872a00e401f865b096600e401f896f1c8638c424a8d4a937b1d643ad82cf07f9217634b85e48f2f229c3cb805a8fb7212c0ed881f0fb51e96278874da3a6016a2a4caaf07de2b121cad1250dce27d48e786250ca21b341ca89e3137a47e430a85f70b7a1d3437986b71c8637542a487410f4a01e42a9815b02c236047258e3908ae47c40198d9d008638340a78e4301c619443668e2505020bf442e81ef23e637ac12283371a63016c698820aa3e71bcc1b2837aa3e31c1c33685b106c20d7c10183c10b8e1d848f2c87b115e22f2712c75b1c49392e379875b0dce1134016885d05fa087c1b08e2587c247cc70d485d8de608dc1bd47a59c1a053c72180e301de03ac1808d4b1ad201f4020885d01721e9445987d323ca077a42ec7590eb606cc1fe8e248a93390c37391f91baa038c39587471c96118c0a885a509e22114453885d0a92151c28991f1089a00ac2018e310a0e36040af8126a3e3145471c51258dce27d48e786250ca21b344de91f90c2a1adc39584bb1c86375407191fd0e8e392c0a885a5224a113c8fb80eb23e144967218e4b08c612ec37885130a8e2174453884509e644948fb852d01d6056403c5125891a112c8af80271c6212548928d4aa3fb390c8fe855300f203ac2628d68a3fb390c25d844f097e38e28fdc2c9046d47e68e891cb0e8d)) (q (ReplayFast.packedGroup 6 0x2da9d6c07700e6156a98cc07326310036097800d04514eae236844ea753191432984b4a3b71a2c97045ff806a17fc2fc91daa74f17e421053a58e8218ba9d1c101024d4e860769222a73f4cc409385630e2e04129adc66726b54e7622d8796a7370c741bb53998d5a08d42f953978d121c6c3bb5395848a00d40218145235d4e4e13084730e8218c29c8c14d01ee146c099410f821e021c1d781828b97172c215538f908a4e363df8132a717043c37d53898d5617ca9c3c0f702414e1618e86faa70707f411053818ba618c29bfc11f26fb001c04f537b8a26156a9bcc103024d4dde1b486faa6eb174c216537381f206340905371a6ce028a9b7c087015d4db6049817ca6d7100c897861308594da603e80b901424d9e4f487a6a6cb047c9938130a6c70ca401740bb80fa02ea9a3d3470f514d8604280e701914d7e37b837aa6bb095c110535ba3021d7a9acc259043d4d5e0d68143269603fc3d487bf026146ce01f91b2a6ab21cc39a5353902e228a9a8d1e50b894d3e06b80d520554d360af834b072d4d2e04180b8a693038c06c8ef8a117118c22e908aa68f1efc097486d806600dc01a8f66845b08f4116484990da21226f9ce351be6178c72353458fc61e529a1d2370a554a563859294a6831be4295512f88d244ba99fc1f104154cf614d821ea67735f419c8de6a6730f245165337a66e0f0c1e28a26a66f2ce41e78a36a66b0b3c0758306a6670f4c513532f84e64cbc982510f8eb6443a998c161025934a667a8caf17c634a43c68b58a65f1bb41de41a3813a068a98bc325262d0cb619683bca65b03b4059532b81d20332994c6ab046617d2993c7b30f794c963558660a647021c0be532184060a3a98fc1b91df94c7638d83d9063e1dc432683bca637091c8d752638e12498a97fc32507ee4bfc8d152dd8cde4b7298cc06d061d4c5e1fa8279077d4c563cd8792a62711e424e53118a8e03dc8fa8132a61f04742874545a3ea1512986c8610f954c2e0888501004e05f2984c7130e854c1e13f83b6a60b1a241ed8770a607042409e530182fe3f8292ec38f24b94bfe32a83bea5fb0fc45fb52fb8d121dc2973c71725cd4be635584470be14bde08e8a9aa5eb082438785c6a5e70f1c451525d863a4972978c7090ec54bbe38d8770a5db1c4c3a352eb8e422282974c327046d4b9e1c78746a5cb09bc16f52e38e3a1bea970c26f0cc14b7e0ba83a2a5bb10742e452db84360d8a96cc3af0df54b5e0e98a50a4cb1c7493252d584fe0ef2969c48322114b4638e9116a59f021401752818e164a02966c21b0bb144c634f9130991f11ec23c8c8ea5970f4c3858762a5931e7445b51b1a3620762963c07700e6158a606c65f05592f860e98fe6972f2e5c5f083c518192e5e1e983cd172d4b1618f835ea5870eac0bf52c18f661e4a95fc21b257b1a142ef52bb8c6a1d7a95cc31507454ade13383a0a56b1acc33052b389ee142a958c273076d4abe18f86faa55b1e2c3af52ab8cda1c1c3af52a9811e033a953c27322ad4a96044912aa547058c03c52a18f9e067a94fc40708514a76354877ca537208442252998bee14cc3995297a2ea1d8294ac11d07a6143c949c7612523214c460528f883a142c24c928d90722142945c16b24294a262b39254a50f17d42f882550c614a160d28fcea50710cc267528187a61d8291ac709246920ae20f882b00b549fe34087190edd49f6235846d0e8522b645687331153211c454461f88e643a22ebc61f0bad109e3418427222d495e3409256a4f7023406352798e2647242398746a4ef1e2c455527582ce158a939c2610c5549c638085fb0e6949be3fd8794a4db09043cb526b82be04a2934c08d019d499e2fd91658cde4592932c21b06b945a68b48760a4c719d43b05261883a438292fc027018d497638b835ea4b704cc92cc7bb0f0d495e38c9116a4ab1a1c3b75253811a46f2928c08d0191493e084817aa49b169c3a5524b8906133a924c6b10ef9491e2e292458a16490e429887ea46b19cc3af521584d20f343b091fba3860e828f8c6870ee1477e1249162a397095c11151c98e261d128ddc25f0c55469e4278864a3371c0c29e873285ef1e543fd82f6a2cb10742e2515584be18ba89bc6af0ef944ce07580cca263099444444d18ca61342897c4030899449e29b8732a2131aac8cd4deb806237aa706c74f23e118ce3a786328123012404848c78b6a485245dc479224d22d68ee91c883bb061c0ee48b380724552457c0392261175e2da85d6915b1ca48dd48a78b6648d2452c75b1c19223e0ca888e91471d54884489d8086477a42ec5b310b9226e02691fa913309748e5489380964592448c15f22652206043912e90f303bc89b45e98b6617a21d0c755074117162d885c4823f00cc08f45e58b661792106c0350419082e01a820a884300dc210441f806e107a211c0370845028e01880a2813f00c404f40a180620282052c031014904ce02181328263010c0984135808604d2097c043025d048e0198122816f010405b40bb808202ea05cc041017102f602080bc845701141154229808a08a2107c035041d08b6022822c824300cc090443b808e10ea21ec047087910e60238438887f011c21f45e78b66179a43ac8bb10f11e76463879c908f231c440401191260042413c893104d1fae44987ea8f47) (ReplayFast.packedGroup 6 0x38bc72885c1131e31c46378a4d03aa075c2ff81f120fa37b26bac11d083a35d2a2ac959002a004c0c1898102de367c6b581931a6d514e6b4944f0dd20f743a193310dd216d42dd82210e86514c2378de91c5e39442e08ba5149a30fc08e8d7ea8a71ba43a285b5289a37a47178e510b8226444c69110a89f0f743448065259a513c6e95451860a1b32a27c4d90b463902a26c5b50b7210b2a24c473287d510e8ee944e91ab27a404f48d391a6235403c54418d36123aa1fce491c8216946e94d699ad2136293ec30304c21b226b4cd69191215e462e4cc98dee3322937c03b287d38266f38d7d066e38228eec06500ce07b254bc5b50b6e2a365468a970bf22a4a784c15f0259388e4648815073d38860e98ad29bfb16d42db806300c218aa40ec3ef103a228a26ccc6909b23c226a2cd45032635ea6fcc5b50b722616237842c918f51040b1806503d91366463829f09b2510c34483dd0b6a16dc4c291c924f2375ca29862a9baf193c366498597460a7c15289870c9e0a04a2086cd0b6e31942da8c631312261463385f90b6a16dc728874124e6114c7108df91b82375c6fd8dfd07e2038c10381510f2e50ca710ce231b96378c70f8e3b01c23882711c0e51ba6388c6f48e491c430fbc1038151138349bc17848c7930e1a241ee864f0b6a16dc463807100ea49e493e944f1382292c6318c6518ce17e47108dd11a8e04b40c98d7c9c431d0432786570dea14a4a2448c789b2510c1ee86f70d12513446391dd28a1231e4c385b50b6e01bc46383052376318c6328c6716e217e41f78e20a8a3513426c89870cb21bdc2db85bb0d125144a239453046e0ddaa29d1c909b21bdc12a8376a88f059c03c825d288d51464c386e922221d1aa27c6e92882488c3a3544d89b20f7437b8689289e47744c3944ca89f193c32c85b505560d9416d544d8b6a16dc17d82fd222246ec8e4544b82760deaa23c259055526fe11b837a89b3193c32b84d9288e49e41b689bf24fa51262678cfaa4fb1ba493e49bf8dea154429544d98c9e195c37a804b0092013c29884d913b6164c4df54478d121de41ed83dd0c9e16d42db83fd28924724a23862b05fa1b32a24c5b50b760dac1c8822128920bec4c39110a893193c32c82ab05ba00e40739110a2b709641104cfb8ef2456c67d544787ba01cc5258ba3025a35fca22c11d1879510e1ed8bf0a8834b34894543f820650f60439186a87716d42db943980ea01cc31552cd80de03c407688c6a35701bc0f64f0998da35a6327877c9acf1c643bb49d58d221c7c8bd49478e3a4b322a2c3970e561514099435980860d6477247998f32150a4a0c6450c9a0b7a2e7c365285e0dce342911686b3011478880471e5e0dcc1b78f1b0b9e1c5c38e85d51e66250423684691e6e0d6479449418e3a1c5c0228f11008e3cbc4a78f291ace3cdc1acc73113f22754784850706b23b522eac15b0a4a11ac2af45cf808a3c441b78f1b06e6011c79791211daa173c799815b0a4a11ac2af90ff0e2a1cec7948365128e3cda2e7d1211daa0114788836f1e360dcc0238f2f0baa141c79484690b9d17560228f1112820cdc78483650ba21c5479b873113a9173e8908ed506e6011c79790ff0806253c2e785d51e6d359e12a91aa93f31cc42e089f8929f100c21645d586e60114788836f1e361cc44ea894f0a0e0cdc7948f090baa10b24a3cf09066e17044a34373808a3c441ba837306de3c6a1b9c381008a3c440238f2f1ad2359c1b99161286e1bec2058500a86f149c37d54358faa1ecc08f54338fae077aa18c5ef0e8550be0fc821ca85b03bc895542b864a0de2a14c32b04fa0edaa13c5df04b6445aa12c68b055d4f9638093e4a84703bc259542181d249eaa0fc0f12445507612c8222a8371c4c98254198cf61b461ec92ee8d9f1b4432286cea82f1a8c8d1541582ae04f2a09c75f24ee1ccaa08c5e50e6610cc2998528915b1a4c2d985fd1159503e3578782908f211c45b540d917e21ec35f540b888e14a20f0c79703c1502634282aca80f180c399540587ee4712a01c233005d45162db9144a803095c18353e3a7c61cca454c733115217929ffc73510e6225a9fec61123ed4fee3c887ee8ffb22243fe53f9a53e10a42018528a7ef21f443353f58b8a12649f9c83b10fd4fc612d8222a4d749ac3a353ef870214cc3a353ed8eb24e129f5c26707394fa618f911b06ba057c09353e790ea22529f2c6030b894f8e43a88aaa7c30e3c8a953df8e160f1c3b052cd8d0a4b329eec7090ebd4f6e9ec815b027a148c1b893d6a7b3042c08693d78e761bea09bc029004604dc9a153d5820a20a29e9c2c304514c96226844922964c929e8c10d02161bea9e7c08501ce44ac0579361018e476e24186b323b54f3641987aea7971ab416d53c982b6149409e53c781ee048a9e2c6450ca612ca25cc5f50c5512c625c864b09614f0e25684a50cc11f6e07187db09dd4f06195827d077920a60ae812689af117c19b84d704161f8c41442d785ae476a9dfc7e504520acc06353bd8062037c3c353b781b600c402180f70f261ecc9db53bb8c9a197c25a53b982c603a48d953b7832604829dac74108e618b49da85de8b9711c433e85caa76b1d049d293b38cf218b29d8c71d0bbd1f1641987c489af141c200841e89a3134426b53afa4920c3a9b8c07d26e2))) (q (q (ReplayFast.packedGroup 6 0xd7a54bc35f04412a261bc8a7182aa4e8a537cbdf17b929b65368d73066635ba536c335066e376a008c6890dd200443b8420fa68a083a533c46508c2389a52dc1f11a6128be5178195031635aa517cd73030e369a4c7c15f26f125ee06d80e31a8123b63d9937e91cb008c093481381d60b3c18741d583aa34fc0c98d7283ab06540ea45c38036017405741d78dea14a43278657099e35b46e58dc91b9a075c5dc44d7869e2fc2102c085019507560cb8d3282b3168c2d08e3a81fb1f04098401189ae00440b383dd17e2075432786570cb216d42db85b90dd21a249449331085e05646328dd723ba0e5c0308069288e02bc04284d5089603f20accbf10b6a16e421785b70aaa15343a0844d01fb35fc3278657099e16d46f48e2f1ca238dc72085c1097e299a008cc7b07ba135c0ea859d07b61ba434492891e12056439587431ba635fc72481490b6a16e42178bf10502004407e8ddf1a76141c8f580db10b6064c4f4937d102503f6472801181fa2fc478485b50b7210bc436936f1c5e16d4283801118762fac522816f1b4503f632785b50b6e01c4a2892728023052422f850723d62e6c07e8c1712f630fc42f8207040a045c20991af0022034403d80ae81fb141c53788ed145e296c53685c3040e03f2472c5b50b7210bc4c78bf11e1216d42dc842f10da348453788ed145e296c53682070cde38bc07ec4790292117c8f5881310be03e407e91af0aca036c071916e82b331ec6e983dd09ae375c632868903aa3c242da85b90dd24a242178bf10c9e16dc2dd88e51b3a49f4364844b072e0a7c17e813f02b208dc6bf8a971a4216d42db8a71131e37947148df30b822a22538c5b50b6e29c453785fb14e52a5e7238de71b3238ac6a38df508be141c11d93b691cb0f7426b91dd18ca075478486e9251235fc4728a971ca123960c988e526de35228eec06f00da0e5a6ebc07500ee0e5a65cc5fd18dd31ee34483dd1aea44fc26b4bb9897e145465a4a67977232e408e8a6689af0754374868909ae31ec2d3876e98f7382c26b81d507b60f743748689251239240bf8cef0b6a16e421786e90e8e31ea6cdc15703c535d603292cc98f7193c7178d7f1b72141c6ba86c718f639426bac64f0b6a16dca2b86271bd21b3419b829f145e06346a44cef82ba04b263dc5b70e6233bc6798c7a873f0e7c0ce87cf103533ce2fc8c8099df16d46394ce98b6a16dc6798ce90bf233ba6b4c1470a32308609891f50a85135e26b8e0a974b17e463d479f8bfa180c54444d787ba30845d2868903aa135c6ba8d691ba61e7c2da85b90dd24a246bf842f032638bc6a48b9b054a0cdc6f44d758c9e1b1a610c79f09ae07541ee8c209a43064c6a44c218dd24a243a28c2097bf17e45ef479f9ba6053c3cf4d1d820604aa68dc12500be49ba54bcd69152d1e7e1ee912103aa167437482812512366c096812b00da008c08180af1b7235240c4879e984316d42dc842f14a631cc5d48c211aea310a5d2c4d71ca12e7e5208a45083a29325cdcb9f174a10745cd4bb5999a02da3cfc0db00fe069404f879f03b52ebe3e987bb025d135e26b83dd03aa193c2da85b70dd21a24944944d175e189c316825f0d992ebea2b864f0cae16d42db85b90dd21d1c2a69331089a133c7178de91c6e39046bf8337097e2ebc5dc841d1769135e93c847108da11cc03b807507ba515c32785b50b6e16ec34482810c4e1b3414f82fd025a08dc7178de91a92392471b8e411afe37dc122849503e2135a632c5b50b6e09843168075072d2fc62da85bb22b5231e4638d1b0c063482463c5fb0bfa3472247d11d1001075624788c703aa16d42db8c6318ca17ec728448f918e075439583db07ba0f0432786570b6a16dc34485f70c4e375c31684710d9a0a7c17e84b3091e1e0c1f58c63174631945f88c1b28822dc2247c5b50b6e318c5d18c6517e231b460d8b710d2e0fbc2474dd78d12097c0ea872b0b6e16d46eb86269b4b36946d183371ad535a62db8d690bfa293a83ec1430261209e41387c091cb061c6dc48c783aa1cac1ee85b50b6e1a2447288c723ba4b3491181ed00ea01cc3168ded9ca239243988e0a91cb07543958689287e37b439585b70b6a189c4728e509bdb193c2da85b70d8e1b341818dc788e618b2472c8e50b6a16dc63c85fb18e135a62da85b715232a442fd8a8a91cb16d42db85fd0c0631ba26cd2d715bd07561ee868909b235a4a27944303aa51241ee86891ad2513ca2183db11ca00e401d945511c5239683e8a450d1219641ee81d528ae13646b4944f0dd2510ca268dc70e8e41f4a29825f05561894528825500e616d452688e51bda156c52080a92896461aa2cc3a30c821592a25c6f72895514e47280790aa6291c2ba8a48a0fb1a2426c944f07ba35a4a2181d51b8e1ba43a393311afe41f46e99453173d515e2da85bb04b60882a29c5b50b6e064ca29862b04b637a419b8e0aa8a7193c2da85bb0c4a1b34110829f1bd20cdc69e507d87ba1ba46b4868909b2513ca2181d51b8e1d1c9988d7f1ad21a241ee84d9289e510c83e52478cde1074923507d823a374c0e98aba9bdb139c20e8e269b8f1d04a1f498f8a0e38ba2ffce2f0a0e39220ebcdc70a0e37320eac68907ba35a4a27944309b2193c2da85b70dd20a043a2945300ee08e4129825d04b249f4a268dd31bd2) (ReplayFast.packedGroup 6 0x1b8e3a8869d04d20fbc444881910ce0e943718564a7f70bac13293fb05194ffe9ff86c09d3b02741e78e9ca9db0f4413282eb221a0a2c3fac7f511854a5e94b917a99c72c042c88ce2a5e74f7c8e192f2a7d70c541e193ea99cf180c673538d82824e3296ac75b25a94c1e3ad9306a2031d44880534783664d1a713c2451c4d518606f9460868b057c1a24a978c8e2a5a13fc75b04fd48ee027923aa207118c88152b38e124aca170c1b905c1524e445949288471164211413780ce04da9dac2612769077601981dca9c31164a7051ed829647b29cbc0d9272d47ae06e91eaa76f03649db52e38b6a4b8a69ec23b1a794da60699368a77309849dc53a584c24e929b5c47126d54ce61e19338a6670f4499952718e4249c2a68c46f0abd52b607794eca887096ca68542f890e52b21a1c2590685391e12d8e46a7fb11c4a1753e588de510a99fc23b267d35d63238d74a73719949f2534f871e4e6a9a4c67927f94cbe1ed932e8177034c05d533d84ae4cf25dac0d9269d229e0729348913b1c94453489b8282227242ec72510b92246128889a90f300ec44847f984ba21e217ac0d705ea2ed43fc54e581ce539296bc08525ad53ce0ae937886b301041ac494f88d2253a102c0e704094afe38e92be872b19241ca515f88d2457a8a6c03d229944062d991012331532e1fb910a86470c8ca654df5829a37d230ec8c511861d8a213c61d084d4bbe1ee92eea9e3471c1d154ef88e6158a0c0c25d030153b612b829b062153ae12b821ca9d3097c3184dcd82be3732a51c429294610b2a73c46301ca1e1a6e6cdcd28a9539604293610d66031aa71c6b324f5538628a84bf0871537e03b8071061d4b4610e92d1043d537638a85d8a9b71a941875403809a500aa6cc4c5038e02f2a6bc6a50d96535632584d4a9a7153429754d18ba60882881c59f098a13ba002c037104a1e5c002841e915b03bc45640a581d649ea02bd10309dd015612d85d300aa0a0410f802d26e901564f4825b0ba6015c02a845311da0294197848d044200b4a1754cf880a10a2049c09501261982a66c48d28f9532e190802ea9931a94241867d0cc1531e339847909314abe3ad92aea98b19f4241921929870b1ca60c0eb012152fe23b8498a97b1c4c94454bb8a5e482429454b9a8662c3457d8587162d50cea198cc50b1e3402a19c5950b16333a9bfc15d03c54d1e06a943285c34dfc07f934685b30b8432a82d8a96f16cc34787909acf1a046b3421384260802a5ac8bf10fa1722a59c0e924a152c63768378a95f03b4456c08722551ca63948537115952b60548275012d52ae35085f0a8d3117420084bf28d14e1e0a09386a8c3514c25f946090bf46bc42f8546a2971344897947d22961aac26a54a9885251f420284cea94f0ca4089538988924e24226538b82224e2aa52c07d294946ae03991aaa94b034c05054a38d061762007c00f041952862009474a93f12fca3a549d83e208a2a4dc03708ba46baa4cc46b00f14e5e0419396a92f10fc419805aa72346bc3ec81da9c4b063403f80df1c4a51e26f9c3371be50ac62399494854f0a9c32682b0904f00ac9ba44238a0e10049c88827084552560b292cca9270ca437d5491804644aaa1ad43503b5523e50681dea91b059ca31548b831a51daa44c4710859521e236844c86e708741b98220a90b03b425480aea907059c3a084730abd520607680aea8ff03b489552e3863a4b8aa3ec40308d210a2a3dc46f0ab551e606f8495014151de03f80a0a8c32114421882113d25184a3ac457087151ce0b2947181d207aaa37c07d01a602e28d6d3d102790e260ec91ad07110dc61b886faa8db11ac224546b810a039c05754698a3a10e2a33c3670df5519612d913aa8c709841cb546180160282a2fc087115d51760818ddea73b011c9ce545b8026006c03c5151a2a2049aa2ac105024d514e22b84bf09dd23b64f488eca8a301b40388562a89f1014215544b800e0282a24c12922a345440825443895210a21a1c34304410d16094834506a21bea83ec1b120f951061a59140811302240458660a71b03dc9c6542f8ba610aa9dbc4c5036a02e29bac47126e94e8e127942ea72f130405c5381857602da9bfc1b926954df633f9450a6af056c9815345942a286c2c68a24a5af039c89552cd807203b403c44cd89a2120c26793a90d6634c2265c3dd272d0b4e26584cd0cc10b1e16382d30cc149f624680aea3db03e419b811ea3d70a1c051516f80e601d42f7862ea23f08fc1c24e4788e24e0271dc5d106c938ae0228e298f2a389e40883849beb04848f685429be709141c24ddf82c2049a6edc071223d376611b8025018d37361a88f08911f223c730818b1cd1369e38d8719044134866908197031634da6d1c2a9055e03bc0574d738b42391a6b7c0d526ad29b65368dd91c060ce46b84d4181aa3582676c38f17e1339e2fe8ce699d3050407b812e995b16d42db8c73197231c2653c5b7194e33a420e8cad195317e46544ca78c0617ec653841d19d92f5e2da85b717a62f5c2fe8bd494cf299c715845d1c7d34f619c933e9a77039c698c085018d2ebe5d781d89a43369c0c48d3e98f7380c0cb8d3c952f196437b85b50b761ba415682a924de2a5a632c07f013d2f7e2da85bb26b92f760b085629773049c1af4b9b81ca035c6b04a899512)) (q (ReplayFast.packedGroup 6 0x189c728428b8cca0bac97a9125051558460439480ac1f0fcc8bd448f862a099c10483a3091e0cfaa82c87d0fe6459414685f72a093d9610483cf1ec9464e8c9837a9c4705ac1f88e2322f5583609d802e8ffb1d442d986970ff9582e88e8876ac1344dc87ec58f18592326aba959a902b232440a93ea91871a7c23b87908c6b05d487e881b118a1e3c4618634ab5b11ecad646e582da068231ac7610c6a509a31ec4f9023a1c0c18a816f078a1b942b286410c7a205c1d156078caa0ab2b02c679222d580e45e884f0a191096212840eac0315648ed83e8a5334be494c940aabff19fc15652bb8b222b62431c8630f164aeca13472f87ee1e02372c3150e062194435878f109e200c462850d067a0e8c397863f0dc91d8e1e68762abfb1a14110461d878e18729efc31525924f7a96fd11d25bd57ee1f692f2abf303a40645363864e4d8aafbd0c3218e1cc485055f58cf61dba1a3c3470df557ce01e803b06c557c638d9384aa130554a8451018d2e4402906c9d5241a562aaf7c4312bdb3e7487b850721c157ae34e917aabd31a443339296abcb5794663d5e90b32164466355e99a1a163c669461d8c3a228aaf3cf1f036a40eaaf2cb1b161e163457955e3a18642dc2838f86814701f406980a2abc311bc2b155df88da14baaeec251060d576ea62923e84ef14ac29786f10dea13fc27e804f04ed57668248f9d03263b02aebcf1f038e3f32adfd5bf077d09de13b8660abab120c259551182ea552a92cc3db29f139fe92c81309acf066473f477787b2359c265871b07b20c7c3bb864d2a2155eea7784732af5574e35485f0a5c31a2400892e0aba311bc21855cf8e321a042ef55cd807e00f42ef55cb88e24fe2ae4c703083a4914ac552759bae49d2ae3c203067d55c627b9570a86b061ca1a55c58b661a6423d8888ab8704ec27f8112a5d716cc9754807900e230aabbc8b710c2552c27c88bd109e22fc41c957726255706233885eab7f09cc1f4555baab60e8aadec16f0ac956de2fb95b6ab7705d40b58a82ab7329c49f055b78e2e0e3c3a443bb877e0eec18f83e88843170421055b588ca1e5aad9c41d297d254e08e8952ab631acc26a55af82961432ad6c69f111155b60b7956cab57013402785f4ab53197c15547eb84521fac3e044ab8d1e12aa957c71d255d569e0b49316ab4b330c27755a383f208daad0c68f0bfa1c842f3559f81f2047aa1ac0f9029250d2acec033006e143aacdc5fd0e421cd22edc6830bb51ffe2cd87ff1081532e13994caab33068419f88030f99565e2039374aa0f04140954805864e541a13dc853100909de13d8277005d565626e94bea487490c2e45593883a1c342d884790cd221f441c888922ca1ae424c53f3a7e64c4aac8c8612a95563e01684252a29449e38191268e6f1c0c39b558d8c820e8aac5c41d2735562621684b0ab0f08d41bb558582de552aac1c23506f55166430911d28b156064229452a24f1c8c893557fa716060aabec0752af701cc318530daa964c340d053e78d26180c332841d09ba4e6c9f386bea9e353c4aa5557982de2c5aabbc18d0a1d55d6112838106ed45c627c869504d21d54334954b22e21b6437083a4aae71aa42f955718a6e14321d2c75510ca21ac45088c50c7e0e92ab7c46f085155b627c847b0ac955ae3aa817522e311e48b85563880e558aab4c03d00720a9aab3c5412a7155869d895610bb15576013955ca5c74afc4a392e32acb101cab05563a57e251cab0c4710851557e24184b4aabb00ac0c252db8e3a4b6aaadc6e1111155668ee913e851b027433b828caaaf01cc0368306a2e345c4aa550379f063abc0c99036aaab09741834fb39df6071c7d95553833240da7dccf01038e3ee2aa8c1b1036a3b7273cce7903323ce40e38ec69cf3395c0e38e78aa9f063c7ee554d84e60c7c1eb83bca54f0f5c95344ab8bfa1b02251c4a3095619829fbc70d083a4fdcaa5c4f92a8d552698c9526a48321f441c9240aa8f11e42b25545a6ce02eaaa1c089015d368e6d18087055d4fde9fb85c8aa8303bc059553f8c8a194c2575511aa220ef2202c405085d54f634391b4aa771c34332860309f2107423c85c527ee15922acc3f50ab15476a8a951d0851463e013918eaa73016c42584eeaa6f01c4a9ac07503c51cde39185370e6d54ce0278445005d54c61298236aa5f45c42b2552d94e20d82a95c15b027954a6314952781e2078aa92c2352795548e9c5817caa4301c48e0542789f2159297bd47d222e11b4a1351bda5ee2f8a16dc2db237a0b8a118c23105b1509ea13862f222d547e2af815b02ce0df2a8ed51500ee11c4a8e5193a32608daa8ec21d0bb1546e25884b5007e4642a8cc0270a01227e3a984f9113d545e34282990bb2177c23891548e531c0c39455158bbe509c10e55138cfa1a942419219099e4b5c4a784b28c8711e43218889118a219c45d5511a9ea2ee29acc08701612ee618f8bb90206446c9ac835e97730c7c9f4821f00e609645dc550f8cfe1b32a86c5f70d81542e13c9156aa13040409e550784ee08c4100550585ca1b3aa81c66d0e0e171aa80c233040153fe35284d4a9fb53d49e054fb84ca0a2a147c66f0b62082413283cf0f221fbc14751a3a3461954a6554f984e6442a224c46d089153de19283bca6bb1a2ca12935d055953d6012802902f9) (ReplayFast.packedGroup 6 0x22fc45e887d109e215c4399571224e1cdc0a580fb0bee591cb4f86a1101259742f887bb0866147c0978595298a30e266ecc3f184a2f9e5678763252e19b466e86fd238a0fac5f3924916ce4a2c52052978e36308a8bac6030d2a0bac9ad4cdd987e501461241d1a7322fd204dc1d10136067a61fcc350ec61bf466e858d0b2216248ba866d255624144808ad115aa5a9c61f8adca2eb33742c8959499bb30d438f87630e361bf462f898313022b5c33685970b32312461596a718b233742fd869716de45d45a1929717de15641fa9682a52f0fc41e59296a2eb1bf43b18ad70e36317c2cb8c491302260c2cc8c2b2d4e316434b866d22ea2fbc1f8919ca2eb30d43b1871f254e0fac8ba56a98a6e4acab53c6eb2651337638f8cdcad4b163461456a3989216242c98c2aa567107491a9291256522a62fd88a8ad430274b384c3f8bf61a5c8ce83eb187d5a7eb1d8384ad3b479491a517b8e36317a8bad17522f533768ba8cdcac1f16445694cdd8d3a583a57eccdd15fe162457e4cdd8b22165c66e569b8d4a133ab41c3c1187e481ab1dc60b048a540ab0cc53d2c1144c6338913086370c6c3c455ad8dd614a2622c71b1889565638d8ae2ab0f05fc9b78273055955d62b885a8850b190414254c781de4dba8d3c41d0cda4c4cabb876103220664aa591a725354ca6223963b22124ca409d919e95f3163457c53f3a55622f442788bf107213e420e94c70b3e142a94dc4f9083a143a748ce9120b94a6620e93f325b930d661a9298964b528494d945289d317e4592449f89d2127c06e86c2a5331c5c62e51858cca10748c29234986b30d438b859115c131d6355871d0e2e1baca0584470a964a1a61ad2990e2e30d489b8c74a5331c5c57087170b1e31728c2d1852b29473689b8c3498eb1c5c6444c6fa2ca47943b04c4d8e9e16c4ad688bf25551d8e38b871d0ec631ca61fc8bd10e622fc44387210dfa1bb42f395750e691d8e38e8763187d307637e86eb25312dce1fa8559069a1dea3b1d69d0ec5211e236825b0c611d8e423871d17e61c7463a969b0ec647141f586fd15b649245b9826923f62932423d69b280a1d8a3bdc6ed2b0d1d8eb5096a3108e31d438e871b0dfa1ba43738c6f0ec62fcc3bd92350ebe307433391cd18e209cca64969f185d1dee2d9869d0e3e1d3c45f88b721f645ec1f592a7168e4734132888918ae11e423d8227183a30bca898c708ec71a7413483ef079a1dec3b14847908e5a6a113c69b0e4216cc27c874f0cce17f4b4b96990ebe4d6cb418045044e150445f88bd056a221c43d95ad1112213c43985e50d7e11fcace96192c65211eb518c750e3a1bf43758c6f0e421a6c3be86a30d5e31c461785fd0e52313442385290a665a62423c6670866211c2f256a38e3a2dcc924969d2d355a8638e8a4cad3f166456d569d8e3a315c2c8871d15b55a6e38e8c76ad331c8433385fd28255a5e33395a1108f211c3af569581d2031a63ac71b0e3a31d2b49c6930d2a2e1ab48c61b0d9d0a16142849ca49f0234927568f899e5a36235844cad1703c4188568982fe407ab43c41d1f1d571e08e95c6ad0b097c6e356838e06199c956912694b708ec52d400d8f7e1fa4006568180fa02daa6dc29f1159530607594c129b60332b3fc7130edd59f639f85230df559ee84c8f7b0a0e4242b3cc4790cee027424d845d262504960ae8124acef1edc091567581de0c42b39c027004a5472b38d165083a4fca094c02300da04a2b37c6a523514ad613c92b4acdb540c8f292aaacd719f4366566988f22222b33c3c71759599693b9206a24b16d489247638e121d8aaf8c7572be110862308420aaa7064caa9558f8d06563a881c0d92205536606c94d8826f017c09b52af8b6a4aba96ec70d25b9540633e95d4a5c31d5c97051658e1a45929dcc3272a014bd633892f4a74b01249dc434388e64e920fec1fd0685598e89d80792cc301242684545828e1512715c0351c55597e0378630acbb19f43644ae9878a0f2459b4aa795d22c443c68aa6acb719143be5659a5de2d0ab2bc4b509624ea42429489235118fe432886b1142231431f83a2acab1c6c92a56538e364a22b28c5fd0bf62f52b27c8fb03c1592eb2592aaac9b1a04ae654bf883a52fab25c5fb2c9552fe26d94beac9749dc8cd5649974e2d7c1758b32ac8f31dc3018c84a6cb03dc9b2564598ce15e462d5643985615e46164c21828e3082b20c1f92885501e38d87728e031c04a034c8d89c2139c64656278eae589a977c68925dd4b9635992e4ac7f19ec85843a5874a1592b1ec16f2a8d58ee2238530ac7309bc16e52a1a542206ab1bc6ad0be50a76148829d0cc158d60c88e98ac671b0435f94e70e6550261399408ac630f3cb17c26505d60a328fdc3cd0ec605ac8fd562d84e60c1ab15c16d2a951dde2b58776ac5304541ad56278d664b82587c16f161d58961e09122a2eb45d4955433d823a0f1419e56238d4a576a3b3c76707394f8e381841d27c555c63819570ac43199c3af514f84ba453a9f4c31f06c6040c9f452c98b624b24955561f8886103ab0ec03f007212da40ac81513a9586e014817aac3320b4a3a52ada55a22aab0bc26911854f8e30193e3273558561ec91570c9a1b42933c70324cd584e2c88c6cac13315495d8c6d2c122b62aadc3c904ce19acaad51258b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x22fc43d887d06aa30fc3b1832f0dfa11f406289ff13ca27140b98c752c31031633686c10d7e0394a8182430b8a106c01a851f0f2e2114277853d018a1ce223ec5412b5e1ce2115cc3f1a2631d46674173987e1c7438b804713fe27944e2844725f21aac30f9286818b19b436086bf01ca540c121874d0b89000e0b885e90ec619b41a886fd117e21f42e284150836540c01a8c35117a21cc893887b116e147c3a78c3f0b620cbc399873523361504281963b259207d40b980c526b61afc072800308fa13bc115884513ca1e5a001c66d0d7e58ec001874da936203cb4f422b89de08ac42292d313fe1e5a23ec7330a821d3c23e85e793da163c485447d8d7e039401a96330f2a1e143f1847d04160a0c3c8422b89de27143a64173986a22f4439835102e2449c1aa8c3f165234246958c1d045503161aa88bf10fa1d8c33683510dfa17140b88c35117a21cc39a87330a821d3c28192c902e60e0428396190a6617a4a818203224e22dc430831b0d2a0d5461f86ed018a341c5c69583046a54247b840c58d2a1a4c3468c3f018a144457d40c5987e1bac63a8483140227f45c884cf09aa14ac4028443018a5832288c6930c7230fcb498ccf20ce2dcc2b2817518010c6e61f8b291a1234ac63a822b8a2234520b9c76306a2540c0fa8c352c760cbc11587e510125a7a0b8c7630cda0d4437e88bf10fa171420a9503006a30d445e8873116e21843a78355187e0cbc39087330a064b240fa85e70c721a3c5028b291a2a15940b9817502e20c6a2f3c6fd0ec630d445e887306a222fc43e866d0e42171439985410a66106c893887b110e0d5461f86eb0bca10cc2f386bf0f35179e61a872106a222fc44385e50866179c45e88730dfa1ccc299876310fa49c4b1d9503187e0cbc3758e2b01ca4d6c3cdc5291a1117a63b1866d06a21bf445f887d0b8a106ca8188bd10e621ec443851f06aa30fc61a832f195e337465587210d1e462493887330d821afc11d854101ca38aa217c7212c950d56217874f06aa0d4461f8c350ec60cbc37e86eb255622fc45e88b710fa221c439886122ca540c8938aed19ba326c64a8cab09f21c8493892eb0e6658ec0fa85330a5210cc2f285e90c721a6c11485650fce05d40b8879a86ab30fc6308c3f06aa182a372c58f18710d561aa865f0cfa0d443b186fd0dd21b9c217866d255622fc43e85c5082212cc9e7921888eb1b9459643558cfa0d4461f8c350ec61bf437686eb0dd21b9ca648355085e24246678afb255622fc45e88b7110e21cc4309127198a335ca1384750c72198435090670e42504266bc16902ea0ef460049098ec610bc61f86e90dce53241aa86ed12122c5c955847b116e2184a138169077a2b34ab693449213163c9284737ac32582433693dd117e22f443e884f10e6540c8cd873904061b6c1c096290a191b962bd960886ab1c6c61f835519150d5e2c78d1886ab0f0437486e7299219f41a88c3f186a1d8c37e86eb0cda481c45f88bd118221f444388730f9e1714893841106ae0d5433084b30d1a1a8404c90670e42179439984330a66141c37285291a011b9639b8afb0dca29aa39bc6eb0a521cda1abc9eb1386163c48443558dfa1d8c61a8c3f06a219b41e09207117e21f42e28cd70dd21b9ca648ed1277222f443987330e6a58ec28385410a661294242859d0836540c01a888706ae0d541a686b70dda1baca5c852b0a52012c94b843320ce112c2f485e500e211b4022869924623b4c7398f9501a61e92768c6fd0ec60d4433e866d0782481c45f887d0b8a104466b859d0dd21b9ca6486b7240612bc3b1866d06a21bf41e09207117e21f42e2841109624d8445e887306ae123461a93b90cda171420d9503006a1ccc39a85410a0e58ec7c98ed1008203648ec53b98ca630d41a887630782481c45e8873224e22dc430835706aa0d3461f86ed0db61c8483395ab27ce11d46628ccf277215948c881692b854f9e32995ab0dda1cdc94bd3b92322570c084928b82fe0eaca15506799aa344c2c78b2699af0d4461a87630782481c45e88732c12466c39086e90dce532461f8cd70dce19f437486a10cc2121c3b183c1240e22fc43e83510dfa19b42e284110e3615b436680ad0961335e66a85771a2527d604c93c48a3f5a748b2449d879a295a1a8cc350ec6180c61f851f085e127465785fb1a5633d433685f7246a5aa445f8d0910724be466b94bf06a2582228fc763186a17ec61f8c7f0a3e419c4fa5251987e3182910c3ed2515419e217849d19ba1d8c61a85f7187e0d44b548c5325f230e24facc3f188d147e24e871d0d4217dc2f8894f13ea1d8c38d857321c21704833914d0cfe1b1a24ec42f0bee30fc24e8c4718c2147c62992f90c1730e42c78ae48a23163c66b449d8ec630d42fd8c3f18fd10be38d8c3f1915101607582cb2bb90d4623b8763083a12343368c3525564f9cb5488bf117a21f441c884f22ca499c24e95b30bee101406f876325ba00d461a91650c16182420e848d187e1c7437e86eb24a210bc86f8731214a0d341a890b71f1e066452b442f8b3a14cc2d385112086064c0a4964e880b30fc38e86eb129e10142178431244256b468494ab1a0d49468708405085e10c491085a890af494479a4737897652e228fcc3f186a1d3c27b87230a6e1d8c38e832f0dfa1ba437392ab2592) (ReplayFast.packedGroup 6 0x3214374874513d928062da85b718ee17e463f49ff96fa0bac5a749fd8d7a37fa4f6c5b50b6e31dc63f85f9224927962da85bb0532271612b821e934f03a40f149979aea44fa4bec5a703cd25e63a38473237525ce2da85b70dd2189c12a874712a711cc31544418c9e195c03a813d0882134a491c95311f1242e8de8cf4851709941454909953a2a3c2fd8a9491531534984489f952a2a742fe8a9a912f036c0a4819303b12236353922e910b000c887487581e2555242ac4490c064d5445e409981320682423c579101f2dbc1758b42901341242d190f2900f412487b85a521e51fdeadf83b88fcf00b4119844a8fcb1914a6a47e38dd61d0a3cdd3630df51e26311862500f11dee824819303123e749bc901e8ecf2ce404e8a368ec73cc426390e68e9b1bfcb4c47398d4a013c024848309a51cde75e9019031a3e5a39ac71324a91c8e23584ce8e370f4c9658807067d1c5e01e94648e031c4c88746fd8096013c29846db8fb2077a34cc68b236918ee19386fa8c7325e44be80788c6702bc059867f0111187e26293688beb013ca4c45e98cbe1934b0e45e78792027495083c9256d171e85a8f830a0e430229bc67507aa1d82288c4832b6112061e2816f257111fe36f86d30db21b84319447d8b6e16d43164475a46a479496e44498cce1d82217c7112b8d102633787070ec10fee2fa85f3081211221a8c25b043d0cb604480ac86371c4408e833e862f04ac68e832c858b0f5caa6831f25b6263c9324283810e00ba113c003007a00ec1b040b58bea211c2f940038ec6000c61a80b505061c8c29b8227058a4aac45e88730e02162c45c8ade858b089c05a871b0b162b8a113c3170bc21d8c61a8283016a14dc8bd92b3044e0b14615866d0e461bf495686fd0e661c042fb966f18b50c5e38d8c5918be1d8c33686fd186a02d439182830a6e17eca0942c5816a16543b18c35050602d429b86fd0636000c94e8b12844f000c5f38c96818b180c2fd8c78816b031418b800306a20fec1fb8763044e2dbc00183f7016a000c45c87630cda1bf456f8bf72442294205acad707d6000c1fb869f016a30d43b186030cda0a0c19786fd255645d49ad88bf117a0bbc43e884f10e610bc9cd85c7006e0b1423a854108fa1b6c38042c58fee0b141348bee88eb011452d4227844e0d562c78aae844f089c2c78ac4844f19b41348c4c818b1d8c18b866d00060d441fd83f706aa582437e80c517da2b545b69221148d031661a82830ec60cbc37e84750c06089c4b98b690d2a30ac27c92ab117e22f443e887b109e21cc23e80c4844f1d8c61a8283000622e4336832f0dfa31d41138b6f15ae2fbc9108a48844f180c27c92ab117e22f443e887b109e21cc23e822716ea248c34780c4844f180c95588bd10e613e4427847d117e21ec43e8695044e265c0624475800622e418cd13718650c5e38d8317135226946288ae318fa5a9c61b858f18bd0c5e3b18c3500060d441fd83f705061c6c19786fd17f62b8c5bd88b91906199462f869b04d21d544d189a70bf61c842d8956b1846163c61b86af0906133c21988a90bca1504441888710ea227c44688b10b8e0c5c18c847f090249c4713878886ab11d41aa8ad6885f106c30485c486ab160c3b18c3505060d5421780030a0744dc3be86a9186113b635191a886ab160c001871b06a911d62bb857b00060d5e89b8ad086ab44dc61b43518f02000a141cc3b15a6163c61d8ad30506000c1a8924917050d4689b800285071d8c622866d0dfa0a0c1f68175242a2912141c28317d50d368e1920686371c8c21b869911510a0e39780028457505c6204003987e000c623419b88da112a0b9c5b1226105c63aa9616800730fc38d8003165a0d5c38d8003187e30d40b985371a16150429f853302e216743b183551a5e19945048a0b06a21bf43758cdb281614a469684330e421a3c2f28883110a221c43a88971162562c2e386c10d7e49c412280e52a7105ce0b8859d187e000c38d8d1909f248ac5968a0914160d546978351186a1d8c19786fd153e05b4ae48cb306ae336c0cd81731162449c3808d0b0e424b4c69641738cca16c443e85c50b8e106c0b9419b89f218e434785651a5a21949698873224e342a0b9c87b02da13e436086bf04860394277884510861f843cb89e90506073c08d88890a1a120442a91eb0fa2066a0b8cc3f00061c6c23a8d1880071d8c955835506a230fc61a88bd10e6449c0b8800316520c6c691857b1a29000e61a80030dba1b6c0b885e90ec619b41a886fd117e21f42e2841b2a0600d445e8873224e22dc430884f06aa30fc38e87170a0618e434686930d2a11f411596092c321cdc39c817307820d34b1d85110c3e13b468085e70ac9187e689857b164d13b622392f90bea0954318847321e243a427694968a231a4c31d87630cda30fc37e969319aa2dcc3bd8c0107d61d9a115c6950d2618e461f822b0aca179c2888afb25a62c9a288c6390aca05a434a8c3f02ea14449698b91262e302a2f3cc3f161a341c5c6817516e63012115cc3f04563402281cc35117e21ec1a887630cda140c36086bf01ca21f4a81824300061b6c37e85c5083600d445e8873116e213c3a78c3f0b620cbc23e85e70f2a1f8c141879108f64942141c243050607cc1054503986a000c36d817106a222f44399127109e)) (q (ReplayFast.packedGroup 6 0x4d9217ac07d05e9351e25d85812bc926c64d889de9a6b1fb43d64d2d89ee143a695c0ed26fd348e076816503c527f672889fd1c81346e28a8c289a27344c28a85191b21344e71a851d1b29341e0ab930299e7012c084828299e313142638e3299db4d9c04f452d8dea012c027852c99bb01249674387847e0e1a463c5b50b6e231a66dc101230d2396472912a981701246054cd793d23192141c5bb0b7200e4141488b84a20b2c445480d8fae20340a58df299ab0aac1ef4cc58cde4fd2659c2cf24f532ae076913e992f03a489f4c9582c6549a63ec6f70dd227941af8bde98f705141704c79853e0c2263ac085015931be2fd8cf28d831b048bf8448989b1ba43a2874702c21e22622c6570c8e508c259945b015925e62da85b70dd225e43a24c3580e6078a60ec0e926fd302e01d85bb0b720234081802e944b56ecabc8a24972305948f44b8d971a0f4c1e28c12971b2a7c1e38a3e96f7380c6e1819518f649bc6b849ff93fe3212593cdc91b7e178c6e849b193623942500c66d0e0e52d495549b19bee178c71b497386963c22458ce511c5e17046f4449d97fa127464548ab8e1a28020aac973164e25cc327864702aa1b321a0d2f52c164faa0aac9730682188c2fb85b518ee05540088b4f0ce226b44d885bb0dd2484c10f86470ee20f044558bad11621e248888c1c91571ba437b838f11560d8252dd45b2255247648d891d0f11265e2398392915729c450245c5988a11060c981891ad50e4e12f847c868311041a08b2712e50d062da8c7702aa00445a786710b6e2e34374825f0c5a01d42398341251230946308c472d42295a1a0cc6d22ba50fa0aac5b50b6e05541c08c77191631fc336870706820f041c98c890b8a1d821c9c3410782322c2da8c770cda26b44d888ab02aa2dec4b9864f0c8e0e3c1c98789175a1b34458c2e5060a0c045a78b7d04124bd413291ce868326b464589b10b6a31dc455815512e622c4676838f07261e245d68341060a2e421a0c15511620e3c5d688ab0e8233b464585b518ee0e0432c864705522d3c1a0910c9163322c2da8c770e0e19b42db8c7f02aa0e0464492ad24e122ae64588ab02aa2dec2da8c77169e22c45f88a5a916316dc63f85b518ee22ac61a815507021bdc2dd86e9071e0e2c644821f06c649c41e0966491572dec61a85b50dd231dc45588b107ae446c101966c916325cc0aa8a5716f630d46be864f0c8e2fc45d689972676374470b81931a8e302c36548ab986a05541c08b7b0dee16d42db86e918ee31fc626838f191249c445888ab10fa1e2ca81920704060f041b14c4d97fa2decb3383e31c2d30d60aa8c3516f60d2c5f88de70b6a31dc5d68209169e51046db8ae5132e44846e881a51b3130d65bd86590dee385c61a8c4d1a360ef4645966717f931365bd815517e2379c70b86590c8e313261acb7b1c2e055432c8647069e322c6f38c35189b351c1578289169d30d64d886590dee49bc1de849d17f9302e077829f29b60f8498b955497cf34fc70784951c2528063368c6e8bff17fc6bf45c5a4ee49c20aacae518ea4d7c37b837914ae05543748c4d06c230d42e28be719922dec4b98c0b07ca2ff41fe8a0102d60b549378d831aa206b46cf4c7582aa1bdc374952d1899316612a8236989b26b40aa8c350b8a2f9c6648b7b0cb2191c5d683e307d20aac5728c0b224231346d281092879313652b8c3f82da3182605c6f70b6e16ec1bc935f07560fd411b82551ba236640d28db697cf1bdc2da86e906ba31dc6058c8a8b8b055450285c50dd21bdc1ae912114da2eb22e2ca0502aa2dec1e08c3f053e2f9c1eb91210b8a2eb2622d2011ad9171632b85b50c8e16e470485c5153e311452f9489096531162da8a8f0cda1c2c6378a748b8b195c2da864718ee322c3368707250222fc43e85c5082212cc6128c6f188d2f9e4b98c3f02aa2f9a61fca0502aa1bdc374952d07d130d62208a051847055ca934bed85ba0ff2220c97306a3193c32386cc82ab25cc0aa8bdf28ae30d20aac03d199225cc37b85b50b761ba4611835f06a2281412b81550202087c602918705fa222c1bb8bed07fa4b540468441152f2b94372c6e518c10d4637b8c23040633245bd89730cb216d42dd8c3506a2096c54b83bd0b6a31dc6458bfd2a0621c445e849d240d30d632786470d91308e1a98b7b0dee16d43748c771c1a322a60ed21f1409302e32c864705522eb45c8cb91169d30162da85bb007a095c8ea821e97db281437b86e917be2794a84835e97cf1bdc17e8303053e222c500837697230f447184341917a200c45f887d0e0e19b41e882091bca17241a08507188d2e3663f85fb19112e0e67885fb19ed2dee4b985f7164f193c32386c6940b1bdc2db85bb06f222449af4a018cb2191c15582fd07f912e612d871708e612e24f6cd351b2612546c74973990a28047288973141632144f68393140a078c2da85b7242249ca52dcbad0412379a502c973190a28047288c6d0b6a16dc3138741141644a4a1f49738dee16d42db86e9140a189ca1d874712e611cc1bd8a5b164d2dd66f48dff050e3522593cc6d164e156a5b9cde91c160cdc6bf4b278c9e195c29284cf16272b942c18c3894b716dc2dc85b50c4e1ba43a3854d290e193c32b84cf2971282e2da85b7141301c4037862a833716dc2dc819a940b) (ReplayFast.packedGroup 6 0xb04a5e8d3d030619ec25b88e7086e36748fe8018886f34f416094bd215e12dc4dc866f030627ac47c84370e1a019c03285f72ce2459404e887f123a214c9778923253500668578baf00ca004c00c803f00d6032c4e1844b00a7014c79284bf1e4512de45c8182886f060c85788b913ad060e69e82c1297a2f5c857801900d201ac0c189d71366274489b929d1376273c225862b09ba17e445490e5086e271a0c1cd3d058252f48578baf00ca01a431c89331372280c47c818312360c2c17584b6830742bc31c89eb058237c4a0d8923030518e61608bd7002a0064034806b253a18ac454850123921c4c3ab877d0f02193ca3345e980064fb2160cd3d17ae2ebc0338065007601a403582c11262234c31c863111de249c2b396530bd224a448f830b121a04746bc8f7891df2ebc31c892f125624a43018665007600fca9d9671083a06347c64639975e42bc45c8932858342bc1608a0711720b0447b803b007e274c31c8df1129a04742f49687136d17a63448baf00ca00e401e80690ace17a46f24639858223dc64089d300d201ac5eb8631175e019401e803f0616246417584b7136e159c84d908d0b82414a25bc039007e3592160c639215e26b41609653096e10744b744b780ca0b049778baf00d222e4185806b17ae18c45d780650026005c01f8069226e032c94e823711de41e484782bb1e4d0b065eb84b7117210743378baf00ca00ec01c8013002e00fc034806b0c6244dc065929d046e23bc8b28f8d1c5a3adc79390d920f221dc47a88f309220b04a5b48ef8c0617ec4fd44b78efa25bc3298645007200fc2b384b691d704742b38f9a8c871d4c32146c98cf61a8c36448e7a15e26e420e89d691b32f5c01d803d05d623644f7894304123d8c47789ca91b32f5c01d803d11b227dc4a682091ec636f44e948d997ae00e401f94bd11ce23ac104893f11b2359449d48eb807600e44a288f1139a26d408e809d1ccd239e01d8039007a00fc74d904f1ec6239c04e88eb11e1239e47389b291d7107404e88ea9c13139c8284e07831a3fea2eec87b007a00fcae685dd0cc65432199c03b007a0ccc19a8f6a9c0700ec01e905b06723dfa6fdc67b1bef1c4c3b84df3866e3dea6f8cbaf00ca01a41ee830f2ad1176e01e803f0bb5379e5d78065007200f4034868b04e6379618782aa9bc72ebc490494989ce43ca479c8f3023a2522477c11d11dd239e473811d1275372620e8dc8929719b4384841d2aed23d64a5811d11e9374633d967e9b9709e41fa95249b9344348f291049b8319dc8db4dbfa73207a411a874127920dea6dec11d11ed36de021925a9b670824b3648b5a62e0c942ae8235116936b61048e9c9b4b199c3b24d95837a3b624b5cfe1263e3ed247ec16f02da23f20c1c96b11f200ec00a801302de060c7a7448f879e05bc2474d79807600e401e8e71050e3da26b8c68b0555359620e809d1d49355e7348f5703123d1269ecbd7131918e6033806500d201ac31c4227863a089a48bc66d0cea245a66ec07d01a633b4b404cdb8e1a491a659c44b0a6131d620e910497b7199c8ce4bd78e3259325e0c003063a57ca5d7d24922cd2e6e0279660941b529426095a4940b100402d883326f610e2007c5c1001e10824bdc25508da17bc31548ad96fa222e1f88b62901744dc94e844e8fbb4cc400194548f7306940a18bae8ddf28340ec42778eae1d6c1f14159852a4a92029c4c7098a434a028c05102b209dc02980d1227d09de68d84110cae191c257946b1c7a03646b2420d8b4e07b20f2ca6d0bfe07920f8c29f07d107965e08589177d014e502805102b200e4068864f0cae1bdc37785b70dd2014c04281dd26c2031c0f881e5220e059409b923b099d07c632786570c8e16dc2dc85a704ee133ca9a844c80a72e6c6ab80d91bf501460ac80510dea1bdc2da85bb00a601446e5805101a203640728d551b8232cc6b840539b9603640728d551b8202140ee92d7267a044c140820d00a236f44458dbf03e2014c068832f0fba4cfa106cf091409077601c85bb0b7233720accd4901be3902028c97b1b2a038c02880d11a3610442da85b70b761ba401c933d17b631d46f18049010a222c70991871be203d410685c11c7e202c4568dad17ae336c6d28db31af2387c3dc8339035220440ee911f1c0e4ed40ac48ad8b7616d499e8de324de35e469e828111592f5e0718d951a3616ec2da933d1bc608342e08e3f17b6222c0248039010a461c06886f50dee044c1bf825f00721bd42db85b9059e2f5ca43913b02c214aa405c0e30b7636542da933d1bc62f6c4458df103e2021440547dda77e1f726d9ce13007236ca106c0e30b7636542da933d1bc62f6c4458df103e20214106880b90161f726d9ccf319b628bc6bc8339023d202e02980d1277d08360f88053041a0a04a16438590160e126d2c2cf018d366620084388fd71fac0974d9581c2038c6fd4d9388ae46ba6c8c45b235d363e0758cb29b070624a3b4d7d9b66061c6bd4d419b66062c70a4cdb8096336a637c46309de475c2a14bdb81c635025ebc64f0cae133c1024a6f8b6e2f5c5378c6f0c062f6a6bac0ff184135c644586f706fd346e7178df90c9e195c37a85b5129e14a42678e371c82392425f8d1a94df16dc5378bd6918f231c63443938c9e16d432385b70c4e0e4c3664d6b8282))) (q (q (ReplayFast.packedGroup 6 0x27ac1338b12975f52f401880331bf60f044bb896d11c225fc33b930d140605bc589c71112ae0f6449b4a898cee4c4a503c3050d9d280e018803726264a344f54a0194e20d824fdc5d3204927de01a8037140127c60188037262509ee18a84f90e22567413d833e93df00d401b870f0b911b5e3e684f9109e567236ac6d70daa00c4019816f034251643e549eb89f25672009c01318991e2600987888beb004c2fa479b80261e6a4ebc0132651274e009966293a3004c9b149cf802654ca4e6c01328050c8e00983228303004c0c049cb8026511a4e3c01325a9270e00993429377004c98349b9802648da13fc01304fd1036009840c936f004c88849b5802647824d9c01323f126b600991d09133004c44c49a58026467a4d0c0132321266e0099142932b004c89d402f802600ba03cc01300f126363ad817e930f08f41248f0a84eb0ab413a827302f526061d583e292e315342d446b18d621aa411b496f9b4e1dc24b2c70d234d258e38693f292b31c248fd491b8006246a48bc695122d23de02388f68f7303fc3dc400f848e003a247c70f091d0a1631b828492231c1c488494d8e1248824a2c6f1056d250e3ad92b491170fcc44543fb8ca60fea31dc5bb0c7524fe386929a927719bcb3849398cde4a62499c6ff2d2d0cf6388833c90c71c2443149318cde4fda497c4551b3122d61fa88b4847708eca4e492d89fa587a495c5672a7924a60699680924f0ca4ae1492380064b121aec00306b90d8e001836286bf000c1af43458dce1ba437583449243057c0b0874a923f1c34a82491d8eaa556a48dc31d151124660018bb8922f19ac9fd49158cfa595a488c74f25911ff639287fc8c6b1c2431a490d80064fa219ec31506791876385861c8c7b1d4c31e475f8ea6564a38ec71d2ac102866538d1a802b004c239825f23a100169db85a319fe1d7a000c495000a1e84050800100160052480c407291123f647c85ef247523e60018e3a91ef038c6c940fd838e050407b851d087203f247ac8f515c523ce479903f03963c0a47acac507962a82479c1b7036a3c821e8c3d507a228d2478cb1311df16142c08ad08eff1dfc1ea83d31665239e343914491c73f540dc8f3491bf492c26894e527512366b37923f0cfa120c35285b90b6e346ca43841109a65404a118d3105fa4b5a469c1390a55230e16394c09103004cb37923f04be1a942419219099e576c075846d22761ba437a847d0aa6487c295485582c24e7a1b0c00306c120fe0099161234920ae25d8d472bca15dc58b47dd861e0c44159828126e11dfe9998a2c88731eac41780b9001610e23afc1b503b51b7601880d30f0d1b2624683ff08511b0e1c883768cc70424440463980e201bc31745dd80261d0c91282612545176e1be92e906f113262c9859916090e7606d8d82869b117423290d4861700cc0188e62856f05843ee4227871e000c192925d06c20f5c8a642099f0e064c75841eb8d1609d405482aa819700d498d406b828e04c2034c689054e0ab40fd822080cf004c03c818104be1d12032c6790c36537201fc37911220dea01ec18d23d900ee12184c5057602ec3d487e9293900663849169284d005601b849508ba20aa009c013044e42bc4d680151342006436e8721007a26541f591c480330e0400a801317820f044d0801900761c1c0338855133500f60098bc1078207ac4ac8baf124209a400c803b069a0e7201dc1eb12b2004c01f803b257e263201dc013007a00fc01d93b1131900ee488803b002638e400c83cb1bc600640098003131a268433c86ff13361d8434a82eb0bba22fa01dc019002600f401f86632762245a00bcecb1eda0b0c7ba40159c72004e00a89a5002625bc00b8911175e248449c803b0bee176c18594ed131900ee033899b1bc6004c49c80150d2a26944b7870b0cce005c48883d105d61b0200bcbaf00ca01a4033830f002a379c0354013841225c46f1830b003219a449c874f0e161d7c26e86690d3e11dc032820922ce004c5d780cb1272005c03488bf116e20fc43d86c30d7e17dc01d84c91abe10cc46195d3056a08dc787403b89ba19a401d803d057a0adc15d88c31bde38746bb8de106d60cdc70244b78cbe12ca21bc2eb29f5082610491668667199cafd430b80ce266a104c06713360064a078939175e248433383eb25e60fdc4ac406b87c655a2033d0af117226b200cc9a5002b006400a8bc0803324e400a8067007a01a41978019041201ac82f8337072e4282035c019065e019c034806a84130064197801500ce00ec0348f8700d70e5c0354019865e006403280151bf61c4c3b88687175e01a4344830b17ae00f4490898d133624444b7820905d6382200cc065002a37ec5d780690e261dc4344830b0e56006449689f111b22452035c3331c05005621b801522ce2f5c034806b1c7222e43184437802a38e48b38015175e0f746c086c9086e2f5c4d08921131a03144cd891105d6427a21bd1c52ae60dac11342c18ede1a241ef4015802a07ae8b383f70f02459a01cc32506fd005601c8901002600540bd806700ca00640f589390582259446f896303a623f47f342c180ce019400c81eb00262ebc0638981130e238c0e9803b007a05d47ec8f3f1dce0cdc7ee836d0307071c7d0403980d22ebc0329167007200f43bf8783061e191432a8cd48033) (ReplayFast.packedGroup 6 0x1e8ca454d2781c6425a300c60d0c0e18046934ac980922b226f3cde51bce06cc0d78ed69d0f492489b932a9d0b3a1487a845b21cd3a16232845721d93a0e78a93691d513a0678a93972129036e74080db01c63a9a740ce8f01be40aa72bce571df2034c7474e7789ce13845734e739e6206b47e94e69829e050c79d4e658092039c03c4bb581aa3cc2453cbb5114e3c4a72dc25704ba0d8272bc0db01aa396a72acae10c062b6a360c6670dfe1b02724c6490cb612d259ed2070e0e4d4249bc937167938fe1758b789c7b030c0794e3b828a3cf271cd019208a38de0d28fd29c6b13746164e3381ae3bfa234c04f08d201e26b4c0ff037a35a2718c4e509d6306a717c14903b10a1e1438b469c5b01047704e2b81ae037472b4ced99da51ba099c0f7026538a617691b09b233f5c0d68f3696e3011c6c84b45968a0bac5b84e2785720af47644e258cfa46d270fc715222d3876235852502b6158270bc16528f538563dd8ce89c1f167472787570ad93836378815702ca14aa705c45d1c4938263238657096524be2609397279a24ba703ce071c12092c11e90709c13381c835824120fd381e11f824d049241b2702d073047a420267fc1d919fe02da701c24d2b6937c6192827e911f355c0cb888e9bdf063c0c88e629aaf3a046ab4de79f4e3f840d68eee9bcb37940df81a903763b626f2c96b034e069476f40078576001a6f0c52306e136f60c481871ce9131e73b8e871cc23954742845501fb131c07e4d95946e28440ba8a488307060c0e08d948307060c773497795762e8c0e98a2c88b311644bb4d999cb63b2c0c68eea9a7b115c25f80fc92ff559437d4977898e34f2211c1e7297a44dc38987571bc2169c45c877d0f024a743a387430c8a193c89f8dcd0ee201c406880ed01d20d9c504836d25863e2437d923b0b7a4a7c6f38c151bca36646de897f12ee12542118eba9bcb379486d4de780a6364c6f2d0f11f2e3f4c21190e69bc31c4c6f04de3a1e63b0424a90e09bc3596c3b74dbd9e5240547c78fd1029a0b826cccebf092a437a6c9c4c5097e3cba6c1c2450492415a000c45d000131ee76a8f91098e3dfc76a8f4f18f63cf26c0ce071d5135e62a685ac9aef1c449874d75800616dc9c24d659342451a6afc26f0b6a1a14330434780060d1a6a3c6ad25c134f606980fc887710044108825274e10ea698c0ff08c635d4b0c81469a030934019814b273933ee56a87c595ca162456b42cd8a3653843e2907c853b07e4166804d08e2174c8a6829d1342513a66ec1650ab533563a793de994f3d1c7f081931d05313680c85a31fcd312e323876e959b28945664c07a016403424a8e82961f06340c48f58959303ac03c47b99ec23d3c73a87b91e7928e651c8a1d161e2b2251ccc4b147205b46034c4b82d605d453e457d8afa312a48ec5d327e11aee025804d06f919ae04e866b04ce11e4ac2816f10ce21ac41c87f3118a126c14686bb123930c6026825500f12f5e18a84f902de516419e4bc1a66249aa5dcc70d2232552a542c70d0e222f62530c5890b1a298226dc4e709b629a2532ca8514ba13745324b138a32051a586cffb20322c1635e90208aff0f24589457d8afa16142bf857b1a0115f62be8b170aea2c322bec57d0af22c125d7c5a30b4243c25b3d5df0e85205e27c881695e333ec2c285810afa2bc2589c2670cee190a503c09d11b305b4986448f823a123a440c88111b2588a501cf9d266243da4fbc003071e1d124f8c71323e127ae01680290a01275e18e838f06c12726081817c934713e423c841d25ba267c43f859f107612624cfc41d248a4b724c9c3cf023a0274986498b8ea654ba171c6ad04f20fd411a9317116a0b6c04682e292ff3f4c24a8e7c92ef39d424a8f9692db096c130836092d3030c17d963884e31844b02421384e2084a3dcc1890f71259e12e8259054d051e0a3854723ea01aa4b0c0df2915257e0df8cdc86ab2dbc1aa8b7d0b222aba1aad13706aa2da249ec64b0ca612940449480926f307c1758b668fd716d438a86fa801b1c9456e40098d0a5372003c23d001a1ea405b800700121faa49ac25706b924ae30989218e2a1d1219ec84d10021c4408e833d27de143246fc92b129e237a281d29d0a06163c56e4913a26e30c2487d29d15b923a60a98e2891c3093cad148dda22a51ba46bc6ab2b56465c11988cd1372122c88448cd8d5656ac4eb483d8ea659a238dc031006a00dc0198f691cca12a47b344278e161c6a13dc27b133e109c4bf46758a9a48b2213c031006623844fb898b11ae109c4b688dd107a1f440d0816d11fd109e4fb898b11ae109c4bb8709252627aa213c715119a00c401986670cea266448780650c36109c10c86cf140e0a6c14c8079124239a246ec67313e1235e47083d3079a0f5449b8957058a243a2f1d06920c6178c82646d78e1227ac94896208dab186c4a3427b9326268c4cf8713297a2c4c474890f0d124bbca0d877112fe0f0401a80330daa237413d88d68dab0f0401880350daa257c49a89390e22259c501866912d2019430d82990d9d1b56018803302de1b5436b81a091d32c4c3898031006a00cc489868925de506c3b8893d12c20f0418a88e9139205bc36a9598962725dc5d794bd133225b44bf866b006200d401b8753127211e4989898b106e20d4891884f296e)) (q (ReplayFast.packedGroup 6 0x31ee0c9873b02ca549c80585a71f452bae0e08f30898f06c47d74193832644dc7ac419395d63a542d385550efa193c94e91371e1649243c087590d6e3d8c7d480d101d634cc63d946723e64a7c6de84c703263d3a63dca651cde31ec6c9900d20a93d8e5758e950b4e1df432780db1a661ee274ad1371ec63a547e0c88f1eb13a5689b924926561df43278d331d293ea62ab85551f813d8e3be86452cfe3d8a74ace8911c63ea2744d01f1f3a06347604aeba26e376c3be864f2492116c2b984231a6603340c18aeb142239be7378f491d123f8a737ce951d1206247374e959d2a3d6a22dcddb226e488c22d507d876605fa83dc1e708b541e61e483cd169941ceaa8903a9d6f3ed40c98fac9b23399c6c88eb70d7a39ca838c7eb1309409e9b780ef1f4529b65368a2c9e27064c7544007a05e3c0c7de8007204d39ce739904491ef3af40c98f9688b7412476090f31e263e7222ac8f72722116c22a506d8d7a436a835cb0d1cce50d47d64f91853e3e42812d0251f39419e258868724fe12d4242842ca0c7060c7d4439d8fa61f5466689e926960e7472f505995762b4c56b8bd71589415691c920f05c23f9a829c6bd1e6d41460c381952011413e81d8fe7031e3d8214bc68b052e19827e2c14102963f127c7c56d1f453dd67338b0d1eea061c7c7504d8a021faa81bc4b127761a2c77f82ab090a4dd47d14e2b81c238aa812d049030e407a3dcc7b9204a47ba815c18d031e3ac2814c68b055940963dc900d830e3f5e0c98e8c9edb3f5c7e186bd1fa533fe35e90d0914f229c67f4bb5a12e41ec8538fd31e62035c7b64179a08a3efc80c8fd31e622ed40a180ff010605e40ec4e358e264bea60dce351835402e66e842308e615a47d15003a8ce1d127eec0ef22e63f6603080669f83019c030830e8ee71c4c3b94fbf9e6240640dc8fd291c7238c80f4fbb859e44ca509c0ef00cd2526509894914393ede7338b0d034a38e475286bd1fad3e160c581871f0906be0d78fe71f7a06ec81f4fb59d523b0c35e8ebc835f3ed480881af1f5d3ed60d492849f634924066456180c6017c2b04fad9f5a3dea6f2ce8b1bca4eba7d6cf9f0d7a3e5a7d4ca151436161c50c4fa780060d2c3a24fa3a1e6427435e90f89f430a7caa04893a13a1af472693db21f1060e0c181ab1dee06b47d747c7a492224a0bcc7c702f13e5635b85b70b6a254c4fe48d59dee3a3446a8fae9f2703ac0334f9186120fe41f24f798d6e0fa41f292af110a0c7c2db8f789f1f3dec35e8f9e9d4b3a947fd4f8da08a3e5c0c390189f032b3c2738ad89a6f34dc8244f7993fa25b43154f75961a399c0c38f969ec74bfc1f14f538c3201e2747cf7b030e3fea733d139205d2c86a7a91d302fa26945904a238bde0dea50bca171ec6399c0cb8f72942f40a474781991ea51ca650f8a19142e28543948a229edb05140034f638326065475144b78c9a12da6fccdf91ec526264c481e092830b7c4a084b69ed7121c04b4f6998620b540794f6787d2468a744c18703263a227b1c6470cae12ba7acca491486161c5234f3b949613845214f3987560f92793ca2705d628aa792c31d06bd0c8e191835e9cef3eec0de8fe495d739dc57584dd15e5187651b8a2b145a187452a4f138326136a639c04318e526fe92489be88b723dc22d93909e1f11bca674de580ee3792745c07100da157a738c4730c5e3796039855e9aaf3bac6f28d569cd3537c98c855e9bdf11bc20394a29acf115c23290928d6307e43584d57836239a2149c2a1052534de7458f4b031239c2699c15b1d2d223e4478d571bde359c79f45c5958a0f3457144418b8a34e42208d33030e34da786c25f1591334656e85f915b532761e283d317f50a5614a82a30cc132366468cd1191a137464e4e978eb246b2719cf81030e400a606c64b181932863229606974b32845d28f5c994340dc0cb81951ce12e96aa98e96951b180c2fe8ca08f3f1adc3cf4a659c662e9226dc6b714ca136c2708a588f3f1e7c5464f0b88d6113a74ac18d1d293bfe34584b49c7f03cca2d4b4b9c7e2d2a76dc64b2b512f4e35b96510c062f4a22dc46108b6434a769c667281a1c2c2244389829e0e2274dc047008a01047864e6d85320c22716c6812a2932e60198037006239b21b9c37327063b6a06dc0db1dfd1156872845521b131ce0238e2c974b3a6c79c81451ea92bae73b8aea8c032e9465c8c728b9f1adc31385cf0c0241fc2e78ed281b7038406d4eff81b6039406e8e949df32abc1758aa09dd706ac0d88fac9dcf06f47db4de58d7a37926f3c4d108d63b9a590c08d09a92c7627084e7182913a62748b210bfa2c721a6c457069925ae6f3896a89d3180c2744ba58c062e9271bd2491a75379671b8de49da3010c7684ee78d5e3b8626a8edf89a2122422648f781c6076c3eb87d90f2e23dc1a64de583623ea2453c0e1114d25ae4b58de51dce07147d04cff99fe229a734c1ab1f4538ce0a48e6899ff039471945cf8496090c12485cf20b1235603e81ad22b233fc3ea82eb11a93b4e2e78ed29db716ec37d4ed9804e11322e7c2390b9e381a769c245049a415236ec6dd199a02ea768c04500823b6a765c04d04a201e2764cfbf092a3f0275bd02f1e2a06b47e14ea5a05e06947e14e9d829605348544bb581c62ed274dc14b029205047d847a38f6e) (ReplayFast.packedGroup 6 0x21c813810f29ea26e49eb4893931a1cd46fc873b1f1d13361d38d23099a4124879901f03563e02266c3a71a46224c4c484c70a4a133407384d093130e9c691902510122872449d02526c226240c18d6711e61d6444990f2931340944c44df99bf2548a4c4ca15143615dc50e43a7874e42ac0f3909d04923e740a58ec101ba00c487990491012576471889889c9334f40bf43a78e6a12c47248df90aa240dc7bc83e90df20e9c1b04df3a0ae39a46f990809e1744dcaec8eeb94ae3b2e5088eb78b22292274fcad115b222b62bb8ad6911722b444583ed17f90a5e02585230f35022604482969c5f148caf8480d8e823e8a26fc4df23610b5e7cb90a720ca2034717426387ba4b5a102c08501ce399410292d7226a0b5c1314c4b8dd2312a74dc757056d1d963b287092c053a5ea778fa29cf3292c524857914ad253e4c2894f09fa14c2739d29f28fa14c2738c46f295102f615e80bc85e349fcabd8fa2817b035c05e91e705e123767608f9d1e6a3f5446e889a9cd33f0c6b58f7a9caf184cac7844a9bcf13442498de58cae193c26a4d3d8eb64b622c0cd3d0aee160463048478d6e2d1442389fe9b23226c3dd87d31c5d359e52b8a430b02292a69ed643187134ce871906d21210e2607082490711235615d8e9e873b23541ce81d899533c0c9b48e98994b359c3ed4c73a12e12fc84a47a381be1e8a14bc29722552a3693f846f20ce5742531d0f31f3a3cd4875909d1faa035c69e4a61951a2984531859314ed2a3653d8a830b0e29aa30eca8d0c39306e9b08d3b28d64b5c2419626963b16e42db86570c9e5a3a52ccfdb1fca1af47f14a1794ae29242c48a4694070bec17c807884332c7460d4009843200220ffc02503fe22ba263c4c71fce06f47de44c78356131a436d0491d82062480f461d9952329206ac18301a911566f1876314b1064e3be81930c9e1d6415b4193a26e492435b861d1cd21adc94e81931406285c0ad8e570f0204f430e8e7100564f949ab9249040a3c2c453886d1f5a399c63d803302920db41ba8e071d3611542ce830c90db187450b8e5726ae1adc94e8e711ee918765018193142e056c72b8781027a00ac9f2810b021a008c014935707d6492410286b7253a3c2c3ac877d0fd6193c9ec8d3300061c4c39f872f06ea3a6c6c880ef015a4cf4187886d04724eb42ce861d24fa31ca6c8ce9518f7399c0d58b0c98e73a148278e7920a231ea575caeb2031285e74b86b7032636446f29249253a34ec6f38f0b091a03bc72b94ad061e1c6c11c825f04ba29949d6859d18e639cc7428a169cf3285c7c64e3788e645526f2cd911c6e1adc6f24e379b221adc0c98e370efa19140c98a031b223e846fb85729ca706d40d88ee49c6f155c92480ef061e09747294d919cae064c73c8e971c6e4a7435b8e711b2139e689b819326c21df43278e570eb239e475b8d911d2d3ade043873b2a453a5e0c9929d226e3c2c9b08e958ec62b4273cd13703264d8472b8183142244dc0c993611cae4a7478581831b27364c5684e779d1e40ba6c9cd931f19280e0c98e571cee44dc3be864f0f02021c299817d02fe4b0c088888514063d6273bce57226e40947ac4e579a46064a3b1cd930ec5394e92485551f523b2c70bc6ed06f52ed67df8bb49b7b0f941f182a506c1280e8248a03032a431250bcd932a72038c06c8f028fbb03640728f1481ab1adc274904b1e6e3b0c06a87dc93e3009c21641a5a03e3f540d2904892433ef40e38f0283c33c540e5908883271adc0c98de503c11ca67758e7683c344dc0f081931d163ec20f0c92101b6064c94e86b71bce3c2c394815b29a21e041b68cb906ea3a6c1868e710abe16747338fad080e381c229814903c11ca694e81930d6e39c494e8de71242064c2038d910e5124860c986b182ca3a2c0f1445b81ba037c84b4209841240ea203ceb71ccd0b068f98dbd1fae3d3a10bc2c107c5064e0c9925d0efa193c0c98759042e4f141c789d7074f0d1c2038920842f064c92486b7042e39b44eb42178f024b0c3be864f0326000c22d85571d2e1cbc35b929d0c8a19542aa821707ca108c06d859d065e0e9c00187450efa275c18e837b04b61ac210bc00305560d2410b821b0c561d1222dc56b08b50e9e3a08fb720d5064e1d386b7226e1df40c993c51f6611bc70b865524924c6418489f1284a095c56491a302fe223c83149f1874e064c35b877d278a11bc92493190ab652f439783e2924326149ba8920874f064c3be89f1074e44dc70b924924d23f024f8c9f103261df432a8645074e0ab489b93c51f66385c9248a1702fe418a4f8c1930efa195432283a7055a27c47b34a17942e394c77c43a78efa064c9e28e57249244dc3c083a71cf2376ca5e83e29cf344dc7d843a78eb20e9c0678027004641344c24e579f661df40c98e171cf23a540c14e2b9c56395a73cce951cf13ece3ac815b027a00ac086810b20e13a563be864f0f021d641d583e30e2641f4aae8e95130939e635b877d0326385c9d4846f0caa191494e92ff07c60f7c2b382ab1422156c7ba85d32871385e32986451cf2385c2594e798b4e4ea2729ce531cf23eca0c9d00b0325403623c8018a0171cbc0bf4e53aaa2065c0ca81b51ca53d8e0cb81951ce93a569c587eb2a3255fa63dc14f1efd064e89b81930e2631ec2b88d371eb1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149403c856d25a61d5c717910f0df64e0c1ef81e9015607ac06780f2800f131c04780cb0d6e11cc04a862b021e1cec1a387410aa6030473286b725a6001c508897b1b25030604780cb0d6e11cc04a862b021e0d1c3a08513091a036c969830a812b032c39d8095074e1494291825b00de0184087808f0ada1d5c71793d91bc2443c37d83df064e07ac4d08e310952030406482d791e620aa04ac0cb021e1cec04a839d017e060c16b439d810e100216bc10f012a032c39d83470e82095405f800794ca229c003856d14223a3c1ce82d71df22b6492488f085af0f0416b439d8782144477c82d7a5de0f6c82c40bf983615b204ac10f01961cec1a3874104b61c6c12a8239011e123416b80bf0802253c04a84b30eda15b205fc0db14ca1ee405f43479d3615b2185c7b9068d0b5e087808f00de0b5c2b6894f0eda12ca16bc48324610a5e7b08e991fce394c7de40c189a2120c26793c50d66497ca4440bf9da2060c06d8bb5000e137c1ce40a78802021c203408f8d06032c310873b0aa611cc087808f095239942ef82a514b6029c20080bf0a46149421280c0817f032c39d808f0c4211cc2a98683021e12a42ef82a514b6029c2008e6503060a5c2b68757017e3a520bcc183143a2854270857702f10a5e087856d0eae0adc50885111df239da047c6830196184c310873b0e8211cc08786b705ae148c29283a7084a023a060c5230ada1d5c717910f052e50bc1ef408f8aa6012c03c80f30ada1d5c14b80c1011d0b5e06584730c260b5c21e8621091a1cec3a085530a26036c203830b1c721ee479d443d9bbe25140158cb286170c2c1a344078802023471f4401931a548a1a3ca6501b6287450a84e1208a3e5c75e84011fa50b5e06586210e82154c239810f068e15b43ab82b7098e123401e84830d0612cc2e9871b0c42144c18582d6868f1cec2a98473131a274c9c580f3018205f2185c0db0f710b5e53280db119e234450e8df305ae01e42758e3d1c52283a05fc73b08e614841a38e56811f148c6f082970c7602fc04786b5107d00f6532830b208a40bc7b090331d323f9c7de89610492010c3d08e0b0f6a410c01e89fa873b060c1ce43a794fa1e021cece2b1d060e7465440cb819603862b5810e81970e9c5388fad080e4e8473381490066032c0ad95e11c3a1234289856308a658247338e0f0b464f3c84b90f521b6439c453824b01c1101e1d380cb1c3a056caf093c50be21df4538848d28a2488c35b85131cce101c21e96090b0a168c44f90f4887b2dc47334421831a2c321d3cf6d08420e9a21dc56d021d108608784a9091a032c28993a12c12399c0d881430086383c2d193cf212e43d486d88a70496118401b80e1235e439c3e0846b11362f747d643a781960e9a200ce9f112d0e9e7da8f6d0a2651449118e6701b606c4734945d1f5a101c6c840cb83ce032a102d0531e61032e0658e6681c3011c3c9805b104620cc20093a70879032e0658525021e3a5c28980e118f626341d391c90ae612344c68205279e198c47942059d0a3eb47da80db080e3c2c10290971dce4252102c0330e56092c35e90e7214e011c90540e1819614940878e970aa61544289856b1d0a3eb40a48033091a2dc425484a51a66038484b8c73213e425407185a308765602070c48d01c2081487a90ed0b4612fc5924205891a3a1412586bd1c86439c0238a0508021e1c3c984bb0ec620b441182051cca10f4210825904a6178a5b8ce851f5a05240198fb501b6101c7858b71212e31cc2d18ca49e1743d48768ee78b4651825b8c24b0d7a439c02391b08197399c7b681b11d2e3eb40198f6d0286010c289889b0f821eec5b88ee7212e427c07184650f0e032c120824d20ae41bc8408349054a4e8a773cb711eda144c74b8fad11361eec3e9814301b6101c0ed8ee38b46425a5b8cf6d0a26043c74b8fad11361eec3e987c10066050c0708ee31eda010c5b890f50ad612a42568e1f21c6526c1248243215a41a41a482a528392dc612586bd16e246bc87384611a6612a4a3e4ee382863ed420391589d3f1f4c3ea87bb13d2512c0984e979f4e4cc2734ce670a2631ec58681891eda1bbe0a180ff0dde04c2729c89b23c6522a718c5230a4a103c14b410f9c9a043a490ce531241215e82481b51e69069653895d8821f043c0d2815b1d2d12c6084932285e32a3425841a5821e06940b08e96834b043c17881a48f634e1c3d884db8f7604ca0d2c1e728a243cc0d2936f2bb23c2c26d41a5a04a06944a442f1821e51440f382f10d6e3e3c23994ef2af6393c7ea80730d0618bc42b84831e161aac0444857a1e6079c8248f3b1d3e40940d6885685e31adc17849d193a20de253ec7591bc1296652c86bd1dcd23be4778a870b2229f2477c57b0b0a2a0a415c82b2bca23bc57d4df98dfe4d6a000c0df000100160718004941b115c5064dd584a2462a6ddc7532b892cf63368b3c9acf19ec8fe44c98b1a132267fc141278d04ce0a08132927b1d04a46492d8cb624f2212c48508490026310800889131224496483f8d7620fa24fc669093d283606f8a0c9313407c0e190ce912737540d58dba901b41240d5901e834f3cd482481a7203d170e0d881b51dc5043e406810e899b33fc86543a786d259f2087ce4d021e393c15b410f874e1334043889326de01bc7ca85c3131a) (ReplayFast.packedGroup 6 0x20ac1a384478006069418581d8868f0fa41a38425087b012c0ec43ad8eb6532439c83ad04fd0c2e291910e85eb1d6cb114299853222e4163c00705e90a6617885530aa20b1c14c87131ba206945c8830b06060bf4182842507fa516c025840112d62412185c2f1058e0a646e88b910e2605fc1ef8e2f087a1c4c71785530aa206941858183088d0c2e0d28ad713060c2a223ca1102de313221ec5530aa206944ae806706020ff44b58ac48617019c4b5830107f90a6616382f10aa615441e0830b07ca0bf414c443b85fe0c0403c42998532109403289a912ba24947ef899086170c2c163442586060c1403c43e195960fbc55a42c7800e316c2bc82c685e30bc445c83e107db001c63343e185e222e40038adf068715ec62d42f185e20d0c1f083ed18a90f86178834307bb15e495d4343988e0f041a1867b1ba215ac91f8c6d07ba2c5c2c183e087bb15ec2bb8afa8687318429984f907ba349458d87090b1e334c91f834287bb15ec27c8533165a1c2497888bd109e142c2bb83dc880f4aec62a43ed8b0a2b5a1f0d0b1199d0c2e299830a87bb104457d89e3247e2c8c4b18aec874f19ec366439da78a1b321a1cc9f0ce61d8445e884f0a16104420e89e31a3d0c2e1e083e307ca322c36a8c77240e22f44278c4719161c246368a570ada318427c894b0aee142c6128c390822389217acc5b18ce15ec56f42f1800e5914163c00719090a8615e82f485270094b0d4219a65a3b0206ac3f316c9025613387fc8013303c59483ed1725001e35b8007001216dc4f280951c6e346c20886b7224a22c46564095800e00242a8855301aa279404a40d59a36104432b86470dd2508c7ec8c44812b390468d84110b6a16dc37486b70aa2154c0d291bb1bca22c4646400981aa44dc06a80090eae001c35b941f012a086414b8343053e0f748ed93310525086610c80090e26154c2a880d50eae001c15086b31ce212240d286b31bce134426a86f9009e122c3cd42a1800e002438980950d6e0c24150876e8433086404ac0d500121d5c00386b7012a0a5c1a191db0ad5025600385530aa200243b581a50eae1db4a0f80d50d6e0f041638de709a239b418486f9088e110c1ee83db05e210a42ef91bb20060252178c0090aa2154c3b58007034a0354268804f00ce01bc35b87570eda0b1c18483db0886111c2928e6d1fba120c25994a30e820ff42ed42c78ad6120c163851085af09a432140d58012001c35b941f01aa0b5c14b829f07ba4cc4178829285af00243ab82b701aa001ca0f82191f420a4e546839c84331cd400440d5800e1adc149834324920a4c00486b7000e0a5c1ee927526620a6414f876d0ed6507c06a82d722f2574410c90db208a3e5c853906521ea170447b833714610b5e23994ef29d2056c73985de81ab0a4c35b8007052e0d0c17c800905320f6c14f94510eda1daca0f8757091a0c2c8bc817f01aa0b5c91882c681ab3eec1648de12c6e03521a1d31929be158a185c25f08e638dca74830f0bbe12846a342938ad600243b580070aa615440d28757283e1adc14992490efa4a743c08c79278a457c9618de103063a52149c2930012001ca0f876b0aa615440d282d68527001c2a9855100121dac0d28757283e4b0c6f081ed830620aa0f5c1ed096906960248f928013002418581a5000e507c0f594db131a517405286b3074e133c149852106850e9e2418f0f0ae60e766f188092bb229720f5c56d101226247278a1d279e21b2004c30b034a1adc003941f09a211ac2928521088e110c1a182a1053e0a640f584830a2212cc98c894f2bc243fca5180090e82176a0d2c007283e0c2c35b9137073a03ac1678d8f102626f49e78dd5018e0ff412e9197004a0c942b6803f034a2034508439d8616001ca0f84bb0a264b0c268856d0a4a3cd47ea901f1ade41221bbc443005d0d1e02492532266280c1f0832511490d0e1f4888507c90c2e2b68007283e1adc18587590efa3e4415b93a920f50c2e4158809198d0a5e31494512382158a0f6c4852b1107ae2b98f352092433c76081b3129257640b0877a83d3199c8c08da483b3170c7dc41c583823bf2003c00713fa001c37b85b70d6e50ec6fe8a0b08e60d0c03c8c31087600440e2945d12da0f7c1d58376838b001c35b8473141650ec2db834318624d7c003843b002211cc35b943b141630c42da864f09721964538877d03da071496b82dd108e37fa0e2c44116ea289a0dcd07705720af478841798392072c772400783ce001a065c0cb1fe9043e89e83de81c33e2c75a818d2021036e6c08f7a81973a9c0c68f76807b00f405fc0bf037606fc77240bf9dee07147d7403d9e423f3c0dc9010800f00f4065800729de056c0b3928a811f192432d84b2807b043c2b586b70196001c23994ef00e618bc087803d17ba056c05f818328a212b4252843b0eae02242f586ab1b2605e201ec0cb021e001c2b586b708e653bc0ad8167027e55ec5ee848d007a131c2899609011e168c737400581060012064cf131ef503062d181da814f3b2473d408f81b6023c14b81d90fa61f543dd89e9014e3cf474f8e74814f226c7d789611cf902564798ac515762b9456e881d155d001e00380e0811f036c7e990450dde4062003c0cb0e76154c2398095014e023c06586b708e60254315873b0aa6043c003804b0a46)) (q (ReplayFast.packedGroup 6 0x1be44e342e1898a0b824f2c9e5032a553a4fdd34106f51d26511874886ef2e6c1bb84d0938714bc02789c293f31bac295499b9d5e266c80249f5806600d47a849f38e625702230c9fb13ea43bc23090d693c7011c02089e31e563c1c79189f91e59180630085ef0c71211e42389f293f7118c4fd4941a78a2502168c0ef05a2550a4fdc45d08ca43724fac45f08ce4362309c6131c3d16062c095e48c2f185c7a949f39c6640d24f3cd211b8927967a1818b1ea907fe0fc81fe934300444d04847908e062c0ca8f48908f3f8c0c78f5a907f211c41f49e3808e010478c49d388c61e624e8cffd1efa061c81849c59d9a061c7764137825a04ac99881369353118c2a3430d861a411a4d0c2730d123284606866082b303bc0ac93c2933706347c149919efe40040c68eaa93133dcc751818d1fe1260e0ae944892d71eaca3749618e4218f24aec18d2039253e8b68dc0888f4cdc2238b94901f203c62d42d78d2a0b5a33cc679198122ee64e8b95079a2eaa1e8c8bb07a20f4c59b451d8a2a14747e44905920a322a26ecc2b09ba3062175c2eb16d5252e69b83ab1d65245e04e8479122d252635292d724320e7234dc5b30d3620f24a2c02d089906062aa8180834322f4460884f0f9e35dc0d0841113e924961f4830913fe421a483c589189d24161e98bac91ef56e44eb44b58cfa12d2478c2fd0d4e59aa45dcbe5079e2d7216fc6ad05bd1fbe06f9538851b099c14687ef10c2447445d457f88f215fc1e485e491bb0f245a148d585d62db231fc3c5062a1c4431f466b879219aa3f6c3c517ad1e562c68c148bcb1b4c2f24189a0763ac40c490088eab29c416047339d8243140cc8f9c8c3326d42d6422f845e18642f9442f8dda0c4c21792bc844b08949a746c1ad461624b5245e58dbe1b64370863f0ac9138e3aa83150e224d4a25ec5f713ed112638f95ea886b16cc3a786670dfe17f439084490d8222fc45e888710f621ccad085e50d7e566c399823d086a138c25e81530f2a22243f6826904d608a2468d0b90a323f1a467d2e7056e4972463c61b00ca14ec3a5405781b2015c9a548a7aa620dfa145c3cf0515229630192f4913f430c28c8fcc8c7f1d5431f470b8e163352251c0b322564f0c251867d0117022c257489784ce4c82424c2792c59211e423818b031e3d7a423cf4d032a3f9241fd0071f0a40e2307c4650c1e2124279482b9afa373a40eca2f1b891ff635387b985fa543a3bfcf872076061c804477ba44e40ba39ac023015e21b238dcb4518cd0d866538b0f1d26061c735432187c60f94190821106c1148608e8fac86571484862427d81de0a6c52d420184fa0cac10046dd80821b72329c64b0ca61b1a383c6510cb61352143c28721051336266908888433eb42108fb48ddf1aec4e846d5847e0924837460188da45bc618453d9a36104470440c58c0231c40628c808a77096410e45358a7614f429a8bca8a772efc29d8bc6869f259c153834f072d17ae36a8baf0bd51b565d790468d6b1ba43a442879d2241741438eac8c1307ec4e2441b8c12106c59e466380fe020c72f45d38cc6174ca6b46638d4a1354a6b86151dbd192630a8c588c77133ca7184d08c43385c3a345f18e7a1bea2f5c59f2089178e7f38f03037e40fa2efc07d19d9174e23684d08b9b2bc46828b1b0b2a334a2e1d049032e3b02290d049032a3e72288ca9f07a228a2275c5cd042a464a270cb8d17320f345f244df8d66357a25ccb9714662a641e38a3a81ab01c4b2f400981aa0022245c0032709122638487070e162f0a242ce150fa50b7632682dc888f4cdc99c8b32887b0f4c5d1439b87362282200c77f14aa2d341e78baa87970f2c83c8b3907aa2fea1e5ca37144e0f2c52a43ed849646ba1f0c67f23410eb632586530d990e9e463912485eb1a9417a923e873b4b5c058808b09a90e4e5fb816f18b50d1e055809281ab0f841f880d486170c2c1a382b9057a39621a3c8d51cb90c2e185818d068e0ae415e8ee8868f3bbc15d8fec8617389c7b782bb1d9d0bc676a82bb1ee10b1e327864707261b1a01cc32500720de20f6c167237100e60b391dd1bae266c01c418588e61b3a049c67d0739019e04986f50dfa06140498c4b030a1544049944d0c9e195c32386e90aa615ac0f68067074d07b60038c6703da024a033d42300cd06960d286cc83db001c0f384d91ba50616049856d1c99024e0498007030a07b43898c671ba215ac1d688b92bc907b60498c3d012606140f682c7120e279ca0b859113e50b1e17885510aa606140f68425282e024c62a8533012607b495d82c685eb530c26942c787822c6c6868d250b1e2d5c27c870919a6498c45e884f0a1610444f18d1f083a327c2b68e24830b024c17885530aa207b40bf941f030a10941f283df0e2638bc0d2829983062b620c2c04b0092006c00e8907030a060a0f6c3ed01270a6416382f51ba215ac17887130cf60f6c1ec875b03da536ca7a91d31a7a100420694eb012612cc3628dee83db0a6416382f50e2637442b583ad11720bc4a0f85530aa2069418581ec85eb0b1c45c82f105320b1c1a3856d0aa61544a0f82f5087a111c1f4443d86061094564843c85eb0bd47d084bb0eb60adc2a985510a2612141f48003034a0c2c46e448586061094564804b11b90d1e2b68299058e0bc42a98551283e) (ReplayFast.packedGroup 6 0x344c4d8405180221bd437e805f00c6004c2af85ac8023014400881e680a3004405080e70c9e191c3638050801f003c3c940e78026265ca1f96088143004432786470d9a014600983a71c82168c6e940118026346c32785b50c8e16dc00880e70a7a01444cb86c71ca239046a480a1092a0692073c64f0022169c32b86f70b6a16ec073811328ba4cc4028933d01de0d748a7854b0e4605840ee41138022193c32380e700a216d42dd933d0dee0d8c00989970d8e004c0f68a6e81cf004432780130b6a191c2db811301ce1b3458b41138026193c37b864700a23e8414f89970ace1b1c5a683e880a3193c32386cd00262c6a008c1130ace16b4008932d00a2549c0098075058e18a2089c11316d9014632780130b6a191c2db86cd00a2189c0ea411382260a0c2d64113835a16b4076864f0efa055437a852b022649bc68d84110dee44fc1af805118fa0792089c5ad1a56044a0eec64f0efa29820d6c5ad01da07746cd81ac8507055c89641dd81da05744b988e5053e01420d6c0ed0226536c89f805082271bd4295864f0efa055437b85b70b72044c0ee8de508a2344c2648d1b082217fc65a41a58c3a328a0cdc5c5142105866e98e19031636e2028c0130c9e16d432385b70d9a189c4fe8ded1901004e1548cc905061ba41548745033611cc4bc82cd00a2004c72640518dee0d7c1ae81611809004e14182a912f20b3432380511a36104432b8bdf034a508c0098a6c834b0be414186e905521d140cd847312f20b34323877100a2193c37b85b70b7216742a685572d1a0694602842514260d7420081ac8553066c15484d70e82014468d84110b6a22c452642a9871e0a0c5ef82cd00a228b470c8d7f067237a2141c2cd03361bdc14182a906ba193c2da86470b6e1ba436681d70e890aa61c78283859a0d44141853d00a2196432386e90e8a515c1548a0514d90d465f8819b0e8227f41a880511a3610442da88b115150be632382cd0dd21dc42b941d583aa0be220ad3ad06210b360cd8067059a066a033c54d00cd0be632c86470556346c20885b516a10a0e0288d1b0b6a2e7a0eacd1b0822191c2dd825925a106b668d841117ce384c69f8d59141a38420cdd2e70dd21d1c78480511a3610442ff8a4480a30a0c0284127835a077a073c16101de0a7c472405180a210544fb819a80a3346c208841514ce049c360872b006e1bd432c86470b6e16e422080670dfa15442a981d5103a33cc02885310896379469d80e725ae399417c82392292517c5178259168a458c5bd4441824e0b36360864f0efa0b340aa4415824e1b043a08473088205842ad81270d82191c53e806716ca15b420a4441824e193c3be81550d8211040ea806705991106093864f0efa055423987410d821bd437b86e9059a019c37e8553103a0d7c509808728ae282a166cb1d15e1075e12d895283374cc4093c28303ae1b0409382cd1816110435a8d1b0822195c37a8647287e12cc6f2819b0a5254246898b07197e324c67889ed03623552220c1d710560b3609389e703ae1b0432786e90efa1d1c1a581370af9049e0eb81270dd21d1c22081d70d820b342b6482b871e4502220c1d712e610566a08dce859b191c3748011140a0d2c3b841d783ae0a0e36081e683af1b0468d86f50882075c51d8e4519e614ac6bd8dcf1b2e141c2d0851919bd075e0eb86c11a36104432b8647096615aa0ebc4410d821bd42db85b919e614ac0eb94872465075e37a8cf30a5650fc68d84110c9e195c2da81d7099e344c9b08d0313b6337c65f8415050633c407a8d611aba353c1668d6288831b043748441105615b4a1f801125ae1d0c6f28b5d033633c46164b5d9aa235540c38d4c8d83193c5ae877d02aa153458e86c096db346c2088b6c96bb1ba42d6874316ba1d1a5b6c6570c8e12cc2b84b5d82c6193c3238b5d227d208e1a482aa801f1f7c411800e96cf16446154127824e49ba517c04500863622505c64f0cb2191c3668a0b115d207640e8a2f1b3e063c6b649e79a42279c69c81911b3d2d96374898fa8ba263c3a34b5daa4e1b34505428d87920a32319c29b2801049e00e805f024d056607781590c652d464588b75168d2d3672d967488fb018c030847c968b2d146e181451b0d2d160a1814f1b15257675f895d1f312cf63518b0e8dab05b40b58bee8bc74c9c67f45cb8b961b3a0d9c6d51c0906a62f181b303523bda59bcef915bd2cce73e8faf164b063479e4b1b8b6a16dc58bc627018a39420eac1d51a7237140cc8d6c914f229c1bc4a658b86431251dcd451b9d27160b78ad68eff1dfc5328a3b1ec104a64e28efa819f40fc7c5818720210336067812901992c3e36793b30d992b2e36682f58d9e1a843164197aa02120c89782f48313065c0c449f98a5e27e4295804f16ce1772034d12300d107fe0ff823692d70f8c4b549e58ace1a1caaf428f979233ac5a88b8b051e32424e8c9e513a12a667e28e3a951b15349764a7d8e2637dc0338746832f065cb1a8fe6832f062c0cb8e8c938f14bc02789c692d722ec3bf486f8b3625ac4374a6fa24a2dcc5374a65a0a2063c7f34a5d84123d8c74c81991ec1296e2d190be9477062c7a74a33828a36da518c1b9211241bc1618f14944719347254a1d8d4a1f943664a0f8bde3162502c12d025601b4a4842a184920a824e3c52b13f2))) (q (q (ReplayFast.packedGroup 6 0x110637f871f2bd10cb633d87572512460c2b3966b0e320cb448a4229857608a469a89288873289451f43cd879a3b1c0e08f3e879b06d40d58ec4876b036426084388723163c2c88cd8869b05842d69137117204a60c981288523289451f84b3181105860b08cfa84f7177c56b422f8d5618e2113ca57043718245244161938a14b4630412982522c2c58a858715ed04a64ef8c4e811f176c2d685570a9a1d740b0808f0eb60c9439782b70252086c3a0873f07220be446f930b0fee04f42208f7505221fe43bf421b8a9a155c3978555043608bc52b875b056e04a410d872f0eba15c44828227124a1dfc52e82730d16463c25280ab059a1a3c31d422f8a9a155c3978555142e1d6c15b81290e5e1d742b882270efe29749818d3b095a50ac49083eb076a0b1c11791450599089e3ad82b702521cbc19283e90dd609cc1608659059a34ec14f86ab09a23dd439d923a84371cbc09ec8e51a2a34242c58b2882531d6c1c78226811f16b42a6808f071e4cc413d85db0b5a023c1c793310eba0f8c39f817f02c2155c2a688e5079a1d6489b88df0436223c9b0813c811f1d742d6857102c2155c2aa854d011e4cc4094827b83261112094c5db0b5a1d742a685550aae05842b8817f011e4cc41f1872b0b3a12e447283cd226e4a74405827b0252086e51089df14f104a63c083eb0eb2123439589d1111e211c9b084a90252010406c821b107e0d3412684f30c1e21143368e03029e3d5c08d89b08437198409ec18315bd023e31a875907fa246c9f088f707ca04f4152821b005610b40474635856e18d2472c90713b91bae98184eb930250aa113c325000627dc11389d711be24ac275463580060c744fb86eb119e237c4b683fd06424a744df41618b5a155c2aa854d02c20fd42ac9317260618d44724161a49205841c79331088b1d742224161a4921d740b09331088b111450b416182fe49243ae8161112633ea0b0c2b702c118d639f942a82c3000c18e89f70dd6233c46f8dbd02c10f36607800919ea2ca454d8b93079a09a431a8d1493bb277467e49df8b16165466549dd8b2e162458a49dba07e06c47e7422f845e2bf24e6c6a51dc11bae00188df27c105860b0837a8bb716b445c854d072a1d742b88881059907761ca86eb0d9e288cb4886250e761d043c488df0bb60ff4192822705f24c2c48083bd03ba0fa2113c32500060e3c11388df06f527162c8858b18a5239698588e493632e245e292f31805268e89e8f88812b0c5404a499f805e270c0808926932f05d43848315078e1d8400c88b70c824b7a4c9d1230692573a33bc6690cee2d224c1c59114ad25fe2c88a1092f3463ca7a951c918f28a451a8a8302d253d4aa588c710ce2a3c43e8c7492d72b946238c61184a2eb45a7816d13250e7e18a811d073d24661ed891891fb0f64a7e88fc92871644567493b8c0624ea496c1ab1cc12466a7e868904e64cbc6d1896f00de095cac348fda246246498e48d182da05bc563451d8a3a2342166c159059a2b92148c2c112e606220acc291286500460088158832f00440cb44938022124a474c0111305128e00884a2919f004446745f1802217c214ac01105290f8600883e089170044245470180221c02044c011011123960088e4891bf00448d648d580223592464c01112fd0a76008829c9187004449648b38022230a458c01112852216008937690ab004442a42b780220ada196c011065920ae00894c28f3700443cd481d802253023ffc01123291ca600895068e4700448ed46fd8022532237dc01111091bde008938a85a7004416946f58022519a375c01122a11ba600894368dab00449e846c180224f3a35ac01127a91a3e00893248bd300442f4466180224f6a32cc011278502460088090820b00440824657802222ca327c0110cc1191e00886fa8c3b023447946098b1a290a2ddca29221a28d2255c8730cce1c2434784ab12661d34acd85fd047a011429f85bb0d7d17fe09d89c28bbf163456845dd858a14c22ddc0e511d1026604c95d4844b22dc87d88bf110e56dc8cc889d07d608922dcc67d23f916de46489328b6b00443ad96008aff05b456145618ffe13c22adca1f0b2229fa2a9c16f0afd154604e8a888a5b165c6244387870e14b229ec6d5138a2b12298caa107aa2b8a296cd0b0b16346226bcaef15ea2a8c3c68abc899322fc41c8dc0896705b4566447d8b222b7a228c45114f6162c54144518b22165c53b444582fe25aa220ca110e52060c4098ea51aae29621d3c44513990e1e2cb8c508547004415143718efe3e8416042d191aa2d020e2c0111b9906a60d482d1038a3f82168c1ab036a3bba151d54105460b421a8ca1107e228da1a3c01106e10be6008910e859b2b542c98ad0858f2b8c1e98aba85530fbc51b42918b2e1664614422f8e1257a45ed87271611083620e80528027117400941278286049a0f6ca8d14f907961c08a9881a7034c2ef41dd860a0d1a0eac145070d06b6356822e834b0a44304416185923da20aac56711bd044e38689a281cf11b447e40a18dd61772028c70d133d004e24a80df28f2330c27940119c9a004402f805100ba0834009801080a3004402880e6802714b4009847d009e013402585b70141039e009847d009e013402586f50b6a16dc37e85611a2627844ed89dd13be17ec6b98b268143) (ReplayFast.packedGroup 6 0x84a798d0709623aa422d89a71ef6053401984630a66002c7e1859d06b23c54262808528de07841b683750366217c4e99539247a59ec24695ca804300840058fc30a6616b40308a711ff63aa484b846300163f0c0ab85330b3a3dec0a680f91bea1424b3d8505012a269c78a409581f201fc26281c10c3e034ca37886f091a124424b87a90f4e51f441087b50f924254acf8177012a10fa030cffb0042425c231859d1c021b041ac8f150fba131404181c100ae02e43d487af0f6a3774425881f09e2166c334869100c23dec019814d0f2e26a42a1959f0e061c7c306838327fd00860058fc30a6616b484b84630b3a380401080ed0d820d6478a87dd098a12c47fd80830382015c05c848d0f52520405980231052036e7bd8cab00660534840818f210e0a946c187968043002c7e185330b5a055c4d3800b1f8614cc2d68ea90042421c22d8031212e16741ac8f15098a018406d8d07010a51bc96181e0810b3dec0a684c508c614cc3d487af1bba1e5c42589a90a86440c278967b091a18349fc8471213d01860058060804306440cc80211ff5002e84b8085001616b2042c0852662000c70081051bbd028624281da810b3dec00580850a260d32042c00b205e038c0a1805f0b3a523c44d400b8b3a425c0058ffb01fe42742d39099037a14642318c2100d61ef43e089e90f921eac0508f7b2cf60544754948509520214a3e8e8082a303fc22d807f031a31940bb8d6b05020f0c1cc832f07be421a050ce0101270574096806580061ad2010d4f31ef5002e84e94f31ef6002c84890970b3a169c84c851908c6008478a87dd038e03f444d90950f8251f4418848d22050086a798f7b212e380407486c1284252cc75486b30976116c010848d2a6a52a2010c4630a3203dc0a0938f09dd002e20894f3001659ec2d3909c801753cc7bd8141212e01942ce8e010126002c3608ea908b642742d380212131002e84b809300ca11742ce8f150fba13bc4228841104a333420f800b038e02e2049c4bb2966131478a4065891a1254b088ea880c70f1c51b406194e23f0a02fc05f03623f0a02fc1b5035606dc78a8ffb211229c402e810906da02347bd908102f60eac4919087066a28b202ece0114e21b0406440538be2518a026ce0102a2053c0a18149213242047e18f7b020254241b483450a46191a01fc0f7272a0cdcb3b40218a3231ba00fc2611329006e2a6801b0e9635e40b195270d9d006e00f80111832007c008862300361534010803f151a16b444c963f0f29008600888b9184a007e00886750c4610c400d86250c2a22e42a68395004200fc389867b151a16b40b18899227e4b34511963f01d21b3400f8f890d1a1a9c97386f90a4e0db4026805316062bec1068b2280a711e43a9805d1232014c1478a7480bb05fc4458c07096610e2029c919077e25ac463404d8042164400888b90cea18543118431004200fc6fd801b0a9a16b40e687130c4a2a340b192cd1132288cb1f839525ce007c27a86f91f120db40268527227e03a41e08053077e0d4455d8ac50fda2b4a029c47902d205fc2b2891910d61f444bf819f09ae02740298b47083a2a92026c04d123216442c684d7142901360bf8c070b1a2b440b68982809719cc2448760807f00442b889708043153400880210e2655d2010c0110cea188c218801b0c4a185445c854d072a1d1c2d4801f09fa35e44d980a10ae203a4b1f844b004200fc65b859915fd00fe615859900a6107458840219a22333c1068ce4803f1534323801d86d214aa00dc54d0a59004645c80110b7219f41ca801b0b5a15340cb82cc803722e400d80610c4618941ca801d0b4e220400f80790142055c29582cc803f0e5400e85a7110222e400880610c3616e4078809322be240429482cc803b004403086230c3619f40f5401b8036017c02e81e280371ce400d801d0099006e03087410b59004600885ad00361ce400ec54d11720b3200dc061297a004431286190b5a153403680ef2cd61a8c35385b903b9004603086230c4a16e4076803f002259ac91f86a3003626d40508079136e055c3108c590fce4874166401b807e0044b3580610c36008400d85a7291254fa00dc04f003a006c00f8021009600fc0088a2301da018430d94bd25ce01348ad873d115e534c1f1850105f100fe076839511e2195a008c0610c4618942dc80111366012c00f80630a9a520c35d803f11720c941fe406380c2004436283950e8e21d414a88c30b51004603086c5072a1cec00885a8809b012c026862080c319f43678653060a12d4257806500c6008421680610e2a528a032c653060a12d4a5e86cf00ca27dc0f880ef0cfa1b1c353865509da06043768303060e52bcaee86c3077a0ff2181c6cf0ca60c1425a80ef060626d42d4427d81de18ca0c0c74303021d12030c05f00c2018c13e40658d9e194c18284b50cfa12bc2d785570aaa18ec0308021130a09f4032463b8d9e0c142d785570aaa109432984b50cfa12bc07789b504ae5374216802728590c1636786590c760c143a5913f0b591966b37854d09da0b3231dc6cf0cfa1b1c35385ad10ea4932000c18d0a0e000231cd137197518d62a681928c1f04145e04609a43e237a2f1c3db230624622edc5e3113514b60259228898313d42f444b9a5062172256c2b706bd111689192fb168d)) (q (ReplayFast.packedGroup 6 0x1cb441d88530932149c06f849113510146025826b04da18dc0c8831503e61c3c43b87cb10020a142e489ef25ba10642098a7513b205bc1e28b03067e0cec08c8117049a1e1404d87868097064418a81f30e1e16f402884f909f6305c67084790512200445b804b14ea33e40b783c509022c0c19d881b07021e3c24b8a8d04162e0a144c05109f2064488e848114e901460c883150e1e16c43a9828900a21e72144c19110ee0a1496e828914e9012e1e3804a851358f48e38480850b200418a8c9114be0f1418d4051832244742408a5f03224474240886103e616c43a984790cde1e4453a841d02264b7449c951100a221fc23385171076126406f86b909861582123ca5703223094623878d169d082e2c78175197a159427a88cc83e7311c612819122ca21fc429841d09f235dc52b419197662f240c8916510ee21841054191976606445e481f310ce082eaa5857f146907ce2fb85bd17922a14337841d08f225444aa887d10724b7424c9313048e037c232820b01020a140f987df0fc21e4c3d08527013e2134430962b1585082e5e4841d0cde20e498984790932037c43e92dd0b3a16f4542895112aa16c441e875f0d1a130c5f184f10f4a082c4218be513d22594293884d109e218445e94270ec20a24632452789f2107449f814d0a15082e33d86c683e707cc142820a83232f242d18bb317a215dc5de84f90b7a2a140c88cdb0a4e17dc4b18be317ca19ec6ce45a397662f245e885bd150a107423c85332c322ea42cf8963198a2f942fb93088a4f2f442738bb28457149c1158c468b37555ca93422b845615262a483db299615242f185490d120f6c3ba83170ad515262cd86b707f215222cdc527188d15e692486b70a930c2400282eb85d62cfa296c4831161149eb078c3a8a13338c2848bcd17622cd45608bd509f211e40b6894f2a8d14262848b1f0b22343a284c11d1eca2d4c2c88aa88a0311740c543919a1e32645a98dad179902ae9988cef0b59022618b918307b60c5c9778501078252f424680ab01120e4428485270a5a1644562452d8e3e18f4b0745278b222aea284cba10e3e1a445f78ad7062a388a1c8cc5d07222be2280c48d0112089a18bc48d011216020bdc11d1e9d02ae54b80898a0202ac044817b18d9061e1fe930082f7295c572808903a6079c3ab87230d6e4bbc0bd83db04e6506c89188e7062e189c52e8e670bd64b1c8b9417b87fa222c81f40ad91ae15f2055c50101121d5c05583db04e60c941de81e72c124bbc89194fd26ba02a4360817d021224840bd40ab8a0202243ab872307fa1224b0481e7207e05fc808818703a63652044d1830eae279434484830156022435580a9015a159ca5e86b724fe189c7d145058d6625a2280cc2509db250c60c44d78e1a490c28544b597a62ea2257c0792c4d125e24b8c3d1a3e24c464f44978af62c0c57689311645124666b885a88fb11f462d4489911615245724143901e050a242ca1109ae2b9a238c3d92245116e0cd92f0809301244cf44538092185a21dc0490875109602484248873012450144358092546a191c0490645107e0248a12881b012446a43cd8092525200ac04900290ed60248788872b01243cd4383809237c21bfc04925990ac602482b086d301244e54345809246ca182c04913750c0e02489b884ff012413f429580921032147c0491369083602489ac83c3012444c407980922692017c049005d013e03c8049809e012426881e083e31a4c21a41e18ec625d20eec32506f506d61ed83bc832319bc0c8419f861227fc002419789f2138a0cad563257d018e45d8a551176018c45d8a2c832313e423c928e831712543f7418795b20606572817b8af22b5a0bbceb714ad05462bd8a4882870c240024105830629c41e640db836a3bda064c6c1030502be339900c80bf1ba41bf404d88c64ef2010c6532d35003e022926c800b0014010902e800b036c0078ffb020a4264026805f000a3804a2e8f7b019206543609087212e3c5426285a315e6287458c800726ae05fc7e183ab21124d1c3df8ce8801f041484c804d039a001470081691a4e036c0c5877b1d1e1b0499890871bbe0d641a9897310aa008c82b908100e2114c2378473015e44ac01a82452122427c2468281001d0486291848a820b017c00285a115b1036e0028ee31495034e2368a0f0bde251204ac5190b3e34c2042c32f0bb501863a390ff297501760ab9470804300140f3400b820220a2002d09d00163f0c2ce80212132169c538902f212e3dec02f80e302920184042805d1e2a0014292909508ae0ed436d408580c2008484c85a7205e002c7e18a711ef6052484b80e300be16740ed87d30fb220b441880850a96149484a84bf2942527ca2986c92121021603080212132169c817805f1431018601090990b4e40bc0058fc314e2017c28993571cee286c50b8587032644dc45c8a68800b40bc0058fc302b600149818ffa800b05240c380048043002c7e185330b5a00842898515212a29c40058fc31a0e3fec84b846302ae14cc2ce8e011ef600cc0a680f900c23aa407686c106b23c543ee84c503824d2c02b87a9091a1ed43cb80b30472036c234967b024101860058fc31a0e3fec84b818d00163f0c6838ffb00c23c5426281c1142a44dc50b40619d0e285a010c00b1f8614cc2d6909702ae) (ReplayFast.packedGroup 6 0x1141a2407d848a430c7c3814d006642fc231859f003e144c0848a1126463ac406f808306b23c7c03e81cb0f4242cc6ee879706da150c08195e2810750842ac924e80fb42fc06f82452186053401984630b3e007c28983591e3e01f40e594a528f242cc24690b706da040c42f95cb2bed011685090c3049e095c12d9075000a431cafb804501ba119c8ef401f84aa167412290c32a123e1c0a68033282a04340118d072012386c85f846304d60d6478f80830382036426280b900ae1ea424687972902007c758902b06da22141b790b3037e41d2135d5091f0e341c8048e1b1d0e285c360902a84ab341c8048245218642fc2cf8ad90382017478f424583ce169c862423f8e7e221200fd0a1047e09241268245020641d484390c720be007c85b41efa6da0eda0dfc2c3037e000c4af892905021ea43f4823b20be507429d85d103de431c12093d282074284122810320bd06ee2d68a4a822329c43bf410781c642fa081d0a11c3608fc124824d20ea421c8638827053900d67c3803504064284902835b048a47b446d92c0820311ac66e85251f9a144c0b28e1b06fe17d475880e9217e3c7caeb84c528de1ea43df889b056e3e1a073c36f20e902160fc8255046e1be411093a308da039c205844b09fe01e426f401f81ea23e420882571c3603c400a90c308be04047c395e3022242840b1836b003e42cc85e86f70daa40247e6851b037602142a24101802a430c07888f904ae386c0ae81010206041c38b8fcd2012524c85e90bf05960b2428d8f1f007a24ba088c0152186054c1c080230056104412b83232bc64e8c14d90bf1d623e1c47c8e1b092a09ac804811102fe1564a49426b8f464dca128c2570419030607180c083f70944106402d88de0054a21891d04b600b40fd83cd20524ff2052c2cb0149091e21e8c6a841744dc56c90fd18a907ceaa280a2839f07440b7867708f2073c1e48b2f03e627fc37183ef0dbe1b4c36c86e1074907ce0e881cf07922d245978399088e000c1e583c10cee07cc22241cf83a2081c2a981cf0d2a19ac5b541cf83a2081c2a98267013a11e433b816f133a26645bb82e705d21a7c15f83a10bce206426c8adf1072073c24d96790f49081e23c816f0bca19dc5a482d7165d07ce134869508f205bc1cc85b10c86262c260844683a33c9c5284191948629242c78a108233108c08c41759e4e001208cc6350b59045e14f92a50ff2555435384a280a303fc589404b822e295c0bf84b300a2012c0ba849d07c606446d480ab110204647a24175822e295c0bf84b300a2012c0ba8567065a1a9c57283fd1116403a0bac04b00a21d5c0ba4191893a15b41f1900482eb22042c041178b7a012c02881172a26182a08ccc47023a2b0c2c78bbc822f01443ad804b04e61bf43054099acd61a8436780111b8e0264a9b85ac8133004417a966a80a3012c6238bad0032026464281130cca014427c8a57191604741e99281252a2b94460841102da163c3e7819d18720734047869881330064028804b297a0c5c64240198226014402594bd169e00645d6809907a2249204cca2b15362a7c28880990b750146642804b091a311c5d6801900a2199427c8b7d191626bc52b8c891356241434a811d0c0637e4089841b1da62b943b282ef05da16742c7956681331fd421b405194ae00645d6804b06aa321464480890c060a2c5a74019975a311c02585bd0032014404c81170c4e4c5c68e8a57018a23ac08941178032012ca5e811398da15ec57240998096006434380510a5a09e43ab86ad0c9e121c040c6ad04f20fd411a82da80a301445fe4019975a014462384f9009602046078c130cca0a44089868b147e2e3408e9281252a0064460841108f61f3c04c8c008227304c59d8db30bee17e40e84081975a311c2de8a850102322c33695a709f2044c535811d25020f4c57d857b117a2304669884f0f9e14340ce8533039a16b2089c47b013f4c5c2ac816907820062040c5b500950146623804b0102295c0b78ac316520c541e2848f00a22aac45b920701122cb2040cc47009605d404f8113146a28a454d83150ce20f0c133857b01020e8c5438819297a21f44528a9c8227027c1cc817f02ea311c0258ae902262eb4247857b16ae159c1ef90048227027c574839902fe05d41f39008813f0e640bf81750096027c08984e107c64022089c0891909027e623804b146a2a6c33280890103265c54f405190c24474ac681128097311c612841d09f2012c0c88051147e35dc148959110990146612841d08f213e412381910e1e09cc028886710ca1e3c43e884f11824b7404d850f067210240408a9e80a3091c612847909f207cc0c8954b00a209cc20e866f142235dc94a8851165a02061ed8689248101462fb85bd02da23bc113845125f22a5448485f900362a6a025c1f30322012c2e08051109a02046488a5f013713e46bb408180a2213441a81f3009617040c882070b7e00d418a824705021c3c23c8c4709f24c4c6bb893f0a4e142c24c80df0672119c47d879313d2319404f808129e10146623819100a22184512954a80a344744308c9114be120432081128097012c320805110c2026c6488a5f022713e4ade409b80a2012c320863703220c54123828103e61c3c62388610b621d4c27c841d022624c496e89392b0a1e7426b887f0a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x2842091c0030ede19ec528411f8916148c46f405386ce014a088c0030dea3c92017c40f005d042e2d2960880a306f40284081916a0202056c0ad0b01041e1688c4e80030534000403f828a00fa081c23d045101a697780688203252c5d240fd8a7a365207cc779091103de3ad89a081eb0ca40148109114d039e12f83b50621038e153828681bf1d4c48b40c182be0d3a05cc0150b51028685190cd0e62434204ad011031e3e2a049c927074e14a2041c1ad08a60a3c3a5407d80fa020c360875b0a79020e03e8db50d8101363dd804c80fb3a2460e886c80b7019c3a3405988e630c2023c0e91b3501160378c34806f0634acf403591d25562005c00b006a3c7c06c90be806b386c360800b1d62037c85f400b805a430c005859f217d002e016800b113e00d401690c300163f340078f8701ee0504022804700fa08e402d85431842216c3d98123065e00dc83981630a8900de02c803680b701f40238035008a016c422802d2186002c7e6800f1f0e03dcaf18083028e58642d690bf012a024c78f4095805a430c0078f8700163f3407e9103299a42f2049d3a5218e325412580048107002c02c803720e50166005805880fb011c022802d2186002c7e6800f1f0e03dc0a0803300861e6442f87872c321eec03585ad00b3325caeb4047808a002c7e6800f1f0e03dc01990a1146600b4861800b1f9a003c7c381410206578c2a184db10b1011601690c308c642fa01ac02d008a00d4005852f148d011601690c3001e3e1c01a8045218a578c0058fcd28fa123425490bf1d62118c02380592012016c3d08845294a13bc78f84bb2965016e0058fcd001e4e347c3405981ee06f4a4591e300d5011e01681ba808b002c7e6800f0f623e1a01ac02d0016227a016c00b1f9a003c7c38141005a1674122903b020e00d4050804500b200d401682452076041c2ce800b1f9a003c7c3814104121dfc85f81df0fa61f6466687bb1062226c289804728d6531c78f8005098a536417684f0808f167424684ef09e612ec0c982cc808b00b4122903b020e16740058fcd001e3e1c0a080330086011478f90bf008e1e5c3eb8126808b011485f8047806a00b4122903b020e16740058fcd001e3e1c0a0845708ba42f485b840301420914007820927ca0caa022c035005a091481d81070b3a002c7e6800f1f0e05040198043006e4e4201ac245006900de0078e1b0d820822016c00b1f9a00b40f381b1207500b60058fcd001e3e1c016846f08d642f467490b7217e002c7e687c1105e51a2016d0bf00163f340078f8701ee05040198043006e059466e85630a261cac09887c30f82204402290a1005a075483a81fb000a039412491af08ae42f48d58100808b002c7e6800f1f0e0504019804303c21d0400290c701ca11941f6402d865e002c7e6800f1f0e0504019804321424814128800501ca09248d7949b08ca42dc01690c6806f40ec52d8ad8806b40ec00581b11f99007e0de8094801f003c70d8092801f40ec52d80350b5a40ec0058fcd03622b62005c00b2076296cb0480832186030405c815b00b6007c005903b001e11ac2ea872b006e520c9b5873b214242dc85f814f071211743ed9087092a107c75840378106430c005903b020e003c2ea80c1017227dc8908f870292076c3ea87b32792002c81d8f87029227dc235805b1c3600ac07a810b021a4e2408f87eb047e0d94902400f8106430c85f90bd08ae011c005903b020e030405c815b00b6386c007855f29a211cc85b90c7006e01149c8814f029242840e28f86808b09341208044801f002c81d8107018202e40ad805b0e56155400794830e7642840a7838903b6421c3e98f0d083e333403e8eb0801f002c81d89f722423e1c0a481db001e1f5a060c05b001640ec0d593572011003e86389f722423e1c0198d01001e011205cc05b00164d5c0884083801614cc2d6960880fb007c0058f1f2bce51ba02dc00b2076296cb048513003e002c81d859d217e16b40718525217a011c22b807d1f0e00cc0a480b92a72016c2468833010502e6005903b00fa3e1c0a485ad0a4a42f42a5815b217e16742898239018202e4af381b7159242cc002836d04924282060c07d1f0e002c2d685230a4a007c70d8a5d0d82122caf384d1157a047457740b988ae007c005903b01821f6c3e9848d105a020ea509475216e0ffcab7407d801616b401ace1b056d007e01a801f001642fc2d684bf0a4a42f201ac01f0976002c2d6952b005642fca3684bf2179007e00f84bb001640ec52d800b15b217343e395e6803f12ec005903b003e430c2d08ad92bce06ac2cc900924d24924636401f8a4a42f425f90be8017002c85f801f1e3e131401a401f803e3e1c70d86c1010640ac8044035848a430c7c3814d217e118c0ab81e32a4e03a407680051e3e3ac401a90b3057a1b74124823d008b039c8504035800a0db41ba907503660aec36e401f80fa402470d801f1d621b0478f81c11421007e122801f0a26430c85f84630b3e3e1c03e900901f237d4af1814d0066037c05c9477091a51f485e8047097e284402281c3108a42cc278836d0d6e42840308035020627cc82f8e47218d02e63d08045848a430c85f8463003e144c2cf8f87029a37742a3807d20121ed4acf80f91bea578c01981571422070c0e090b31e3e0db407492052bee) (ReplayFast.packedGroup 6 0x23241df836d00a227fc40785911df202d2028cd990196422c0288f411fee141c7f94051898a07049a580570f52029c3df80ff026900660b081e7064a1d6c4be872b0b3a54dc3fb857106da0dac4e3852b07d20ea43f184fd285e35c434585f70032012410195d504261cdc4ae846300a2131406040519dca014477b403587c6014a00bc00903c603a4a9b804506fe0e5ca938017006a04dc328865b0eb21354166401783ce049400b92ff03ba16a449e854d084204f2092c4230ee659fc2d487e500ce0b3200bc3e31176266a004c045072e0024071953706fe549c00b918f03ce05fc1d783b1131a54dc00cc5a9085210b42b384a70e2a1fac1f482ab2b2e1d0a00bd4f50012079c022839702fe0eac1d881252a4e078c0ee80e92a6e0dfc0e6817312fa005c2b38941278a0fa4206868b1ae203d43098220802f0eac3c094f507620f044c681690ae21c4c48c8701045638b43b68743052a193c50486ab0d5a17b400b8019033a1f2c430954b031e2e020cec19d023a2d7a00ccb3116fe2d843c68b8e802f00640c7880f002e047455f8599176d063e2c8858d090900664ff8017023a2f6400c8bce82e716a4071c0670e7e063a004c00902fd014e45d800a8013549c02283972a6e0dfc0f180e9001226340b481e703ba15641fb80e300a613d400781fd001610040dd8df7224652f43a886450c96088c26a8391191e15944338591156a2aa457b8173163d07f60fe800513fe07fe2c8880e83fb3be400241f98802002a071c1e701c6002c007840081c71c04454930a801304940f381dd2a6e07e4004942929f21564885853b0c9a1954a6e878303be10c40ed8df70802038c06e8d2907e62dda0efc4b7231e10b2004d53703ce04940fc81dd008a0a4caae878103be1c4c38a88bb01ba088421681db054e038c00492fd128234a20efc98d008a1bdc0ef81fb888e002a0fcc73d02fe263437b936d2215077e15394f904ea0a4cafe41dd82a224f436741db9f5a3ed40cc800a83772f8c1e783d316b201a469741b184e653dca658273001e5844a7c80ed03c6059465580450d16366c1d9837b0ab21d6ca2f808703fe07e48a289c3059903de64085211751003e13980f72052532c00781b10376303465081db0ad207745328e7883bb51cc26a41db8a9a05820eac5a7011d06ee2c0854d059906c60d8827328120a9c0dd81fd077a16b42f5887914ba292a0ddc00f0e9606c42d682a7040603dca0485f70bd631acb368c628363079c139902901ee55d206eca11058e002a060cc372cda30ba05ac47d1909003e06082a728120374007836522420772007c31f001e037406094cb04e657fc81480f7181a3284538837b2a9a0c7c3ad84ad03aa15bc87c8601099e1602007c0dd018209ccaff902901ee3284a0482a70eb606ec05a83652a9a0c7c2568a71001e07540f3856f0b8606c20ead4f30b5906eea0482732bfe031206ec0c104e657fc6509409054e0a044918365016a189c70380c5000a002c8568ec31f3e06ec06e8199029623b41c241d180163aac0cc8f7e8377002c19a8f9e83571e7c5488c80818309cca0482a72bfe3284060827303fa0edc1b580b481830304a65827328120a9c0fe83bd076e303465081ab0ab250840dd836d2a6e13540dfcf89059906ee1399029181a3284a0484d503ce54dc2d3918f0e6610ac225845483575024139902912ce0a9c0fe83b7077a0db40608a5d035645ac0d8c75b00061bdc5088921011a05f20d5ca5d0b5a15ac0d541ad8bd6292a0d5c8071495063e0bf930b05f1022e996947f0d0e022a0afcadb15c62b4c4558ace82a316b400d8151227e03c407485d282a316b40b181e30b5a03c4074815100361b3c30a93ab1d29054645c801b02b100862aa8557084a006c2d580b90041031e00d88b9059a0544b1f81511ace19ec2aa8557003627347868d9c80431b3c3298021087653fc0758405018e47fc76c41518b4e023c45c801b18a2322c2cb8ae2829f008c01485fe82930ff4359958306f63b840a3c2d51bb1022604483de82471cac18640d7845630ec4689688807f016c93f8757091a048c34487752cfe0f6c0a781510d820a7c15281470292584407695372ab2348c0f1843102ae30ec4688ef51ff23fa48098f4b1ffe406c7d580d708be00fa0a4c5ab101258220a3c1230d121dd40a882a5053e1d5c360814f028e0a04246927f02be3d74780902d13ea408c08d811d0082035c121818f208257440a4418f883a105c107415f82a2053c246927f2a6e348caf7415182461a243ba83db02fe3a240a7c48d00b633bc68e812d025601b439a4147839a051c0a4c5af100e58220a3c48d24fe57440a3960903a638849308ada828f07342d54123891a016c09181cd028e048c0e695d902460734436805b1a39051e9ac8a052049048e8248147013a123493f95370862048a0a3c48d04324122098c66b169e4924103405b80b6501c1ec817f0a7a407a091cb4724c22cfa02dd6551482048ca0383d924fe2934522813114ae051c02d8a52828f0d4490641318996000c3b7867b249204c20a2c75707fa0c741c789f725ce0adc93c866112da560c315405b863a000c3b7867b2caa132ca03927f0eae0e3c4fb92e7056e016c4b6895313ae087c8a6802500520dec0588dbf282a5764098c30903a20012093ca4b02a2)) (q (ReplayFast.packedGroup 6 0x2b742d9872500c22b7c33396210e1622fc45e8abb10f612ac570854d044901869698add09061a0c57186a52d36486421980610bee2174441878b08b50186365882b01d61b9c37885d9222e095c234854f11a5004602b8ae315ae2b4c384858915aa2b6c33692ab0b1a22fc56892d3110e120c56e919d00c203e435984b919a217ec56f801115c10186569805715c62b5c56d866d0e121634568858915aa4b4c56e919d07d61a5c24192ab117e221c030806b254e0f04a898adf19a207a425c86b31df101ae030831f15a6015c5718ad715b619b4384858d15a2162456a92d315ba46741f592b100162a8402b8ae300d30f54508406180ae2b5c06e875b15c62b6c1e092070b1a22fc45b8ad1110e43ec1f487ff0e461a3435286ab155e2b7c56e8cd12332227415c81e880af015c56994bd00c22b94944918300060f0455d8ad709f22b6c2d88ae124921e0494e835507d62b7439084e30e5e2b12030c05715ae05542ef40578ace49fa029c1510e95007e1e085c512460b1a00ec1571cfa059475f8ebd00a603fc28c806b0f8220bc030801f0b3a3b04002807302ba04fc2318d691cea141c00e8d4b1d72129c02b84a11166397a00fc1571cfa01a400f8ebc80c33af4034846301ca0574029815702c604fc030406982ca3afa030ce7d1cea3aac02180ff0066092428c8e7e80af0364170405382ae06f473e4031937a4cd440982cf0cfe207200ec0751cea141c75c947d08523aec1ff94e0802f0024a93953703ce01140f1837f01a203a4000801d025a005c029806112fa159c03480570ed61db4018862f046a372c0874031856602d42108fb51f5a4b0c0bf94f5231e0ec402f803124b245dc16f822b043a10a4359844b0b9e03dc08d811d08c20b344f180a10f0e12d417c8303199a3cdc03d81cb016d01a60349123044603540ed85091a510186a9b906724fe00fc06a8fa3183d015e0298017025a0074a9b804506fe549c02b8ae5033e0f6c1fe817f014d017e961817f24b225e202bc00500ae0f6c1fe817f01f2038202bc1ff166d014e00b801d2a4e58fc029827b15c9014eb1f805316ce30e2029c5990dc9005e096801d0002078ca9b804506fe0024a9380e9000a014c00b90ab1efe07448538f1b1d5625f474e83e9130242a414090a3098a118c15e81f30dba12540d9824b04864294856964120b5005e02980d101d20184018800504920d640229537002e0f8c1f4898107620a0402b8ed51e62052c79a897d1e66118ca7389c105ee20b40dc86b70d7a3cdc31786010bc23cbc3b18515087d015e00b83e90782001402b90cb21e6072c150897d15ca2b8455d8ae30d2243c43988ed280af0a04002824901d20d640f3859d098a017c7c5814b00ae433c231897d2199015e01880d10f4a062c35b84cd00ae432202fc24900bd01860028ebd1cbe13140308017802e002a030c24907d226041408eb500bf072c05e4053800a03a406887371322014c02f81c11daa063472f405f800a092439b80e906b203440f3859d1e9e3bdc74680330332052c0058e8907c60fa44be8273203a131423187a503161adc210901500af035472386850555014e1248359058e23fc00583e307d20c9498b82810fee014c1ba81e51666017c7a7805719d1017e1ac80ff025e015e3dd94e712ba25f4744405384920d6402987a90f5a1e9c66687e90ff627a402b805f1cbe39d4750814b057608b4a738ab705e61d3455c405f831a3b547b882f1020608ec5568ab903ee109a02bc24906b23d3c77b8e8d1fde052c05182bb0f2e1394179405380a63bdc7468fef057624a2029c66300a6063476a82f1016d014e72f93811d4101460e081bd1dc901069a08378806b46fc1fe401d808a54dc0f1952700024a7459e862f01d20dfc096801d0842076c9618780803b006400e811d1daa3e5c89b84c51865007661d8b010b1e18e200ccbcd1582163c89b8bba8003078ca9b804506fe00240008423025a00644be87811d12260439940198e8e1d2c38a88b9253a282200bc401001e22ea000c1e301d2079c00480010e261d1c4be8124800304b4a9b804506fe0024a938001002e15c40f380092a6e01141bf8001003215349ab873309d605fa00cc5a903cd005e00b898d0e2a1a0c37b801912fa1d1a00cd4f50869005e022953703be53d41108d7107d207e2000c72b03c603a40689537008a0dfc0f3859d0012549c744897d0e9648943a387150ae20264504801719724f1425b92171ed600646cc82cd0126261c39b895d1dee3b5472f80011e510066020800513221cdc4ae8249059a054c231851310bd005e030914b05990026a93953703ce01140f1839706fe0774004801712fa3c2400c953724921e0497f877d226e108c94e836d0c8a19541f188bb1f12113c15689890a3a041a00cc00501a203a400c81e7003a159c01a401d81d2034400c803512fa03a40b0801d01a2006449381e703ba54dc3ab871311520144464805300ad007637c801c80af1c4c3ab864700ae017c18584d1010a029e44580e0810b2b94558858d1565015e45487130eae0dbca69897b28620214ae740538e260b6411a823106de3e2450484af1c59014638980e92a6e0db41b583fd00a21dc41ef85051345014632282dc8033058428981e712fa07742ce875b262e0c9400c8713297a506c454822b04fe) (ReplayFast.packedGroup 6 0x1d6c37a8559012613fc934932301e50086010809b063e1d6c05183bd0caa19e40d281c506b9028e010809b0006263a04dc021063e026c001809928ba0ef442483831d1502662d680718bd65822010d417063e0d8c1af8021077255341de809904f209f4447836d03062842010c31f06c6026c0018021254e455ca8583070caa069413e80710cf24d2447083832a3e16b452e81ac804300842d6831f06be0db46c785eb01450086053875b00060c7c6c78de70b020c7c1af80a71b1e059c1b694190a96109401040a7863e0d7c001875b26161bd2051c92115b10086490802081430c7c48683bc80430084005409f81260dea04dc25d1269026612b933481270e2c1c6804e810b235c0b0407b87960f9400540758cf61dc43fe83de80e70b645188a2a80d729c48124069802e4cb400e40618226318202bc57b002100862988a10803f0c940bf4011801a00444568ad0802344dc0c0800d801a2b6c00f8ae1002217dc2fd8add00422b943e28ad525f209ea010c00d15b6007c57080110bf6243a008c02515c6003456d8ad30022147c567401f80222b3c569800d15b6107456c802515c61c2402b801b15aa13dc01085f719b6057c8b2853310fe05444298d2d1422045400f4021804a2b8c56c805700c22b4402986cf03aa0082030cad900ae006c56a80610b262b92030c8b900af00445678ad3001a2b6c0128ae315be015c8c28ad080af015c5578adf0d2a00445678ad3001a2b6c20e802515c61c2448188ff226e2b9491a851f08ea22fc45e88b70bee18143038cd1107221ec42790fb25f2127c56a84f70e4e4acc696891122fa14e40fa80fb06620fbc98a405780222b3c569800d15b6009457180571576372455087fd00c1015e0088acf15a6003456d802515c61c2402b8ad108ee01a43fe8aa11422132429b406980222b3c569800d15b60094571918515bd015e0068adb15a600945718011159e015c0348adf0a3e22d4668406995b21ff4550806905fe0c0414792e680d30034008802515c61b3c2fb806902bd015e359800d00ae1ee4030cadb004a2b8c0088acf15a62b7c28f85f72732334202bc00d15b62b4c0128ae300222b3c47a84bd1155003656c8ad700222b3c0128ae315a648d402b8aaf001a0044567847915a600945718673116e2184a13816900c21abc3548ad115ba16cc0b892ff158901863be800c80af4924006c011159e11e40128ae30ce61d3c5698ae500ae2abc34e800d158a12241348061154223d4931847f10d101860088ad3004a2b8c0068ac500ae2abc567867309124bcc55d8ae50b122b5413484790e1206540308adf17b609ec4668adc80c3251c5728011159e009457186730c22440456e400d95ca015c557869d00222b3c23c802515c619cc5698709142215c40308589015e1da42c68ad502d222f445b957715a2200c87d841100d61a141628abb085e1fdc1f5844915c2006c3098adf001a45f2035c011159e00945718ad30ed222fc3f98a110ce61d3c550809d04ca58bc4448adf1292350a02bc011159e11e40128ae30ce62b4c04f805680c317741634057804a066c569802515c62b940088acf0ce616345688769117a22fc384858915aa02bc23c84f90e9e2b1402b855d15b9015e2d986970e4a0e6c444402580222b3c569805715b201840358871004a2b6c8b285f711522b8472a926715be2b7433d91f6804b01cc2388ad31422015c56c806100e601d4570870300d62b5c27c802510d61f444278011159e2aec08e850d0a6616b40e6912312320f040d18aa080eb2a342a684710b5a00260b1800880e7009443087190d02018402b8ad900222b4c5088ac515ae13e40398ae1151a15342eb833d27f2264c55d407381fa2b5c5628011159e2b4c381807311721e049248adf07d645c4557407380c22b145698ad709f203f401288670fe61a04508875700222b3c572871f224618fc1e08abb09164b8c27e8aa1112e1c72012ca1100222b3c5698025158a561456b402580ae2b6456b85e300222b3c5088aa1013a1c64035884f15a613e4aa38169263a2aec08e809b082238b40128029016204ac73a406b80e601ac56d407390ca20dc5088011159e2b4c20e8ad709f258f42a88ac512322a82035c8650fe2015c56c8a1100222b3c5698ad709f258f4aa38ac502d24c7455d806b117249242f18adf155e58c4550406b95a628440088acf15ae13e4432963d158a015c56c954702d24c7455d811d0e32018441b87cd15ca163456880ab22464c141e08aa1013a15440d18e75082207344a4839d0166495c6bc822e80c32b5c56a81610b0e0d5a02bc05700c222e40c0406180222b3c5698a1115be139c0308abb023a04dc7cb40618b3a000c5088011159e2b4c56b856b0eee57d42658ac515be19ac550401180c22b9400883dd15ad01860088ad715b215dc1ab405795aa15d456b401180ae0044572806115a22b8c94e8add24921e043978aaf11720fac5628adf0cce01ac31a92e725e62aea035cae3158a240c47f8ae1033607c2030c011226e2b92008cad300ae2b8c384874f15ae13e42c48ad500221a0c030875b0b1a2b4424192d315ba16cc392888115be58845ed88bd07d621cc45083130b6e2b842a68715044a09fc1828abb077e193c1e08169142204740d040618b122b5427c85df158a2b8c38488ff25a6))) (q (q (ReplayFast.packedGroup 6 0x19ec00881610b3230ac6ce963f11ae5a1201fcc3b18ba315c38f801127c6166460c81551855009e01a8c5d18c20044013805f007e315c5f79537008230643438567011607aa020cb43149230ec47e878d174100fe524803f07d6009c02f8c571686237413391131032231446589d50b32316c61595131876247c60c403f839a00d401f8035004e017c6308011168631745f783f10082594c52480fd0bce3062020cb4318ae2e8440a834120c2316c2fb91cb0d9d00feb0a8a492ab2005c0ab942a806b00fc01a805b0b4e4b9a01ac03f2a6e52f4389805f19de10c401a8069149100fe3ab87130b5a15342ab88df004e017c2d580c7007e23f40a2817f035e2b5a01fc0270b5a15345248c3b297a017c01f80f31a222f3c64d878d16a900fe55f8aa71421009e3ab92ef0d12178c0bf80270e2659fc01a921b1af200fc1fe801111be06ba01fc0270d1259fc02f92ef0e2652f401a85ad0aaa57446bc921b0bc61d5c13784390082182402c803f18360aaa02cc7130eae472412c915b13d60dca020c0270d1259fc02f92ef0e2602e401a85ad0aaa486c21c826f1af2178c3ab93930c1200fc60d82ab06ca075c0418d4701860fea01fc17f0306004201ac5a700ea000452440279876178c0bf92ef00be009c8c185670112292448a88f1065a0a7ca9f86cf291200ac09580b0804f178c0bf92ef00be1d5c01f80ab0172292462d80b704de010460d8095004e16b47ba86272afa035402c86ad006a4f2a013d2ef0b4e5204a9b80171186009c0ab8d472c4e112c29782cc812b0a7c17d82a306e2002c0f18011012a055c05f40418582169c0049537008a005c4ae863100da055c2108b330a3231244fd8dd5008102e63fe80b7a5de02ac61d85e302fe2924058c3fd174214f4244811d1e8d022602d8c5b011200fe524803f183102260449182813b16ac1d680b90ca501d60b1874680d3016c06b801702ca57b202fc09d00be4bbc5a7868100be1b4403a8eeb016231840348bfc816349fc2b38c2480eb01d4775912300be1a0436892ef078249fc2b3809d01623094630813117f902c6642809d81623bac02f80fb22461a04368927f0ace2fbc60c809d002205fc29e83f11d1a179c13180da816302c4b2c805e8163017c9778b4f00be4bbc2c88aa080eb017c9778b3f0d02017c3688beb1dd649fc61d8567182e154c340805f25de1b4403a8c470d22310203acb3f17d601a6146855305ca1a34366405fa4fe159c38c91230d02017c05b83df12f201a498b807480d302dc93f85670d021c64b3980b100be448c1ef8549002225e405580eb00d203fc04e80f681ff16445a140698b222e8408e892d00d103ae2b3896a816f004489183db016e2ff42c88bee816f00440bb801124fe159c05b80f7184902de008912307b605fc05580b7020604140b5817a816f00440b5912307b605fc05583c1188e31845d684f92b0a04744328f49261a213c24a8d7680eb1adc184817480bf02dc23e80eb016e1d4489183c124fe1c649a480ff00be28b403a8a2b05522924083871f0e0a28dc5278a45062a228c2d98816820f2a4c51e8a730b661c940cb405f816e004402f81058b222e8202fc71924fe1a042b3912300be03ac05b80ab00ea03f4008848907fa3d1c08e81038b2230ea07cc157008103ae05b80eb01f23b2a034c0691e7e4cb4730406980d2041460d8e6281f303e489183db045602ac00880fb17422d0c08e809d0b3230ac4a48e7481f7164400840f9a4fe159c27640f78b223062075d12307b649fc115856714a22e9c62d8c1f078203ac5a440b7a2460f0493f856701f2040c083810f023a03ec1cc83db016e044c07b8b58816f448c1e0927f0ace32c468b8b2b140e02da089c0ff24fd043e67a80ff19ed041e5d480ff17c5040e54d8a9d01ff186c063805281f71c6407c8a5718c22eb464487ed17f903e689183c124fe159c6238c2514ae31845d68c8501d64d245a785e318fe25845fe40f7995e345454d890b013a4c340b68b2881e7165c2c88c4881d7027408e88d90021012e0258c76811751fc4f8808a81cb0db43049209068d037e00881d318a90376a9b80450c5d032e24685e301ba032c0bf853d01562e8461d9137023a13747a440dda26e0642065c0110b1e032c06cd1371739032e94e80c10bc602cc89b8be8816718f405940c18e42244a05ec6b725de000c24688fd018202f45138b3f167205bc098953b07821112060c6b7249244dc07e817f0612203c26e8ff4817b4a7497788fd017a28dc924876717d62fd45b1893b0b662fccb1280de817b1adc9249137039e0a340c840b796b6178c60840b58bc623f2057c1c9036e3ef2053c011014e317c89b858f186d029e05387090dfe310a053c0a7002203f40578c3b0b1e02ce89b8c26815f492405780b318ba163c8e640b38cce2534524833310c61b5cb108895117a12ac28140af96de163c89b8b68814f2fec5fb8bf917d6029c5f786ff24922d8c34a935b0bfa140a053cbfb0dfe49245b186950cce256c4ab859d05de0bb40538bf50bfa2fbcb10874d126622fc2a0853f056a21ec6dd869b2a721afa053c5e10a062fba051c31f1401026e32a864510460ab204cc16b073d024e6e88713018e05443a34021813200840c2831f14460ef48ab86cf075a000c3ad945d06be520c249969b0006) (ReplayFast.packedGroup 6 0x26c9be8eff0c621a14155865d25c502f60b29527017a079c014c781005202c205ec02502ca005c896809b0ef9009605e801903ce152c0f0854d0b4e1d6c1928025192e556400181210926298a05ec6b1071e029a05cc6510cba2fb205bc0f101d22872000c00901f2000205ac08d02fa0424057c0af13b502ce07489f880732c8427f8109029e1bec01c40a184e61d6c24580a104220c0a058ca470162295c2c48a488163284489b8595148502b6a1789ce805b294c5bc8011005a199c056872f1912164462e40ad805a2fe44a68c428157024c93483be814f009c031c083001501660318059001502664718010812b3ebc0e38ef6812709e4954404f88e6059c0274007800e091a031c00700c5022e00389048113001c1c34087800e066a041c007080101ee0038f3880f3001c3fb4069800e0eea033c00707c901960038a8080c3001c52a405f800e15b202dc0071905016600383e280af001c2b9404b800e15c2020c36d2a123c9201ac007079500b60038c8680531cbc01485a90052492489b932b0efa1954322929d11721d6401695372a9200647c48283055900b6003814f10524b0ca9b80190ae20f8c7c4942f09160db41908302805322e40149137006900a600380290a9a22e405383c1234500a6014802c807f407c0e08f34805322e489b8029006b316c619858f002100a6003806711720fdc0534027800e0fa2012c0650155008e26885251241007e04383ab001d006603d8007800e009400c856b00b5001e012800707b2000c8f840078032079c0bf80230096009c0038019003e0a5c2f5401f8052009c01f801f058100a60258027005200643ab88550bd5009e00280270a7a00fa013c03f0032009c06f8fe6804f0064008804b000e009c38d92490069009e5f0803e803f1c4c02580070eae18a4aa080ef01ce1a1c8f881170e9607b400f40258032582400380250082009c025800707f20182025c8b900b100fe0258a11007e05da025c0190096292a014c0072a41007e00380190115001e00f8007003215f200fc007226e22e4094801f00321e04a0d808902fe108c0148c1b0bd60a62014c01f0e264bbc014941b02fe1d5c30784230581008e00c9608803f015c977802700d200640f380072c1214d40914007a5de020c003801f00324bbc00386ed0046079c03c888f0022306c00386ed0032079c37c875703520d1c0c14023800e4bbc376807900460f6c07e80190416079c626402387b60064011829f0b02008c60d801903ce017c9728489019d008e00c81e70132017c1b08023091101e63ab872880bf0ff4011d627064e0ca403c40078046017c45c801925de01a40f3820b253a492400391230c4e17ac00c92c728a20c3c7338027174d001e00c802900461e0445c81e704160f6c96185eb000e0e4c626405f8032079c011820b1c6a019c2f54029a5de020a011c05f09fe008c3ab80b280474bbc00c805f09fe008c014802b0eae053c09d8395026e4b1c93a94a71b4e52c41bd817f231a02b4448405fa5de024c0588095016a00642b5806903ce017c81e40b5812a024c05892ef02560ff400c856b03ce1a243ba8099095e20141528d371cf1025604980b125de0252059c7130c8d02c613981b4812b1d5c04c87230129026600c8580812b01a400c81e7091203f40c340938d1205fca7a936d02fa0f6c0438275055e095c4b7408b9bb61052044c7130eae0392041c027145901d60f388f280d30064013897680c30c24b24800480bf009c0088bad07e22e5202cc019002201642c2840680b300640304057803231a402b8c5c809715dc52440358032584a013c0192c12009401a80270b0600fe89b8a42806b2844013c011004e1cbc01240278b06074c0128781226e0fac6138be9078a0262012c181004a15ec63040258b0a004200cc025226e064400c88b90049006601a802725de05fc00c8c3b01562e8408e853d1e9d009e00c8027004900d601280190bc6009e92481428033009494e8027297a594c94491830ace02ac38c80d70f02189c9618035003204740628f9a806b407c87c816d09d1009e0129249004a009c01f803525de1de41848005126e02f45a5403f804a00442c78318804f00fc0138025253a012c00880190b1e01646408025018202cc5fb4059804a1c4c89b87ed17d1012e01a803f00960164344802502fe02ac013929d0a7a407c3b58f4f2032047402f8b0d2042545c25a405f8c4e4bdc80b84bf01b10166012817f01564a7471a91230c4e1dfc0088017249205b498c8b0c809700fc020c3df03f500fe3978024804f08ac6208025004e4bbc2bc4027804e310c01ac1190049009e01280272246305c06583de804f1cac012817f253a189c67388d12041009601380350b22009201ac035004e017c0254035a5de594c01f85ad006a017c05a9537008a14f40bf80410cf60164a938c950b36055c35386c700d218b418e958280d3017c9779653006a00fc2d680b50a7a05fc049804080b3017c9779653006a00fc2d680b50a7a05fc020867b008a54dc0498aca808300440229537039a54a40208b0d25ce18c2020cc8525fa2d2460f85e717ed00fe013853301f600d4b2992ef004e017c6128c77188e107427c870d1772142c0b4816f10a24c7459c88390aa100d652b897f004f017c01a8c61004e16b4299803f18b6)) (q (ReplayFast.packedGroup 6 0x40441b6837520023fbc0d9814b057600ec28080bb0dba3fac80a87a708c6015480e85a71d1100f60088095004600e403085a7007a011401786c101d2307464b803103c604fc80e80051f5e3a3480090191e9e1464021813304920132030c061007a008c0229537002202640748e8700fa1144113809b11ae051a030c02f00b2004402e8061001e008c4748065038e3eba032c72b004600e40088ed71d8a238c0a0859d0b4e3bc477984630a324c42030c027010603fc776405d80b20c9498b809f007a008c02280e9192e4cac1bd8085028d00f601e807900b100f60118011007a325c8a94057a0320414002402f80ae01743ac86f30eb6008ca9b8045005e01b4706815702c60524166402f8eb6016437880112a4e078c074802f1aa6071c6c2405780ae1d6c3ac802300220a440b6816b0eb6004407985991c1a2ffc0f180e90e0d0176011801100ba070c0e081bd1b1a011c6ad405d804600446d581c9039636140238d5280af1d6477540238022224c01c85ad0022008c0c1805702b60164001811e80af00e41a680110046060c01c81210a9a00ae00780a6804700e42d68057004601640088121098d008e02b80391af2003c01585ad02420c94292802700460ef202bc34d0073017c09380570072079c53880111a6e1b040d340578eb2196c328875b0072383c51c8daf0afa160438384cf0a4a36c402e810b1b4100e60f3802b898e0042012d415021a17a4001802b1a0e011ca9b80250eb655346ba834700d2113432a865f09a60b32012c15703c6011ca939415021a341ca8480b1004a00be2f48003068e0dd405c402581da004401280e08047195432f84cf0125005e0e99444801f1cbc0118581004600e43978011001e005c1d58227005e1644087402f8116002a00bc72f002e295c00b80230435005e011803907ea1cbc0088325001e1d6c030802f2ab254dc05b801702ba055c166892706f63e242978057009608cc056402f8072004439780230eb6003c1fa806103060dd4890832504e60ef4166875500d6012c49382a5094a16b4254942f04024f24291802e80c31b0499580cd0581015e00b815711c501061f5810122420762003c00b000e1614045402d81fa06c2011c05704e61d6c01180d9018e0102011c03907ea0fac397802314ae019407e81b1005a0f04220806080cb003c03a872f00720fac0118a2d14ae0044139875b00961a2c8a28a450e22156c2c88bdb00c901d601c8011101a004401f8856804700e41fa8011064a003c3ad80232ab2005c07e806d02ae06c4961807301ba03ac35588d70d0a0dec04880d309a101ce58681bd1ed9008e02b80390022003c3ad85ad26620d3401186c1007e0b0202bc72f0afa079c01c8011064a09cc3ad8073077a131c1ba813b00ea292c035875500ae0a9436080a904020dda03ac1e700be2022039c1e700720044007803f124244842588072800f001c525407380721cbc0f3801107562974477403f87561d6c360803e807300441928273077e00e40f380b500e900e604e803905660c9413983bf002201cc05e88d701ea18740be40bd80e60c9413983bf017a4d5c2d640bd80e602ae057801080e701cc192800f2ab2005c0ab8378813b003c39780730072004404e815880eb01d4008409d80220c9415980ab11e6556400b813906f100e604e80bd0022164401c810f8b3230aa01cc6b3002209cc19283bf007203ca04ec72f16fa1cbc630832504e60efc008858f0b1630e462986b3007101ce1928273077e463c007809d2ab201cc04680470ddd01ce04e8045001e55641928273077e53d439783791846341c039822711ae4b9411b409d802223cc1928273077e02d4008404180960272007c3d7001e010402dcc952a4e0574491404187ae06c4007c00f07ae09ccaa691571b1e0044490801f86da29c4491400f84e60f5c8ab954d003e003c2ac805b1a7600440208920820f430475790bb1f063c7422c8fca820b2c1405f410382ae005a07fc1c1038e3e9205bc165002d003605b800c80df01bc00640fd8d6e552207dc6b70285037635b80dc813b0274006402180420032029c053001903e635b819e8037006c00640f78b960032078cb3d001903be587800c81d71adcabe40e7943a0032072ca230019037e324800c81b70eb400640d987c2003206bc6b72d150356138800c819f223400640cb91720032063c6fd0019031635b862e81871a9c00640c185fa003205fc6cf0019028605080bd81f62dba050c72f16f9027e1fb8079864a01e204dc31d013d016e1eb80a0801b3104008834300b63214006859118b5016e528924916ee1cbc5fb82690f020fac006895900b5021e19b8f0480ef000c9f092e702421822000c54d000216b2037c6a12cd5013e36083c1009e30740c4404f811a272201fcd8f001d00960e181cb1ded00560f385a7002a00940058c97010e05fc01f4025802a009464a81b0802b02f40f38025009e0f5c00480150a9a285a027c1e7002a1cfc2d3838f042d005664a8015004a079c2d381650d9e013c022934d072e0f5c4a3806f1a4605fc744406f835643e2027c015004a013c03b806f04a617cc32286551a460da2027c015004a05941cb83d7009e348c04d404fa73202f40f385a70be60dac24490ce802b00940f385a708e600543a08261127a0ac402783491db6) (q (ReplayFast.packedGroup 5 0x6c1fa82e3001e011406b80dd000a13340e481cb1eda011c102400f802216b401b80ae800f000400880f90b2203ea000c017000e000400e8559001e0114a9b81b1005a53f402d8c95041a040c017400f8026001c00e800129f2008c008803f001e00940478d7901110096008804109620762007c013000226344674007801e000401180070021003e009898d00020074467800e8047004c00094cb02fd00060008017801e0072000c001002e008c397857c8047079c0114017802e0004009801d0756341c1eb80092855005e000801d00260eac2d6935701c650aa000c03900b2005c00983ab0001005e01c82770022079c02f8025209234744bb80171f3900e61eb801c806f04849ab4007800e00ce00e8ecb0e5e295a018d2e7014d00be060805301be1882015c01b003201ec010402982f23c840e38fce804705fc011402580d60324436401d82fe004a00dc02b00b1004e0088023007606f40e18025008e3f3c01d8011037a008c02280130072006c012802f0d82011c60e80e903c6007459285a72a6e00c401480730086089c05988d701890096008803b037a070477280230072006c2d38013008a54dc01d8011038229c40ab952703c60dfc068802525ce01640819317000a029c1ac8aeb1e663b5472f804b01420a04231814d091a0bb46f540258046055c0f180d12a6e01141bf952714e200e400d85a7007600440e181bd038201341ac8f2115d63ccc76a80051cbe0cbc1b684630066053401b8f1b0f6e09248d7401b8046004401d81bd038200bc01c803d003601442d4854d0242013200dc013007600e402181930b51004e009801b00aa008c0229537002200ec0de81c1005e00e401280492a4e015c2d4804302423b92012c013002200ec0de81c100460094a93804982ae3b92012c013007600440e181c11e420094037804a804b008ca9b8045003600e402b80bf01ca036c2d3801300aa000c008803b037a070401780ef0c5a030c1fe8ee502ae0db4012834701460dfc27e8215012e012202bd29d01e1004e00d8023008a54dc0098781253a00c40784013802200ec01c8057004603a40f18165008e14bc01786c1003a01fc60e8045038606f42ce8fcf1e7a00c40c68fd301ca089c00982d3088603dc7e84057808600ea00dc03b003600e202ac03b0072006c008803b037a0704011804d008e017200dc0cb0036010a026c059008a5564007802701063b749e08f1714e2040c10e8ecd010e28b2021c01108a203cc61f403d8072008c07481e302ca16a201dc0232a6e011401e815706fe549c0238a71007216740088ef706b240647a7800500ae3a340e584c50066) (ReplayFast.packedGroup 4 0xcc00080050012000c92e806280070024000800323460062001c0090006079c000800b003600d42ac80070041002600181e70002004401380670eb6004c03d80af006e01c2002c001000a009c1a5806706a6028c00181e70022004c03d80ae800b004c4c68a710006079c008800b009e2482001c013000a53cc009800100062634004802700f601da004c01329ea00340008005295e0114001801d064a156492e94210b3602dc0048103010642141bd8237020e0dec3a485ef21fe014c2e382ea801b0014001800112fa00c2002c003002626340008d792616122c053400380260014a7a801d0e5e0c944c6800d07560fd400780152842005c00f94f3000600042cd80bf01ce25f4a9b804502220d8c10f959701aa06fa00bc001014d00560068005000200aa007c5ab003a00341d58325131a16a405b80150959003600e800d0b56003c2d480152855003e4c68103006e16a2006c01d064a2634000800d0b5a003c01b8109004e07ba007c0ab001b0074397800500220114a9b800d00520234afc8c972d2a0204359837d014a03ba006c04529ea0c944c681031a0e055c023800303c6549c06786e900960034037823700221d8c5188b850b222e1a002c01d0e5e26340008011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30010 : (runProg 6 (evenMask 217) (s30010,get4 s30010 0) p30010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h79 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30010 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R Z7352 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z859,Z4708,Z859,Z859⟩,⟨(R u1 Z1663 1),Z5541,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R (R Z6492 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z181 1),Z3784,(R (R Z7642 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1076,(R (R Z4881 u78 78) u109 109),Z1076,Z1076⟩,⟨(R u53 Z1891 53),(R (R Z5647 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),Z6769,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,(R (R Z5017 u79 79) u106 106),Z1218,Z1218⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5795 u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2948 57),(R Z6942 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨(R u47 Z2409 47),(R (R Z6168 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7131 u104 104),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7397 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z914,(R (R Z4747 u78 78) u79 79),Z914,Z914⟩,⟨Z1735,(R (R Z5595 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2707,Z6594,Z2707,Z2707⟩⟩,⟨⟨Z250,Z3837,(R (R Z7696 u64 64) u128 128),Z250⟩,⟨Z1117,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1117,Z1117⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨(R u117 Z2833 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z462,(R (R Z4202 u32 32) u96 96),Z462,Z462⟩,⟨(R u121 Z1270 121),(R Z5044 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z5843,Z2217,Z2217⟩,⟨(R u57 Z3001 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4458 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1471,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1471,Z1471⟩,⟨(R u47 Z2461 47),Z6236,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,(R Z7464 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z311,Z3878,(R Z7759 u46 46),Z311⟩,⟨Z1141,(R Z4948 u79 79),Z1141,Z1141⟩,⟨Z1984,Z5719,Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4275 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1314,(R (R Z5118 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2258,(R Z6006 u104 104),Z2258,Z2258⟩,⟨Z3098,Z7056,Z3098,Z3098⟩⟩,⟨⟨(R u47 Z720 47),Z4532,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1500,(R (R Z5374 u106 106) u109 109),Z1500,Z1500⟩,⟨Z2576,Z6302,Z2576,Z2576⟩,⟨Z3427,(R Z7232 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R (R Z7538 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6732,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1180,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1180,Z1180⟩,⟨Z2038,(R Z5760 u106 106),Z2038,Z2038⟩,⟨(R u57 Z2927 57),Z6910,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4381 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R Z5200 u109 109),Z1338,Z1338⟩,⟨Z2293,(R Z6078 u104 104),Z2293,Z2293⟩,⟨(R Z3180 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4612,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1548 u96 96),Z5413,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,(R Z6377 u104 104),Z2613,Z2613⟩,⟨Z3491,Z7298,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R (R Z7361 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z882,Z4729,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5565 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,Z6526,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R (R Z7659 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1093,(R Z4889 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z6773 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4118 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),(R Z5024 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2152,Z5813,Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z654,(R (R Z4443 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5273 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2413 47),Z6182,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3325,(R Z7141 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7424,(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R Z4767 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1760 u106 106),(R (R Z5599 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2714,Z6610,Z2714,Z2714⟩⟩,⟨⟨Z264,Z3858,(R (R Z7726 u64 64) u128 128),Z264⟩,⟨Z1124,(R Z4917 u79 79),Z1124,Z1124⟩,⟨Z1968,Z5699,Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4214 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5053 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5859,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z708,(R (R Z4464 u32 32) u96 96),Z708,Z708⟩,⟨Z1475,(R (R Z5349 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6256,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3385,(R Z7182 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3694,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2739 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3882,(R (R Z7775 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1160,(R Z4972 u79 79),Z1160,Z1160⟩,⟨Z2000,(R Z5726 u109 109),Z2000,Z2000⟩,⟨(R Z2907 u128 128),Z6888,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4294,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,(R (R Z5123 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2268,(R (R Z6026 u64 64) u128 128),Z2268,Z2268⟩,⟨(R Z3102 u123 123),(R Z7062 u104 104),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4557 u106 106) u109 109),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1508,(R Z5381 u106 106),Z1508,Z1508⟩,⟨Z2585,Z6322,Z2585,Z2585⟩,⟨Z3443,Z7252,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R (R Z7566 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4855 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z5635 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z6738,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4009 u78 78) u106 106),(R (R Z7826 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1185,(R (R Z4994 u79 79) u109 109),Z1185,Z1185⟩,⟨Z2046,(R Z5776 u106 106),Z2046,Z2046⟩,⟨(R u121 Z2932 121),Z6919,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4405,Z599,Z599⟩,⟨(R u91 Z1370 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6100 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7091 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4644 u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5510 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2637,(R (R Z6398 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3501,(R Z7316 u46 46),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R (R Z7369 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z895,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z895,Z895⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,⟨Z2693,Z6542,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R (R Z7666 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1103,(R Z4894 u78 78),Z1103,Z1103⟩,⟨Z1928,(R Z5671 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z6783,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4138 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),(R (R Z5030 u79 79) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2162 u46 46),(R Z5827 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z660,(R (R Z4448 u32 32) u96 96),Z660,Z660⟩,⟨(R u91 Z1429 91),Z5306,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2417 47),Z6206,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3341,(R (R Z7157 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7434,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z954 91),(R Z4793 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1764 u106 106),(R (R Z5603 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,(R (R Z6628 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R Z279 u78 78),Z3862,Z7739,(R Z279 u78 78)⟩,⟨Z1128,(R Z4926 u79 79),Z1128,Z1128⟩,⟨(R Z1972 u104 104),Z5706,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2847 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,Z4242,Z515,Z515⟩,⟨Z1296,(R Z5065 u109 109),Z1296,Z1296⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z5950 u64 64) u128 128),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3072,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4468 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1481,Z5359,Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6276,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,Z7191,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3712,(R Z7506 u104 104),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R (R Z5623 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u117 Z2743 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,(R (R Z3976 u78 78) u79 79),(R (R Z7796 u64 64) u128 128),Z334⟩,⟨Z1164,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1164,Z1164⟩,⟨(R (R Z2025 u104 104) u111 111),Z5732,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6897 u46 46),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4309,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R Z5156 u106 106),Z1330,Z1330⟩,⟨Z2276,Z6038,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7068,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z760,(R Z4574 u106 106),Z760,Z760⟩,⟨Z1518,Z5402,Z1518,Z1518⟩,⟨Z2601,Z6342,Z2601,Z2601⟩,⟨Z3458,(R (R Z7271 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,Z7586,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5639 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z6744 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4026 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R Z5003 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,(R Z5782 u106 106),Z2055,Z2055⟩,⟨(R u121 Z2940 121),(R Z6926 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z612,(R (R Z4426 u32 32) u96 96),Z612,Z612⟩,⟨(R u91 Z1379 91),(R (R Z5240 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6126,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4658,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,(R (R Z5514 u32 32) u96 96),Z1569,Z1569⟩,⟨(R Z2660 u123 123),(R Z6426 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3530,Z7333,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u65 Z23 65)⟩,⟨Z903,(R (R Z4742 u78 78) u79 79),Z903,Z903⟩,⟨Z1724,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1724,Z1724⟩,⟨Z2701,(R (R Z6566 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z228,Z3829,(R (R Z7681 u64 64) u128 128),Z228⟩,⟨Z1113,(R Z4899 u78 78),Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R Z5683 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z452,Z4178,Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z5038 u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2196 47),(R Z5837 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2977 121),Z6985,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,(R (R Z4453 u32 32) u96 96),Z669,Z669⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨(R u47 Z2421 47),Z6226,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3355,(R (R Z7166 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,Z7451,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4819 u78 78),Z970,Z970⟩,⟨Z1787,(R (R Z5607 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2728 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,Z3874,Z7749,Z303⟩,⟨Z1134,(R Z4935 u79 79),Z1134,Z1134⟩,⟨(R Z1976 u104 104),(R Z5711 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2865,(R (R Z6862 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4262 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1305,(R (R Z5102 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2246,Z5970,Z2246,Z2246⟩,⟨(R Z3078 u64 64),Z7038,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z716,Z4510,Z716,Z716⟩,⟨Z1496,Z5367,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R Z7198 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,Z7520,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),(R Z4838 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6718,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3986 u78 78),(R Z7806 u104 104),(R u4 Z341 4)⟩,⟨Z1176,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1176,Z1176⟩,⟨(R Z2029 u111 111),Z5751,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2920 57),Z6902,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4370 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1334,Z5189,Z1334,Z1334⟩,⟨(R Z2289 u106 106),Z6062,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7073,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4587 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1533,Z5407,Z1533,Z1533⟩,⟨Z2608,Z6358,Z2608,Z2608⟩,⟨Z3472,Z7293,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3776,Z7610,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R Z4872 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R (R Z5643 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z6749,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4046 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1209,(R Z5009 u79 79),Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z5788 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,(R (R (R Z4430 u32 32) u96 96) u106 106),Z621,Z621⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5244 u32 32) u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u47 Z2404 47),(R Z6146 u104 104),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3211,(R Z7114 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),Z4683,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R (R Z5518 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2667,Z6458,Z2667,Z2667⟩,⟨Z3545,(R Z7339 u46 46),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R Z7356 u104 104),(R u1 Z9 1)⟩,⟨Z864,Z4718,Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z5547 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6494,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3786,Z7643,(R u1 Z186 1)⟩,⟨Z1077,(R (R Z4882 u78 78) u109 109),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6770,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R (R Z5020 u79 79) u106 106),Z1221,Z1221⟩,⟨Z2138,Z5796,Z2138,Z2138⟩,⟨(R u57 Z2949 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1409,(R Z5258 u106 106),Z1409,Z1409⟩,⟨(R u47 Z2410 47),Z6170,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7133 u46 46),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7407 u46 46),(R u65 Z28 65)⟩,⟨Z916,(R (R Z4748 u78 78) u79 79),Z916,Z916⟩,⟨Z1736,(R (R Z5596 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2709,(R (R Z6598 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z251,Z3839,(R (R Z7704 u64 64) u128 128),Z251⟩,⟨Z1118,(R Z4910 u79 79),Z1118,Z1118⟩,⟨Z1957,Z5694,Z1957,Z1957⟩,⟨(R u117 Z2834 117),Z6819,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z464,(R (R Z4203 u32 32) u96 96),Z464,Z464⟩,⟨(R u121 Z1271 121),(R Z5046 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z5849,Z2219,Z2219⟩,⟨(R u57 Z3002 57),Z7009,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4461 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1472,(R (R Z5345 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u47 Z2463 47),Z6238,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3376,Z7176,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1802,Z1802⟩,⟨(R u53 Z2736 53),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3879,(R (R Z7762 u64 64) u128 128),Z317⟩,⟨Z1146,(R Z4951 u79 79),Z1146,Z1146⟩,⟨(R u47 Z1985 47),Z5723,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R Z2883 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4286,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1316,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1316,Z1316⟩,⟨Z2264,(R Z6013 u46 46),Z2264,Z2264⟩,⟨(R (R Z3099 u123 123) u128 128),Z7057,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z721 47),Z4550,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1505,(R Z5376 u106 106),Z1505,Z1505⟩,⟨Z2579,Z6306,Z2579,Z2579⟩,⟨Z3428,(R (R Z7237 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R (R Z7551 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1018,(R (R Z4851 u78 78) u109 109),Z1018,Z1018⟩,⟨(R u4 Z1836 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6733,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7817 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1181,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1181,Z1181⟩,⟨Z2040,(R (R Z5764 u106 106) u109 109),Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R Z6913 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4390 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R Z5222 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2294 u106 106),Z6082,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7083,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4616,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5414,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2623,(R Z6378 u104 104),Z2623,Z2623⟩,⟨Z3495,(R Z7301 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,Z7362,(R u1 Z14 1)⟩,⟨Z885,Z4731,Z885,Z885⟩,⟨(R u65 Z1700 65),Z5580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R (R Z6530 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z208 65),Z3801,Z7662,(R u65 Z208 65)⟩,⟨Z1098,(R Z4890 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z6775 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4119 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,(R Z5025 u79 79),Z1231,Z1231⟩,⟨(R Z2157 u46 46),Z5816,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),Z6960,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z655,(R (R Z4445 u32 32) u96 96),Z655,Z655⟩,⟨(R u91 Z1422 91),(R Z5276 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2414 47),Z6190,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3331,(R (R Z7144 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7428 u104 104),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1761,Z1761⟩,⟨Z2715,Z6622,Z2715,Z2715⟩⟩,⟨⟨Z270,Z3859,(R (R (R Z7729 u46 46) u64 64) u128 128),Z270⟩,⟨Z1125,(R Z4920 u79 79),Z1125,Z1125⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨(R u117 Z2844 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4222 u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R Z5055 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5865,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3052,Z7017,Z3052,Z3052⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4465 u32 32) u96 96),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1476,(R (R Z5350 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6260,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3386,(R Z7184 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R (R Z5618 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3886,(R (R (R Z7786 u64 64) u104 104) u128 128),Z330⟩,⟨Z1161,(R Z4975 u79 79),Z1161,Z1161⟩,⟨Z2016,(R Z5728 u109 109),Z2016,Z2016⟩,⟨(R Z2908 u104 104),Z6889,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z560 4),Z4298,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,(R (R Z5124 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2273,(R (R Z6028 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7064 u46 46),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4562 u106 106),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1509,Z5387,Z1509,Z1509⟩,⟨Z2598,(R Z6326 u104 104),Z2598,Z2598⟩,⟨Z3451,(R Z7253 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7567,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R Z4858 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z6739,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4010 u78 78) u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1186,(R Z4995 u79 79),Z1186,Z1186⟩,⟨Z2047,(R Z5778 u106 106),Z2047,Z2047⟩,⟨(R u121 Z2933 121),Z6920,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z602,Z4418,Z602,Z602⟩,⟨(R u91 Z1372 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6106,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3203,(R (R Z7094 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4646 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨Z2645,(R (R Z6400 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3503,(R (R Z7319 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7373 u46 46),(R u65 Z20 65)⟩,⟨Z897,(R (R Z4739 u78 78) u79 79),Z897,Z897⟩,⟨Z1718,Z5586,Z1718,Z1718⟩,⟨Z2694,(R Z6546 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3823,Z7671,(R u65 Z218 65)⟩,⟨Z1104,(R Z4895 u78 78),Z1104,Z1104⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R u53 Z2809 53),Z6784,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,(R Z4149 u106 106),Z436,Z436⟩,⟨Z1235,(R (R Z5031 u79 79) u109 109),Z1235,Z1235⟩,⟨Z2189,(R Z5831 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2973 121),(R Z6976 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z663,(R (R Z4449 u32 32) u96 96),Z663,Z663⟩,⟨(R u91 Z1430 91),Z5309,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2418 47),(R Z6210 u104 104),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3351,(R (R Z7159 u46 46) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z958 91),(R Z4795 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1765,(R (R Z5604 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6630 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R (R Z7740 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1129,(R (R Z4929 u79 79) u109 109),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z5707,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2848 117),(R Z6852 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4250,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1299,(R (R Z5075 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z713,(R Z4474 u106 106),Z713,Z713⟩,⟨Z1485,Z5362,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6278 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,Z7192,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R Z7508 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R Z5624 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6713,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3982 u78 78),(R Z7797 u104 104),(R u4 Z335 4)⟩,⟨Z1165,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1165,Z1165⟩,⟨(R Z2026 u104 104),Z5737,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2916 57),Z6899,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4310,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,(R Z5168 u109 109),Z1331,Z1331⟩,⟨Z2278,Z6040,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7070,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z762,(R Z4578 u106 106),Z762,Z762⟩,⟨Z1519,Z5403,Z1519,Z1519⟩,⟨Z2602,(R (R Z6346 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3469,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3757,(R (R Z7587 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6746,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4030 u78 78),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R Z384 u104 104)⟩,⟨Z1205,(R Z5005 u79 79),Z1205,Z1205⟩,⟨Z2056,(R Z5783 u106 106),Z2056,Z2056⟩,⟨(R u121 Z2941 121),Z6927,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z614,(R (R Z4427 u32 32) u96 96),Z614,Z614⟩,⟨(R u91 Z1381 91),(R (R Z5241 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6130,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z7108,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4672,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1573,(R (R Z5515 u32 32) u96 96),Z1573,Z1573⟩,⟨(R Z2661 u123 123),Z6430,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3531,Z7335,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7388 u46 46),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z4743 u78 78) u79 79) u109 109),Z908,Z908⟩,⟨Z1726,(R (R Z5591 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2703,(R (R Z6568 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z243,Z3830,(R Z7683 u46 46),Z243⟩,⟨Z1114,(R Z4900 u78 78),Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R Z5686 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),Z6794,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z453,Z4186,Z453,Z453⟩,⟨(R Z1256 u27 27),(R Z5041 u79 79),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R u121 Z2979 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4454 u32 32) u96 96),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1464,(R (R Z5340 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u47 Z2426 47),(R (R Z6230 u64 64) u128 128),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3357,(R Z7168 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4822 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R Z6654 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3875,(R Z7750 u46 46),Z304⟩,⟨Z1135,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1135,Z1135⟩,⟨Z1977,(R Z5713 u106 106),Z1977,Z1977⟩,⟨Z2869,(R (R Z6868 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z535 91),Z4266,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1310,Z5114,Z1310,Z1310⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3092,Z7042,Z3092,Z3092⟩⟩,⟨⟨Z717,(R Z4514 u106 106),Z717,Z717⟩,⟨Z1497,Z5369,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6292 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7200,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R (R Z7521 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6719,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3987 u78 78),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z345 4)⟩,⟨Z1177,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1177,Z1177⟩,⟨Z2032,Z5752,Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z6904,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4371 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,Z5191,Z1335,Z1335⟩,⟨(R Z2290 u106 106),Z6068,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7076 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z780,Z4596,Z780,Z780⟩,⟨Z1535,Z5408,Z1535,Z1535⟩,⟨Z2609,Z6362,Z2609,Z2609⟩,⟨Z3475,Z7295,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z175,Z3778,(R (R (R Z7622 u64 64) u104 104) u128 128),Z175⟩,⟨(R u117 Z1065 117),(R Z4875 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),(R (R Z5644 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6752,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4047 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1211,(R Z5011 u79 79),Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R Z5789 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6936,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4431 u32 32) u96 96) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5245 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u47 Z2405 47),(R Z6154 u46 46),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3233 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4694,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),(R (R Z5519 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2668,(R Z6470 u104 104),Z2668,Z2668⟩,⟨Z3550,(R (R Z7342 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R Z7358 u46 46),(R u1 Z11 1)⟩,⟨Z873,Z4719,Z873,Z873⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6509 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R Z7648 u46 46),(R u65 Z202 65)⟩,⟨Z1082,(R Z4885 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),Z6771,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z5021 u79 79) u109 109),Z1224,Z1224⟩,⟨Z2140,Z5801,Z2140,Z2140⟩,⟨(R u57 Z2950 57),Z6949,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4441 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5260 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2411 47),Z6172,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3317,Z7135,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R (R Z7410 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4750 u78 78) u79 79),Z917,Z917⟩,⟨Z1744,(R (R Z5597 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2710,(R (R Z6600 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z254,Z3840,(R (R Z7711 u64 64) u128 128),Z254⟩,⟨Z1119,(R (R Z4911 u79 79) u106 106),Z1119,Z1119⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨(R u117 Z2835 117),Z6821,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4204 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5048 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z5852,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z7010 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z706,(R (R Z4462 u32 32) u96 96),Z706,Z706⟩,⟨Z1473,(R (R Z5346 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2472,Z6250,Z2472,Z2472⟩,⟨Z3382,Z7178,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6674 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3880,(R (R (R Z7765 u46 46) u64 64) u128 128),Z323⟩,⟨Z1155,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1155,Z1155⟩,⟨(R u47 Z1986 47),Z5724,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2892,Z6885,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1317,(R (R Z5120 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2266,(R Z6014 u46 46),Z2266,Z2266⟩,⟨(R (R Z3100 u123 123) u128 128),Z7058,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z722,Z4551,Z722,Z722⟩,⟨Z1506,(R Z5378 u106 106),Z1506,Z1506⟩,⟨Z2581,Z6310,Z2581,Z2581⟩,⟨Z3430,(R (R Z7247 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4852 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z6734,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7821 u104 104),(R u4 Z353 4)⟩,⟨Z1182,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1182,Z1182⟩,⟨Z2042,(R (R Z5767 u106 106) u109 109),Z2042,Z2042⟩,⟨(R u57 Z2929 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4394,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,Z5231,Z1340,Z1340⟩,⟨(R Z2320 u46 46),(R Z6086 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7085,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4619,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5417,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩,⟨Z3498,Z7305,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R Z7364 u104 104),(R u1 Z15 1)⟩,⟨Z887,Z4732,Z887,Z887⟩,⟨(R u65 Z1703 65),Z5582,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,(R (R Z6532 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7663 u46 46),(R u65 Z212 65)⟩,⟨Z1100,(R Z4891 u78 78),Z1100,Z1100⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨Z2806,(R (R Z6778 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z4122,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),(R Z5028 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2159 u46 46),(R Z5822 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2954 57),Z6964,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,(R (R Z4446 u32 32) u96 96),Z657,Z657⟩,⟨(R u91 Z1423 91),Z5284,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2415 47),Z6200,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3333,Z7150,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7430 u46 46),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1762 u106 106),(R (R Z5601 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,Z6623,Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3860,(R (R Z7732 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1126,(R Z4921 u79 79),Z1126,Z1126⟩,⟨Z1970,Z5702,Z1970,Z1970⟩,⟨(R u117 Z2845 117),Z6839,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4226,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R Z5056 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u123 123),Z5868,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3060,Z7020,Z3060,Z3060⟩⟩,⟨⟨Z710,(R (R Z4466 u32 32) u96 96),Z710,Z710⟩,⟨Z1478,(R (R Z5351 u32 32) u96 96),Z1478,Z1478⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6270 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3388,Z7186,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z5619 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z3922 u32 32) u96 96),(R (R Z7790 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1162,(R Z4978 u79 79),Z1162,Z1162⟩,⟨Z2022,(R Z5730 u109 109),Z2022,Z2022⟩,⟨(R (R Z2909 u104 104) u128 128),Z6891,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4302,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1327,(R (R Z5125 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2274,Z6030,Z2274,Z2274⟩,⟨Z3105,Z7066,Z3105,Z3105⟩⟩,⟨⟨Z758,(R Z4566 u106 106),Z758,Z758⟩,⟨Z1510,(R Z5393 u109 109),Z1510,Z1510⟩,⟨Z2599,Z6330,Z2599,Z2599⟩,⟨Z3454,(R (R Z7256 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3750,Z7576,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z6740,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4011 u78 78) u106 106),(R (R Z7832 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1189,(R Z5001 u79 79),Z1189,Z1189⟩,⟨Z2050,(R Z5779 u106 106),Z2050,Z2050⟩,⟨(R u121 Z2934 121),Z6922,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z603,(R (R Z4421 u32 32) u96 96),Z603,Z603⟩,⟨(R u91 Z1373 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6110,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3204,Z7095,Z3204,Z3204⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4647 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1567,(R (R Z5512 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2646,Z6402,Z2646,Z2646⟩,⟨Z3505,Z7323,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7376 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z899,(R (R Z4740 u78 78) u79 79),Z899,Z899⟩,⟨Z1720,(R (R Z5587 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2697,(R Z6554 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R (R Z7672 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1105,(R Z4897 u78 78),Z1105,Z1105⟩,⟨Z1937,Z5679,Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R Z6787 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,Z4162,Z440,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5032 u79 79) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2194 47),(R Z5834 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2974 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z664,(R (R Z4450 u32 32) u96 96),Z664,Z664⟩,⟨Z1436,(R (R Z5327 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u47 Z2419 47),Z6214,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3352,(R Z7161 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R Z7447 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z961 91),(R Z4798 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1771,(R (R Z5605 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u53 Z2724 53),Z6634,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,Z3868,(R Z7744 u46 46),Z301⟩,⟨Z1130,(R Z4933 u79 79),Z1130,Z1130⟩,⟨(R Z1974 u104 104),(R Z5708 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2857,(R (R Z6855 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z519 u27 27),Z4257,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1300,Z5084,Z1300,Z1300⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R Z3074 u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 Z714 47),Z4490,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1487,(R Z5363 u106 106),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6280 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7193,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3715,Z7510,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6715,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3984 u78 78),Z7801,(R u4 Z339 4)⟩,⟨Z1172,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1172,Z1172⟩,⟨(R (R Z2027 u104 104) u111 111),Z5746,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2917 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4311,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1332,(R Z5171 u109 109),Z1332,Z1332⟩,⟨Z2285,Z6042,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7071,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z771,(R Z4579 u106 106),Z771,Z771⟩,⟨Z1520,Z5404,Z1520,Z1520⟩,⟨Z2606,(R (R Z6348 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3470,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R (R Z7596 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5641 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z4034 u78 78),(R (R (R Z7842 u64 64) u104 104) u128 128),Z387⟩,⟨(R Z1207 u32 32),(R Z5006 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z5785 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z6928 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,(R (R Z4428 u32 32) u96 96),Z615,Z615⟩,⟨(R u91 Z1384 91),(R (R Z5242 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2402 47),Z6138,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3208 u128 128),Z7109,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4676,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u91 Z1590 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2665 u123 123),Z6442,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3534,(R Z7337 u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7391 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z911,(R (R Z4744 u78 78) u79 79),Z911,Z911⟩,⟨Z1729,(R (R Z5592 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2704,(R Z6577 u104 104),Z2704,Z2704⟩⟩,⟨⟨Z248,Z3833,(R (R (R Z7684 u46 46) u64 64) u128 128),Z248⟩,⟨Z1115,(R Z4902 u78 78),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z5687,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z6796,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5042 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2207 47),Z5839,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2981 121),(R Z6997 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4455 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1469,(R (R Z5341 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2454,(R (R Z6232 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3359,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3679,(R Z7457 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4823 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1789,Z1789⟩,⟨(R u53 Z2731 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z306,Z3876,(R (R Z7753 u64 64) u128 128),Z306⟩,⟨Z1137,(R Z4941 u79 79),Z1137,Z1137⟩,⟨Z1978,(R Z5716 u106 106),Z1978,Z1978⟩,⟨Z2878,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z541 u79 79),(R Z4273 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1311,(R (R Z5115 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2254,Z5986,Z2254,Z2254⟩,⟨Z3093,(R (R Z7052 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u47 Z718 47),Z4520,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1498,Z5372,Z1498,Z1498⟩,⟨Z2560,Z6294,Z2560,Z2560⟩,⟨Z3424,(R (R Z7201 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,Z7522,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6722,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3993 u78 78),Z7810,(R u4 Z346 4)⟩,⟨Z1178,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1178,Z1178⟩,⟨Z2033,(R (R Z5753 u106 106) u109 109),Z2033,Z2033⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4372 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,Z5192,Z1336,Z1336⟩,⟨(R Z2291 u106 106),Z6074,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,(R Z7078 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z781 u32 32),Z4600,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1544,Z5409,Z1544,Z1544⟩,⟨Z2610,Z6364,Z2610,Z2610⟩,⟨Z3488,Z7296,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3780,(R (R Z7632 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R Z4876 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2782 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4066 u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,(R (R Z5012 u79 79) u106 106),Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z5792 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6937,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5246 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u47 Z2407 47),Z6162,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7118,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4706,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2671,Z6474,Z2671,Z2671⟩,⟨Z3555,Z7343,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7360,(R u1 Z12 1)⟩,⟨Z879,Z4726,Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5559 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z6510 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R (R Z7651 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1088,(R Z4888 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R (R Z5650 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6772,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4096 u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R Z5022 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨(R u57 Z2951 57),Z6952,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z653,(R (R Z4442 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1418 u27 27),Z5267,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2412 47),Z6174,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3323,(R (R Z7136 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7422 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z924,(R (R (R Z4755 u32 32) u78 78) u96 96),Z924,Z924⟩,⟨Z1750,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨Z2713,(R Z6606 u104 104),Z2713,Z2713⟩⟩,⟨⟨Z258,Z3854,(R (R (R Z7722 u64 64) u104 104) u128 128),Z258⟩,⟨Z1123,(R (R Z4913 u79 79) u109 109),Z1123,Z1123⟩,⟨Z1967,Z5698,Z1967,Z1967⟩,⟨(R u117 Z2836 117),(R Z6823 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4206,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5050 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2230,Z5854,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z7014,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z707,(R (R Z4463 u32 32) u96 96),Z707,Z707⟩,⟨Z1474,(R (R Z5348 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2493,Z6254,Z2493,Z2493⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,(R (R Z7768 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1158,(R (R Z4969 u79 79) u106 106),Z1158,Z1158⟩,⟨(R u47 Z1995 47),(R Z5725 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6886,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1319,(R (R Z5121 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2267,Z6022,Z2267,Z2267⟩,⟨(R (R Z3101 u123 123) u128 128),Z7059,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4554 u106 106),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1507,(R Z5379 u106 106),Z1507,Z1507⟩,⟨Z2582,Z6318,Z2582,Z2582⟩,⟨Z3441,Z7250,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4853 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R (R Z5634 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z6736,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4002 u78 78),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u68 Z361 68)⟩,⟨Z1183,(R Z4991 u79 79),Z1183,Z1183⟩,⟨Z2044,(R Z5774 u106 106),Z2044,Z2044⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4397,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1368 91),(R (R Z5235 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2388,(R (R Z6098 u64 64) u128 128),Z2388,Z2388⟩,⟨(R Z3183 u46 46),Z7087,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4624 u109 109),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),(R (R Z5509 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩,⟨Z3500,(R (R Z7306 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R Z7366 u46 46),(R u1 Z17 1)⟩,⟨Z890,(R (R Z4734 u78 78) u79 79),Z890,Z890⟩,⟨Z1706,Z5583,Z1706,Z1706⟩,⟨Z2692,Z6538,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3806,Z7665,(R u65 Z213 65)⟩,⟨Z1101,(R Z4893 u78 78),Z1101,Z1101⟩,⟨Z1925,Z5659,Z1925,Z1925⟩,⟨(R u53 Z2807 53),Z6781,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4137 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),(R (R Z5029 u79 79) u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2161 u46 46),(R Z5824 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2955 57),(R Z6965 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z658,(R (R Z4447 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1424 91),(R Z5286 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2416 47),Z6202,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3337,(R (R Z7151 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R Z7433 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z950,(R (R Z4789 u78 78) u106 106),Z950,Z950⟩,⟨(R Z1763 u106 106),(R (R Z5602 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2717,(R (R Z6626 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3861,Z7733,(R Z276 u78 78)⟩,⟨Z1127,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u104 104),Z5704,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6844 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4238,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1288,(R (R Z5060 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2240 u111 111) u123 123),Z5871,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3062,(R (R Z7021 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨Z711,(R (R Z4467 u32 32) u96 96),Z711,Z711⟩,⟨Z1479,Z5352,Z1479,Z1479⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6272 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3390,(R (R Z7187 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,Z7504,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R (R Z5621 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z3975 u78 78) u79 79),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1163,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5731 u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6892,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4303,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R Z5126 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2275,Z6034,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z759,(R Z4570 u106 106),Z759,Z759⟩,⟨Z1517,(R Z5396 u109 109),Z1517,Z1517⟩,⟨Z2600,(R Z6334 u46 46),Z2600,Z2600⟩,⟨Z3456,(R (R Z7264 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3754,(R (R Z7577 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z6742 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4022 u78 78),(R Z7835 u104 104),(R u68 Z372 68)⟩,⟨Z1192,(R (R Z5002 u79 79) u106 106),Z1192,Z1192⟩,⟨Z2052,(R Z5780 u106 106),Z2052,Z2052⟩,⟨(R u121 Z2939 121),Z6923,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z609,(R (R Z4422 u32 32) u96 96),Z609,Z609⟩,⟨(R u91 Z1375 91),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6114,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3205 u128 128),Z7098,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z811,Z4650,Z811,Z811⟩,⟨Z1568,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1568,Z1568⟩,⟨Z2649,(R Z6425 u104 104),Z2649,Z2649⟩,⟨Z3527,(R (R Z7331 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R Z7382 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z901,(R (R (R Z4741 u78 78) u79 79) u106 106),Z901,Z901⟩,⟨Z1723,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1723,Z1723⟩,⟨Z2700,Z6562,Z2700,Z2700⟩⟩,⟨⟨Z225,Z3828,(R (R (R Z7677 u64 64) u104 104) u128 128),Z225⟩,⟨Z1110,(R Z4898 u78 78),Z1110,Z1110⟩,⟨Z1940,(R Z5682 u109 109),Z1940,Z1940⟩,⟨(R u53 Z2817 53),(R Z6789 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z446,Z4166,Z446,Z446⟩,⟨(R u57 Z1253 57),(R (R Z5035 u79 79) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2195 47),(R Z5836 u109 109),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2976 121),Z6982,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z666,(R (R Z4451 u32 32) u96 96),Z666,Z666⟩,⟨(R Z1446 u96 96),Z5336,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2420 47),(R Z6218 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3353,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R Z7449 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R (R Z4813 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1782,(R (R Z5606 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z3873,(R (R Z7747 u64 64) u128 128),Z302⟩,⟨Z1132,(R Z4934 u79 79),Z1132,Z1132⟩,⟨Z1975,(R (R Z5709 u106 106) u109 109),Z1975,Z1975⟩,⟨Z2859,Z6861,Z2859,Z2859⟩⟩,⟨⟨Z523,(R (R Z4261 u32 32) u96 96),Z523,Z523⟩,⟨Z1302,Z5087,Z1302,Z1302⟩,⟨Z2245,Z5966,Z2245,Z2245⟩,⟨(R Z3075 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 Z715 47),Z4502,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1495,(R Z5365 u109 109),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6286,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,(R Z7196 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R (R Z7511 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3985 u78 78),(R Z7803 u104 104),(R u4 Z340 4)⟩,⟨Z1174,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1174,Z1174⟩,⟨(R (R Z2028 u104 104) u111 111),Z5749,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2918 57),Z6901,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4369 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1333,Z5177,Z1333,Z1333⟩,⟨Z2287,Z6054,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7072,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z773,(R Z4586 u106 106),Z773,Z773⟩,⟨Z1531,Z5405,Z1531,Z1531⟩,⟨Z2607,Z6354,Z2607,Z2607⟩,⟨Z3471,(R (R Z7292 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R (R Z7604 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R (R Z5642 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6748,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4038 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R Z5008 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5787 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2943 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z620,(R (R (R Z4429 u32 32) u96 96) u106 106),Z620,Z620⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5243 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u47 Z2403 47),(R Z6145 u104 104),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3209,(R Z7112 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z825 1),Z4682,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u91 Z1592 91),(R (R Z5517 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,(R (R Z6446 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3540,Z7338,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z913,(R (R Z4746 u78 78) u79 79),Z913,Z913⟩,⟨Z1734,(R (R Z5594 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2706,(R Z6578 u104 104),Z2706,Z2706⟩⟩,⟨⟨Z249,Z3835,(R (R Z7687 u64 64) u128 128),Z249⟩,⟨Z1116,(R Z4903 u78 78),Z1116,Z1116⟩,⟨(R Z1950 u46 46),Z5692,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2822 53),Z6809,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,Z4190,Z461,Z461⟩,⟨(R u121 Z1268 121),(R Z5043 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z5842,Z2213,Z2213⟩,⟨(R u57 Z3000 57),(R (R Z7000 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4457 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1470,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1470,Z1470⟩,⟨(R u47 Z2459 47),Z6234,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3373,(R (R Z7172 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4825 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z6666 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3877,(R (R (R Z7758 u64 64) u104 104) u128 128),Z310⟩,⟨Z1138,(R (R Z4944 u79 79) u109 109),Z1138,Z1138⟩,⟨(R u47 Z1982 47),Z5718,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2880 u64 64),(R (R Z6877 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,(R Z4274 u106 106),Z546,Z546⟩,⟨Z1313,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨Z2256,Z5990,Z2256,Z2256⟩,⟨Z3094,Z7053,Z3094,Z3094⟩⟩,⟨⟨Z719,Z4528,Z719,Z719⟩,⟨Z1499,(R Z5373 u106 106),Z1499,Z1499⟩,⟨Z2573,Z6298,Z2573,Z2573⟩,⟨Z3425,Z7230,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R (R Z7530 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z4848 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3994 u78 78),(R (R Z7811 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1179,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1179,Z1179⟩,⟨Z2036,(R Z5754 u106 106),Z2036,Z2036⟩,⟨(R u57 Z2926 57),Z6908,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4373,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R (R Z5195 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2292 u106 106),(R Z6077 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7080,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z783 u32 32),Z4604,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5412,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3489,Z7297,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3782,Z7641,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2783 117),Z6764,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,(R (R (R Z5013 u79 79) u106 106) u109 109),Z1215,Z1215⟩,⟨(R u121 Z2125 121),(R Z5794 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R Z6940 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5250 u109 109),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u47 Z2408 47),(R (R Z6166 u64 64) u128 128),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4707,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5534 u109 109),Z1659,Z1659⟩,⟨Z2672,(R (R Z6490 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3560,(R Z7349 u46 46),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30010 ok30010)
