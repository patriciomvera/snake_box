import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19516 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7600977387255553949740) (lf 155659) (lf 155659)) (node (lf 7583703081) (lf 972880880249536572) (lf 7583703081) (lf 7583703081)) (lf 680003) (lf 141304291885296)) (node (node (lf 3288604689) (lf 7600878312461798129716) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 1153018271159943182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17248755921) (lf 3309873)) (node (node (lf 14564139161) (lf 9371927887421373104206) (lf 14564139161) (lf 14564139161)) (node (lf 17047216310) (lf 828759094633889840) (lf 17047216310) (lf 17047216310)) (lf 1663147) (lf 3375473)) (node (node (lf 1324087979945549858) (lf 1022407285298987028) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6107521035) (lf 140751447752784) (lf 6107521035) (lf 6107521035)) (lf 9224480056518695862450) (lf 126456051843126))) (node (node (node (lf 335897) (lf 8855419034664868462636) (lf 335897) (lf 335897)) (node (lf 3959840803) (lf 1022431477910601798) (lf 3959840803) (lf 3959840803)) (lf 1531274456747098132) (lf 3326217)) (node (node (lf 5570207763) (lf 9371909858729212428340) (lf 5570207763) (lf 5570207763)) (node (lf 101717040758936) (lf 7674674278363839266836) (lf 101717040758936) (lf 101717040758936)) (lf 1859779) (lf 3375425)) (node (node (lf 12684894363) (lf 9372026971011221946454) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 96763332231216) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 3375485)) (node (node (lf 335911) (lf 846761398985261082) (lf 335911) (lf 335911)) (lf 100344827939109294114947140) (lf 17114783975) (lf 117661569302606))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 7969633027961332547596) (lf 33538930286613) (lf 33538930286613)) (lf 1108004270018969750) (lf 3211543)) (node (node (lf 12147957909) (lf 7600977394952135344186) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1153025968278323222) (lf 1548349) (lf 1548349)) (lf 843877) (lf 3457359)) (node (node (lf 1319065) (lf 9372081028500401651824) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419458) (lf 936849883737489464) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16040911055) (lf 112161729380396)) (node (node (lf 3959775243) (lf 1022424878559035428) (lf 3959775243) (lf 3959775243)) (lf 52232104501263) (lf 2056411) (lf 139652607492186))) (node (node (node (lf 918828891648401546) (lf 119861129461846) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 846753702068322316) (lf 1499191) (lf 1499191)) (lf 137453652033690) (lf 3178789)) (node (node (lf 3825410071) (lf 9372080998813587701818) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1153024869437767712) (lf 16980091067) (lf 16980091067)) (lf 909411) (lf 3162463)) (node (node (lf 10773348927599102173218) (lf 124803965763596) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5973286981) (lf 972880879779774524) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 2080894)) (node (node (lf 97318390292621) (lf 846777891659677752) (lf 97318390292621) (lf 97318390292621)) (lf 12396576851988690042896) (lf 14093884496544902529118) (lf 138550008840236)))) (node (node (node (node (lf 548899) (lf 8486421102795223040044) (lf 548899) (lf 548899)) (node (lf 132503030833297) (lf 103360737558588) (lf 132503030833297) (lf 132503030833297)) (lf 14698602707) (lf 3227907)) (node (node (lf 10805715087) (lf 7600896326860307644468) (lf 10805715087) (lf 10805715087)) (node (lf 3825655861) (lf 1153022669206519822) (lf 3825655861) (lf 3825655861)) (lf 17181638864) (lf 3424565)) (node (node (lf 1270046982567772170) (lf 9298194954321929224270) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228325409) (lf 846773493277622320) (lf 4228325409) (lf 4228325409)) (lf 7584194605) (lf 3359091)) (node (node (lf 100616656707747) (lf 1022420479438716948) (lf 100616656707747) (lf 100616656707747)) (lf 13758980235) (lf 138554908639412) (lf 117660227125306))) (node (node (node (lf 1253521) (lf 9372080991117006307372) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 124808529150032) (lf 12148170915) (lf 12148170915)) (lf 52232775720983) (lf 3260685)) (node (node (lf 10134659219) (lf 9371927873127721943092) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 1153024868632461332) (lf 33539064422427) (lf 33539064422427)) (lf 1099008066820260036) (lf 3178821)) (node (node (lf 10805747853) (lf 9298185953719744233562) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 846777891324133432) (lf 13624729795) (lf 13624729795)) (lf 15906480301) (lf 3473789)) (node (node (lf 3825606697) (lf 124804905271322) (lf 3825606697) (lf 3825606697)) (lf 130306155323589) (lf 16577781943) (lf 131955220676686))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (node (lf 11363464596172608782356) (lf 675616916227932172) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 729161) (lf 3326231)) (node (node (lf 1252047977019793426) (lf 8855355991966666555450) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 33539064504365) (lf 792718202986954778) (lf 33539064504365) (lf 33539064504365)) (lf 7584129097) (lf 3260753)) (node (node (lf 2885984291) (lf 1022399588180606988) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511682) (lf 1153040264211398712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7583965233) (lf 139649520484396)) (node (node (lf 11611234443) (lf 1022424878693253158) (lf 11611234443) (lf 11611234443)) (lf 114912858267791) (lf 1711436586065690684) (lf 139653412798566))) (node (node (node (lf 9664848010) (lf 138553095848026) (lf 9664848010) (lf 9664848010)) (node (lf 31339772698647) (lf 7969885229540465754124) (lf 31339772698647) (lf 31339772698647)) (lf 8389369947) (lf 3309861)) (node (node (lf 5972893717) (lf 8486484170782192386124) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 87967239208992) (lf 16980091053) (lf 16980091053)) (lf 811051) (lf 3342687)) (node (node (lf 125905692565667) (lf 1022408384407977998) (lf 125905692565667) (lf 125905692565667)) (node (lf 729161) (lf 140750105591868) (lf 729161) (lf 729161)) (lf 2023669) (lf 113261777895476)) (node (node (lf 130304812916909) (lf 101161714286648) (lf 130304812916909) (lf 130304812916909)) (lf 14027448525) (lf 141304358953151) (lf 7600869300864496861228)))) (node (node (node (node (lf 1597579) (lf 8486430109994477797420) (lf 1597579) (lf 1597579)) (node (lf 131953274978448) (lf 1022424880303865918) (lf 131953274978448) (lf 131953274978448)) (lf 14698569875) (lf 3514795)) (node (node (lf 11879456909) (lf 7600977391653600460852) (lf 11879456909) (lf 11879456909)) (node (lf 466997) (lf 7969930266636251168782) (lf 466997) (lf 466997)) (lf 140751985574048) (lf 3424567)) (node (node (lf 12550627475) (lf 8855419057754612645974) (lf 12550627475) (lf 12550627475)) (node (lf 4094042145) (lf 7674728336952530599984) (lf 4094042145) (lf 4094042145)) (lf 8389501005) (lf 3539315)) (node (node (lf 126455112851618) (lf 124804502618132) (lf 126455112851618) (lf 126455112851618)) (lf 14698504387) (lf 974935) (lf 139650460008506))) (node (node (node (lf 1646745) (lf 119858847760436) (lf 1646745) (lf 1646745)) (node (lf 12282388627) (lf 124809066037336) (lf 12282388627) (lf 12282388627)) (lf 103367511405016791359471638) (lf 3211535)) (node (node (lf 14161207443) (lf 9372080995515052818484) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 1153009475603660822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1892455) (lf 3342661)) (node (node (lf 846764701211852940) (lf 9298239996915272777818) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940561512800755778) (lf 7674728341350577111096) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7584211023) (lf 3383707)) (node (node (lf 11879653543) (lf 1022425977802244128) (lf 11879653543) (lf 11879653543)) (lf 1062963875027697804) (lf 729145) (lf 125358687682646))) (node (node (node (lf 1206988890464952330) (lf 139650460008506) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 103916265447589) (lf 7674593209172499939340) (lf 103916265447589) (lf 103916265447589)) (lf 119311374549144) (lf 3277083)) (node (node (lf 118209782145171) (lf 9371873833230728282170) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 140747823874074) (lf 8389107765) (lf 8389107765)) (lf 925769) (lf 3490133)) (node (node (lf 12013838499) (lf 1022408384273760268) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278210) (lf 855787289467928636) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 141303419117745) (lf 1671244)) (node (node (lf 24741897609229) (lf 846773493613166640) (lf 24741897609229) (lf 24741897609229)) (lf 8781587041621250719886) (lf 141304224653501) (lf 100067101294636))) (node (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1153035863212032012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232909938767) (lf 3260711)) (node (node (lf 10268893333) (lf 9371972922318135263308) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 1153024869706203172) (lf 8523341883) (lf 8523341883)) (lf 1941731) (lf 3457381)) (node (node (lf 125906229502117) (lf 1022424877082640398) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 1153035866970128452) (lf 14027399365) (lf 14027399365)) (lf 2023651) (lf 131953475846196)) (node (node (lf 6936768500368374268044) (lf 140752723574840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16174948557) (lf 9445881521099734106302) (lf 8855247897879028072492)))) (node (node (node (node (lf 106663500726410) (lf 9298122878036193493036) (lf 106663500726410) (lf 106663500726410)) (node (lf 3959857203) (lf 1022435875822960708) (lf 3959857203) (lf 3959857203)) (lf 6241853461) (lf 3211529)) (node (node (lf 14027202705) (lf 8412643138097551884340) (lf 14027202705) (lf 14027202705)) (node (lf 101717107974297) (lf 140747018567694) (lf 101717107974297) (lf 101717107974297)) (lf 811075) (lf 3473723)) (node (node (lf 14698373275) (lf 8855464093750886432854) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969645944864) (lf 1153030368069730352) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 16980517101) (lf 3424633)) (node (node (lf 1384489) (lf 1022424877619511318) (lf 1384489) (lf 1384489)) (lf 51132727140421) (lf 8523800631) (lf 126457528238156))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 17181728860) (lf 31339638579221) (lf 31339638579221)) (lf 118211661586583) (lf 3227925)) (node (node (lf 3556974613) (lf 9371873831031705026614) (lf 3556974613) (lf 3556974613)) (node (lf 9224227824150620029082) (lf 7969822184643240591382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108016365720846502) (lf 3293511)) (node (node (lf 103364428988556) (lf 9372026978707803340900) (lf 103364428988556) (lf 103364428988556)) (node (lf 125357748953282) (lf 7969885253729721565240) (lf 125357748953282) (lf 125357748953282)) (lf 16175194343) (lf 3539327)) (node (node (lf 12416589993) (lf 140752723378208) (lf 12416589993) (lf 12416589993)) (lf 52232238784583) (lf 1007707) (lf 125358956118106))) (node (node (node (lf 11610988683) (lf 138552156323916) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 7674674273965792755724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 52232909840411) (lf 3277089)) (node (node (lf 117659959230615) (lf 9371927876426256826426) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107381) (lf 1153018272367902752) (lf 12685107381) (lf 12685107381)) (lf 893027) (lf 3440987)) (node (node (lf 55528894308389) (lf 1022425976460066828) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 882808887366418492) (lf 5436416071) (lf 5436416071)) (lf 9445818464107209818288) (lf 1867876)) (node (node (lf 33538124849165) (lf 1022435874480783408) (lf 33538124849165) (lf 33538124849165)) (lf 1712209) (lf 1153060609606910140) (lf 119858310889516))) (node (node (node (lf 5435957263) (lf 138554572243056) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 7674512145478718750734) (lf 105015777091735) (lf 105015777091735)) (lf 12913288357382577635406) (lf 3244331)) (node (node (lf 12416393365) (lf 9372081008709192351820) (lf 12416393365) (lf 12416393365)) (node (lf 12819316918) (lf 1153025969352065062) (lf 12819316918) (lf 12819316918)) (lf 1958091) (lf 3342697)) (node (node (lf 1026919682631049378) (lf 124804099964942) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302231115) (lf 1153035867104346182) (lf 5302231115) (lf 5302231115)) (lf 2056371) (lf 113261912113206)) (node (node (lf 8707709976289488437388) (lf 1022424880169648188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8855378520966094717072) (lf 141304359002353) (lf 7527109346167288709164))))) (node (node (node (node (node (lf 286731) (lf 7896125292435443646508) (lf 286731) (lf 286731)) (node (lf 7583703057) (lf 1022435875286089788) (lf 7583703057) (lf 7583703057)) (lf 679955) (lf 3162371)) (node (node (lf 5436088337) (lf 8043600170231632674868) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 7305739393590442262542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564335777) (lf 3162419)) (node (node (lf 1269787) (lf 8486529207877977800782) (lf 1269787) (lf 1269787)) (node (lf 4228358193) (lf 828759094768107568) (lf 4228358193) (lf 4228358193)) (lf 9224444023323630321834) (lf 3408241)) (node (node (lf 1324114368224616482) (lf 1022413882368851988) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893214411) (lf 140751447769168) (lf 13893214411) (lf 13893214411)) (lf 16980549861) (lf 139650191573046))) (node (node (node (lf 598041) (lf 9298140892434703007788) (lf 598041) (lf 598041)) (node (lf 92484965266054652776169490) (lf 124807858061382) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1531274456344330260) (lf 3178765)) (node (node (lf 1812127763) (lf 8412697181293080428596) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 7231970434992514236436) (lf 101716906541208) (lf 101716906541208)) (lf 1859747) (lf 3408193)) (node (node (lf 10403094669) (lf 9372081014206750490710) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 140749300269104) (lf 13356277955) (lf 13356277955)) (lf 15906676909) (lf 3391869)) (node (node (lf 3288670245) (lf 1022424877887946778) (lf 3288670245) (lf 3288670245)) (lf 100344827939109294114947084) (lf 17114783959) (lf 119860592590926))) (node (node (node (lf 10403029131) (lf 131953610063926) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 639588119208902668) (lf 31339638464533) (lf 31339638464533)) (lf 1108003719927611542) (lf 3227927)) (node (node (lf 98966248267922) (lf 8043699252721969889338) (lf 98966248267922) (lf 98966248267922)) (node (lf 4094124085) (lf 891795195900248086) (lf 4094124085) (lf 4094124085)) (lf 925799) (lf 3178833)) (node (node (lf 1319057) (lf 138001326563388) (lf 1319057) (lf 1319057)) (node (lf 12027736546106405347394) (lf 936849883871707192) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 17114718415) (lf 119858310889516)) (node (node (lf 10994520700901422022666) (lf 124805576359972) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 100949364581849158054887438) (lf 2056379) (lf 126459138850916))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 1153024868095590412) (lf 34638441930791) (lf 34638441930791)) (lf 137453651968154) (lf 3195173)) (node (node (lf 5972893719) (lf 8486430127586663841868) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 855771896305139744) (lf 12685058221) (lf 12685058221)) (lf 909387) (lf 3244383)) (node (node (lf 99517145063587) (lf 1022398488803180558) (lf 99517145063587) (lf 99517145063587)) (node (lf 598085) (lf 1153040264479834172) (lf 598085) (lf 598085)) (lf 974899) (lf 100067638165556)) (node (node (lf 103915728511141) (lf 1022420481854636088) (lf 103915728511141) (lf 103915728511141)) (lf 101553901283135817486237712) (lf 14093884496544902529086) (lf 139649520484396)))) (node (node (node (node (lf 1161964990027153418) (lf 8855355984270085161004) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318323159184) (lf 140750105632828) (lf 97318323159184) (lf 97318323159184)) (lf 14430134467) (lf 3260675)) (node (node (lf 11879456911) (lf 8412553066105004310580) (lf 11879456911) (lf 11879456911)) (node (lf 31339772813353) (lf 1153024868229808142) (lf 31339772813353) (lf 31339772813353)) (lf 14497218720) (lf 3473717)) (node (node (lf 1270064574753816586) (lf 9371981930616901648462) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228259873) (lf 1153024870511509552) (lf 4228259873) (lf 4228259873)) (lf 8389501029) (lf 3391859)) (node (node (lf 127005875314855) (lf 1022424877485293588) (lf 127005875314855) (lf 127005875314855)) (lf 13893198019) (lf 2023543) (lf 119859250413626))) (node (node (node (lf 1384593) (lf 100067638165556) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 124808529166416) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3293453)) (node (node (lf 10403094675) (lf 8855464075059188760628) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 7969930269934786052116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1099008066820260004) (lf 3195205)) (node (node (lf 12684894357) (lf 8855473103149164445786) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 1153024871048380472) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 3506557)) (node (node (lf 401449) (lf 846764697520144416) (lf 401449) (lf 401449)) (lf 114912724033677) (lf 16577650871) (lf 138552290541646))) (node (node (node (lf 7453250302387237781643) (lf 119859250413626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363446580124630417428) (lf 6493974566855176880140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 729113) (lf 3162395)) (node (node (lf 1252047979033067543) (lf 9371864826031473524794) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 68723570860085) (lf 1153018271965249562) (lf 68723570860085) (lf 68723570860085)) (lf 7584129065) (lf 3342673)) (node (node (lf 3422904355) (lf 1022401787203895308) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 101161378742328) (lf 127008023044291) (lf 127008023044291)) (lf 13577312605488510795824) (lf 1474612)) (node (node (lf 12550758563) (lf 124805710577702) (lf 12550758563) (lf 12550758563)) (lf 131405666967695) (lf 1711436586065559612) (lf 138554572243056))) (node (node (node (lf 113259362508938) (lf 139652607492186) (lf 113259362508938) (lf 113259362508938)) (node (lf 34638307581975) (lf 7969930265536739541004) (lf 34638307581975) (lf 34638307581975)) (lf 68725718605901) (lf 3162407)) (node (node (lf 3825475609) (lf 9371927886321861476428) (lf 3825475609) (lf 3825475609)) (node (lf 1135011022429913260) (lf 792723700679311396) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 614443) (lf 3514795)) (node (node (lf 125906229436579) (lf 1022413881966198798) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1153030369009254462) (lf 13490512069) (lf 13490512069)) (lf 2007267) (lf 119858847760436)) (node (node (lf 130304007577741) (lf 124806918537272) (lf 130304007577741) (lf 130304007577741)) (lf 132505178595533) (lf 141304358887615) (lf 8043591158634331406380)))) (node (node (node (node (lf 1335443) (lf 8855364991469339918380) (lf 1335443) (lf 1335443)) (node (lf 1080961228892078224) (lf 104460249169982) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6241853523) (lf 3547567)) (node (node (lf 14026940557) (lf 8412634130898297126964) (lf 14026940557) (lf 14026940557)) (node (lf 466985) (lf 936826794127523854) (lf 466985) (lf 466985)) (lf 140751985574048) (lf 3359035)) (node (node (lf 14698111123) (lf 9298140915524447191126) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 7969876242132420296752) (lf 3825606689) (lf 3825606689)) (lf 8389500973) (lf 3252619)) (node (node (lf 1035927981128999074) (lf 140752723279892) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14698504331) (lf 974903) (lf 117661435084876))) (node (node (node (lf 1646761) (lf 125356405981236) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 140752723837016) (lf 12550824099) (lf 12550824099)) (lf 119311441748119) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 7600977392753112088630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 1153012774138593302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7986798631) (lf 3162439)) (node (node (lf 87971266199692) (lf 9372081016405773746266) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 882806688208945208) (lf 125907840311491) (lf 125907840311491)) (lf 8523735143) (lf 3408255)) (node (node (lf 12416524455) (lf 1022431475360464928) (lf 12416524455) (lf 12416524455)) (lf 1062962225558880396) (lf 206716105588792) (lf 126458199326806))) (node (node (node (lf 1207006482650996746) (lf 117661435084876) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 103916265447573) (lf 792710506539778060) (lf 103916265447573) (lf 103916265447573)) (lf 1794139) (lf 3178785)) (node (node (lf 100065759912082) (lf 8486466146488078221370) (lf 100065759912082) (lf 100065759912082)) (node (lf 8389107757) (lf 1153012774809681952) (lf 8389107757) (lf 8389107757)) (lf 925737) (lf 3424599)) (node (node (lf 11476983971) (lf 1022413881831981068) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789314) (lf 1153025970828460092) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1153054011731837136) (lf 1687630)) (node (node (lf 33538393350181) (lf 1022424879364341808) (lf 33538393350181) (lf 33538393350181)) (lf 1071971074416656526) (lf 1153060609606975724) (lf 102266124582956))) (node (node (node (lf 1140973581) (lf 131956831289446) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 972854491634925580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 69825364451415) (lf 3309863)) (node (node (lf 10805780631) (lf 8855473095452583051340) (lf 10805780631) (lf 10805780631)) (node (lf 8523341879) (lf 6789194543922755797030) (lf 8523341879) (lf 8523341879)) (lf 1941707) (lf 3506533)) (node (node (lf 810742502202319010) (lf 1022425976594284558) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 140750642446404) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 138550545711156)) (node (node (lf 8707709976289488486564) (lf 140749837393976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432081) (lf 1153061709118619838) (lf 9297969755648862617644)))) (node (node (node (node (lf 204817) (lf 9371909854331165917228) (lf 204817) (lf 204817)) (node (lf 3959873587) (lf 124807723843652) (lf 3959873587) (lf 3959873587)) (lf 5973254165) (lf 3227913)) (node (node (lf 1204243) (lf 8855364995867386429492) (lf 1204243) (lf 1204243)) (node (lf 833265998702641304) (lf 140747018584078) (lf 833265998702641304) (lf 833265998702641304)) (lf 811043) (lf 3506491)) (node (node (lf 981886983751221386) (lf 9298185951520720978006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441185969377509408) (lf 1153035865627951152) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 16175177933) (lf 3449251)) (node (node (lf 2751782949) (lf 124804636835862) (lf 2751782949) (lf 2751782949)) (lf 44535388872717) (lf 7986798679) (lf 131955086458956))) (node (node (node (lf 1812045835) (lf 112162400469046) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834773) (lf 5903597691702104670220) (lf 33538661834773) (lf 33538661834773)) (lf 1108004270019068102) (lf 3277077)) (node (node (lf 1243022086067363858) (lf 8486466144289054965814) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9224227824150619963546) (lf 828744801116946454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1108012517094375590) (lf 3342663)) (node (node (lf 103364831641740) (lf 9372081021903331885156) (lf 103364831641740) (lf 103364831641740)) (node (lf 125358017388738) (lf 891813887597920312) (lf 125358017388738) (lf 125358017388738)) (lf 17114734831) (lf 1409068)) (node (node (lf 1400875) (lf 1022418281489170468) (lf 1400875) (lf 1400875)) (lf 44535523106831) (lf 1007675) (lf 126458467762266))) (node (node (node (lf 13758472331) (lf 139651667968076) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 7969822179145682452492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 104576584825608357357961290) (lf 3326241)) (node (node (lf 1253401) (lf 8855464078357723643962) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 828750298675085344) (lf 139100906021045) (lf 139100906021045)) (lf 1007725) (lf 3473755)) (node (node (lf 55528894341157) (lf 1022431474018287628) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1153029269363392572) (lf 5973286983) (lf 5973286983)) (lf 1153054011731607728) (lf 1884262)) (node (node (lf 90673421238059478307651620) (lf 124806381666352) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 62127843434573) (lf 1139548161054703804) (lf 125355869110316))) (node (node (node (lf 2214731789) (lf 139654083887216) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 675618015739559950) (lf 101717107859607) (lf 101717107859607)) (lf 1576312102422495310) (lf 3375405)) (node (node (lf 14563877013) (lf 9298122896727891165262) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044470) (lf 972868785286086694) (lf 139650796044470) (lf 139650796044470)) (lf 1958059) (lf 3359083)) (node (node (lf 1026919682631073957) (lf 124804099981326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6107537483) (lf 140750776664134) (lf 6107537483) (lf 6107537483)) (lf 1859795) (lf 117659958689846)) (node (node (lf 1450033) (lf 891816086956720188) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 17249067261) (lf 7896044227642150830124))))) (node (node (node (node (node (lf 548875) (lf 8043699245025388494892) (lf 548875) (lf 548875)) (node (lf 11216124826914660876304) (lf 103360737542204) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6107619411) (lf 3187075)) (node (node (lf 5436219409) (lf 9371765743541136310324) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 7674674275065304383502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17248755873) (lf 3309875)) (node (node (lf 50031738707987) (lf 8855464089352839921742) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228358177) (lf 1153022671488221232) (lf 4228358177) (lf 4228358177)) (lf 8389533805) (lf 3457393)) (node (node (lf 10847144912192706764834) (lf 1022418280415428628) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13758980291) (lf 140751984623704) (lf 13758980291) (lf 13758980291)) (lf 16980549813) (lf 112162668904506))) (node (node (node (lf 598057) (lf 9371927868729675431980) (lf 598057) (lf 598057)) (node (lf 12282405043) (lf 124807858077766) (lf 12282405043) (lf 12282405043)) (lf 1761367) (lf 3195149)) (node (node (lf 3422740499) (lf 8855419039062914973748) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 7969840197942238478356) (lf 1531963) (lf 1531963)) (lf 6778560549) (lf 3522881)) (node (node (lf 12684845205) (lf 8486529214475047567450) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 140749300285488) (lf 13624713411) (lf 13624713411)) (lf 16980484301) (lf 3416479)) (node (node (lf 3825541157) (lf 1022425977399590938) (lf 3825541157) (lf 3825541157)) (lf 100344827939107644646129676) (lf 17114783927) (lf 125358150811726))) (node (node (node (lf 10403045515) (lf 112162668904506) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 6789068428839538032652) (lf 33538661720085) (lf 33538661720085)) (lf 1777753) (lf 3277079)) (node (node (lf 1237015) (lf 8412634134196832010298) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 936831192174034966) (lf 4094124077) (lf 4094124077)) (lf 7584145481) (lf 3211601)) (node (node (lf 1335331) (lf 1022395190134030348) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858498) (lf 1153035866164822072) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1974385) (lf 131952938975276)) (node (node (lf 11611234467) (lf 140752723410980) (lf 11611234467) (lf 11611234467)) (lf 114912858300615) (lf 2072701) (lf 139653278580836))) (node (node (node (lf 148435143614474) (lf 125358956118106) (lf 148435143614474) (lf 148435143614474)) (node (lf 34638441930775) (lf 1153029266142167052) (lf 34638441930775) (lf 34638441930775)) (lf 1126020317460381850) (lf 3227941)) (node (node (lf 2214797333) (lf 8855401037858544992332) (lf 2214797333) (lf 2214797333)) (node (lf 139100905971885) (lf 1153025968949411872) (lf 139100905971885) (lf 139100905971885)) (lf 909355) (lf 3277151)) (node (node (lf 125905424130211) (lf 1022399588314824718) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973352521) (lf 103360401997884) (lf 5973352521) (lf 5973352521)) (lf 811059) (lf 102266661453876)) (node (node (lf 97318390243469) (lf 855785090914435128) (lf 97318390243469) (lf 97318390243469)) (lf 12396716465226540187664) (lf 14093884496544902398014) (lf 6862999537914772619308)))) (node (node (node (node (lf 1204363) (lf 9371864818334892130348) (lf 1204363) (lf 1204363)) (node (lf 131953275011240) (lf 140750105829436) (lf 131953275011240) (lf 131953275011240)) (lf 14430134419) (lf 3293443)) (node (node (lf 14026940559) (lf 9297996781644673400884) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 7969885230639977381902) (lf 3825655861) (lf 3825655861)) (lf 17181638816) (lf 3522869)) (node (node (lf 1270064576834265106) (lf 9298239990318203011150) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4094107697) (lf 855780692398161968) (lf 4094107697) (lf 4094107697)) (lf 7315693645) (lf 3424627)) (node (node (lf 127005875298467) (lf 1022431474555158548) (lf 127005875298467) (lf 127005875298467)) (lf 14698537163) (lf 1040503) (lf 125356808634426))) (node (node (node (lf 1646737) (lf 102266661453876) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 140752723771472) (lf 12550856883) (lf 12550856883)) (lf 52232641470487) (lf 3326221)) (node (node (lf 10403111059) (lf 9371972909123995729972) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1153035863748902932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1062975421309026468) (lf 3227973)) (node (node (lf 12684894349) (lf 9298194960918998990938) (lf 12684894349) (lf 12684894349)) (node (lf 6778560579) (lf 855785090444673080) (lf 6778560579) (lf 6778560579)) (lf 7584211047) (lf 3539325)) (node (node (lf 466985) (lf 1022420480244023328) (lf 466985) (lf 466985)) (lf 1062963875027697860) (lf 974937) (lf 139651802185806))) (node (node (node (lf 1155085) (lf 125356808634426) (lf 1155085) (lf 1155085)) (node (lf 11363464594523139899412) (lf 738667311011233804) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14564384969) (lf 3195163)) (node (node (lf 1252047979033059346) (lf 8043708259921224646714) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 68723570860077) (lf 1153022670011826202) (lf 68723570860077) (lf 68723570860077)) (lf 827465) (lf 3375445)) (node (node (lf 87650737709102135901454371) (lf 1022405085738827788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023109831) (lf 140749837140024) (lf 127008023109831) (lf 127008023109831)) (lf 141303419363537) (lf 1490998)) (node (node (lf 12550758539) (lf 140752723427366) (lf 12550758539) (lf 12550758539)) (lf 1071971074416656582) (lf 14020088513050138345532) (lf 139654889193596))) (node (node (node (lf 113259362508938) (lf 126459138850916) (lf 113259362508938) (lf 113259362508938)) (node (lf 65425170161703) (lf 936825694481678348) (lf 65425170161703) (lf 65425170161703)) (lf 8389369933) (lf 3211559)) (node (node (lf 5972959257) (lf 8486529206778466173004) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 1153018272636338212) (lf 1564735) (lf 1564735)) (lf 109412288176133264657432618) (lf 3375461)) (node (node (lf 99517413531813) (lf 1022418280012775438) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 1153040264614051902) (lf 14027399367) (lf 14027399367)) (lf 2007251) (lf 125356405981236)) (node (node (lf 103915460010125) (lf 101163324899384) (lf 103915460010125) (lf 103915460010125)) (lf 16174948559) (lf 140204310388927) (lf 8412526040109193527340)))) (node (node (node (node (lf 1597587) (lf 8412679162496524402732) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1022425980218163268) (lf 1466419) (lf 1466419)) (lf 5973368853) (lf 3383707)) (node (node (lf 11879587985) (lf 8855355988668131672116) (lf 11879587985) (lf 11879587985)) (node (lf 466969) (lf 1153035863346249742) (lf 466969) (lf 466969)) (lf 827491) (lf 3391803)) (node (node (lf 12550627467) (lf 9371927891819419615318) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969646010416) (lf 882802290296651824) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 7315497005) (lf 3375481)) (node (node (lf 126456052383911) (lf 1022413882503069718) (lf 126456052383911) (lf 126456052383911)) (lf 1679437) (lf 8523800679) (lf 119860458373196))) (node (node (node (lf 109962438312080) (lf 126455917625396) (lf 109962438312080) (lf 109962438312080)) (node (lf 12550824083) (lf 15234482268) (lf 12550824083) (lf 12550824083)) (lf 119311441649815) (lf 3260687)) (node (node (lf 1220629) (lf 7896125297933001785398) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 1153018271696814102) (lf 105016045559963) (lf 105016045559963)) (lf 6912794663) (lf 3227975)) (node (node (lf 103364831690900) (lf 9298194966416557129828) (lf 103364831690900) (lf 103364831690900)) (node (lf 112163609419970) (lf 1153029269094957112) (lf 112163609419970) (lf 112163609419970)) (lf 7449927759) (lf 3441023)) (node (node (lf 11879653541) (lf 1022435873407041568) (lf 11879653541) (lf 11879653541)) (lf 1062963875027648652) (lf 1024123) (lf 138552827412566))) (node (node (node (lf 9887797121270329483274) (lf 119860458373196) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101716973625493) (lf 1153018271025725452) (lf 101716973625493) (lf 101716973625493)) (lf 52233044189267) (lf 3211553)) (node (node (lf 117657945956498) (lf 9371909862027747311674) (lf 117657945956498) (lf 117657945956498)) (node (lf 68723570810925) (lf 792721501521838112) (lf 68723570810925) (lf 68723570810925)) (lf 13282160192310947151912) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 846753702403866636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865450695) (lf 7969876248729490063420) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1153054011731837104) (lf 1753174)) (node (node (lf 26941055082509) (lf 1022425978875985968) (lf 26941055082509) (lf 26941055082509)) (lf 1071971074416623758) (lf 9445872513900345131196) (lf 113261241024556))) (node (node (node (lf 2214731791) (lf 138553901154406) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957911) (lf 76972122931212) (lf 101717107957911) (lf 101717107957911)) (lf 69825364451407) (lf 3326247)) (node (node (lf 12416393367) (lf 9371981929517390020684) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1153022670817132582) (lf 69823216705591) (lf 69823216705591)) (lf 1941675) (lf 3539301)) (node (node (lf 1026915284316102818) (lf 1022431474152505358) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14564335817) (lf 140750642462788) (lf 14564335817) (lf 14564335817)) (lf 2023603) (lf 139650057355316)) (node (node (lf 8707709976289488486540) (lf 855787289937690684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16174948553) (lf 1153061709118554302) (lf 9371756731943835041836)))) (node (node (node (node (lf 335889) (lf 8412697176895033917484) (lf 335889) (lf 335889)) (node (lf 3691405347) (lf 124807723860036) (lf 3691405347) (lf 3691405347)) (lf 6241689621) (lf 3260681)) (node (node (lf 1543675923) (lf 9298086853637220974644) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857256) (lf 720657310548230164) (lf 101717040857256) (lf 101717040857256)) (lf 1876195) (lf 3522875)) (node (node (lf 10805797013) (lf 8855473100950141190230) (lf 10805797013) (lf 10805797013)) (node (lf 1441184869865881632) (lf 972874282844225584) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 16175177901) (lf 3187075)) (node (node (lf 3288670247) (lf 1022405086678351898) (lf 3288670247) (lf 3288670247)) (lf 51132727140365) (lf 7986798647) (lf 138552156323916))) (node (node (node (lf 2885787659) (lf 119858981978166) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 6493893502061884063756) (lf 29140480991253) (lf 29140480991253)) (lf 972895731106496662) (lf 3293461)) (node (node (lf 10268876947) (lf 8486529194683838267446) (lf 10268876947) (lf 10268876947)) (node (lf 9224218816401005428890) (lf 1153022669743390742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076870067985174806694) (lf 3457357)) (node (node (lf 1318945) (lf 9298240003512342544486) (lf 1318945) (lf 1318945)) (node (lf 125358017413317) (lf 1153030368606601272) (lf 125358017413317) (lf 125358017413317)) (lf 16175194319) (lf 98967589650476)) (node (node (lf 3959791659) (lf 846766896543399972) (lf 3959791659) (lf 3959791659)) (lf 61029271347279) (lf 2072827) (lf 131956025983066))) (node (node (node (lf 11611021453) (lf 126457662455886) (lf 11611021453) (lf 11611021453)) (node (lf 9002839869819446395028) (lf 828739303424589836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 104576584816600607743361050) (lf 3359011)) (node (node (lf 1677910037) (lf 9371972912422530613306) (lf 1677910037) (lf 1677910037)) (node (lf 12685107373) (lf 1153022670414479392) (lf 12685107373) (lf 12685107373)) (lf 893003) (lf 3490139)) (node (node (lf 10773132750418941878306) (lf 1022435872064864268) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 598087) (lf 1153030368875036732) (lf 598087) (lf 598087)) (lf 1153054011597390000) (lf 1966192)) (node (node (lf 90673421238059478307651596) (lf 124806381682736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 62127843434513) (lf 2089087) (lf 126455380754476))) (node (node (node (lf 3288473613) (lf 139654889193596) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 6493974567954688507918) (lf 135802102669463) (lf 135802102669463)) (lf 1576329145188302934) (lf 3440941)) (node (node (lf 12416458905) (lf 8855419053356566134862) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 91265774092326) (lf 139650796044470) (lf 139650796044470)) (lf 1859787) (lf 3457387)) (node (node (lf 1368103) (lf 140752723230734) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 140750776680518) (lf 6107553867) (lf 6107553867)) (lf 1859763) (lf 119858981978166)) (node (node (lf 7583703085) (lf 1022425979681292348) (lf 7583703085) (lf 7583703085)) (lf 712787) (lf 17249067249) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 286739) (lf 8412634126500250615852) (lf 286739) (lf 286739)) (node (lf 132503030833321) (lf 124807186972732) (lf 132503030833321) (lf 132503030833321)) (lf 6107586579) (lf 3195139)) (node (node (lf 9731956877) (lf 7527109350565335220276) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 828740403070435342) (lf 1515577) (lf 1515577)) (lf 17248690337) (lf 3375413)) (node (node (lf 50031738707979) (lf 9298185947122674466894) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228325425) (lf 846773493143404592) (lf 4228325425) (lf 4228325425)) (lf 7584194637) (lf 3482023)) (node (node (lf 1324114369164148775) (lf 846758100450377748) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 14698520779) (lf 17180639324) (lf 14698520779) (lf 14698520779)) (lf 16443547829) (lf 113262180548666))) (node (node (node (lf 1188989886728962064) (lf 8855473077860397006892) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12550840499) (lf 1022435876628267088) (lf 12550840499) (lf 12550840499)) (lf 52232775721031) (lf 3244301)) (node (node (lf 3422773267) (lf 9298140896832749518900) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 846758099980615700) (lf 33539064487979) (lf 33539064487979)) (lf 13134568224772871192612) (lf 3547567)) (node (node (lf 12684845197) (lf 8855464095949909688410) (lf 12684845197) (lf 12684845197)) (node (lf 14161584323) (lf 846777891189915704) (lf 14161584323) (lf 14161584323)) (lf 16980484269) (lf 3441021)) (node (node (lf 335909) (lf 1022435873004388378) (lf 335909) (lf 335909)) (lf 114912724082885) (lf 16577781975) (lf 126457662455886))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 7969660049559096819724) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 729175) (lf 3293463)) (node (node (lf 1252030384833749010) (lf 8486421110491804434490) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 8389107771) (lf 1153035863883120662) (lf 8389107771) (lf 8389107771)) (lf 925797) (lf 3244369)) (node (node (lf 2617548835) (lf 1022398488668962828) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854519879) (lf 972878680890736696) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 7584210993) (lf 138550008840236)) (node (node (lf 12550774955) (lf 846767996055027750) (lf 12550774955) (lf 12550774955)) (lf 114912858300559) (lf 1711436586065690716) (lf 131956831289446))) (node (node (node (lf 1216014781417381898) (lf 126458467762266) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 65425170178103) (lf 7674737324360576057356) (lf 65425170178103) (lf 65425170178103)) (lf 6241869901) (lf 3260709)) (node (node (lf 3825410069) (lf 8412697194487219961932) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 972865486751203360) (lf 16980091061) (lf 16980091061)) (lf 811083) (lf 3318163)) (node (node (lf 99517413499043) (lf 1022407284896333838) (lf 99517413499043) (lf 99517413499043)) (node (lf 663625) (lf 140750105575484) (lf 663625) (lf 663625)) (lf 13651140118577370775602) (lf 112162266251316)) (node (node (lf 103915728511117) (lf 1022424879901212728) (lf 103915728511117) (lf 103915728511117)) (lf 12396716465226405969936) (lf 14093884496544365527102) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335435) (lf 8412643133699505373228) (lf 1335435) (lf 1335435)) (node (lf 131953275011216) (lf 140754334220348) (lf 131953275011216) (lf 131953275011216)) (lf 14698569923) (lf 3416479)) (node (node (lf 10805715085) (lf 9371783757939645825076) (lf 10805715085) (lf 10805715085)) (node (lf 466999) (lf 1153030365788028942) (lf 466999) (lf 466999)) (lf 17181573280) (lf 3408183)) (node (node (lf 1270064576834265098) (lf 9372026966613175435342) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4094107681) (lf 1153025970023153712) (lf 4094107681) (lf 4094107681)) (lf 7315693613) (lf 3506547)) (node (node (lf 100066833784994) (lf 1022435872601735188) (lf 100066833784994) (lf 100066833784994)) (lf 13893197963) (lf 974951) (lf 138550948364346))) (node (node (node (lf 1384601) (lf 117659824472116) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 124809066020952) (lf 12282388643) (lf 12282388643)) (lf 52232641372183) (lf 3162383)) (node (node (lf 12013723795) (lf 9372026952319524274228) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 140747421220884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9003074083391570215076) (lf 3293509)) (node (node (lf 12684796045) (lf 9371981937213971415130) (lf 12684796045) (lf 12684796045)) (node (lf 6778626117) (lf 1153025970560024632) (lf 6778626117) (lf 6778626117)) (lf 8523751535) (lf 3359103)) (node (node (lf 11342766245) (lf 1022424878290599968) (lf 11342766245) (lf 11342766245)) (lf 936861435992506508) (lf 974905) (lf 119861129461846))) (node (node (node (lf 42334217707533) (lf 126456320278586) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 1153011673955860492) (lf 101716973740181) (lf 101716973740181)) (lf 14564384921) (lf 3244315)) (node (node (lf 118209782161559) (lf 8412643141396086767674) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 1153024869035114522) (lf 4094074925) (lf 4094074925)) (lf 827433) (lf 3424597)) (node (node (lf 11208532131) (lf 1022407284762116108) (lf 11208532131) (lf 11208532131)) (node (lf 963883583378350274) (lf 140749837156408) (lf 963883583378350274) (lf 963883583378350274)) (lf 141303419347153) (lf 1523770)) (node (node (lf 1417261) (lf 828759095103651888) (lf 1417261) (lf 1417261)) (lf 936862535504150670) (lf 14020088513050138345532) (lf 98967589650476))) (node (node (node (lf 13825605775) (lf 138553766936676) (lf 13825605775) (lf 13825605775)) (node (lf 93696104730989123407855654) (lf 936825694615896076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1567320846287716428) (lf 3227943)) (node (node (lf 5973155865) (lf 8855464088253328293964) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 846766896207855652) (lf 4228341815) (lf 4228341815)) (lf 1958125) (lf 3424613)) (node (node (lf 125906229469349) (lf 846754801915494414) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 104459913625662) (lf 14564270279) (lf 14564270279)) (lf 2007219) (lf 126455917625396)) (node (node (lf 130304812884109) (lf 140749837197368) (lf 130304812884109) (lf 130304812884109)) (lf 14027432137) (lf 1153061709118619886) (lf 8486313016404165951532)))) (node (node (node (node (lf 1597603) (lf 8855401020266358947884) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1022431477776384068) (lf 3691421747) (lf 3691421747)) (lf 6241853509) (lf 3178761)) (node (node (lf 14027071633) (lf 9371864822732938641460) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974313) (lf 972855591146553358) (lf 101717107974313) (lf 101717107974313)) (lf 843875) (lf 3440955)) (node (node (lf 14698111115) (lf 8486529212276024311894) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969646010400) (lf 1153029268558086192) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 16175177957) (lf 3408249)) (node (node (lf 126456052375714) (lf 846759199962005526) (lf 126456052375714) (lf 126456052375714)) (lf 44535388921869) (lf 8523800663) (lf 125358016593996))) (node (node (node (lf 1138699) (lf 138550545711156) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 17180680284) (lf 1482805) (lf 1482805)) (lf 135804250415255) (lf 3195157)) (node (node (lf 3556941843) (lf 9298086854736732602422) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150620029098) (lf 7305739397988488773654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1108016365720846534) (lf 3260743)) (node (node (lf 103364831690892) (lf 9298240002412830916708) (lf 103364831690892) (lf 103364831690892)) (node (lf 1026932878649893058) (lf 7674737348549831868472) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8523735119) (lf 3473791)) (node (node (lf 12416524453) (lf 124805307924512) (lf 12416524453) (lf 12416524453)) (lf 1695823) (lf 1040507) (lf 139652339056726))) (node (node (node (lf 1207006484530069517) (lf 125358016593996) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702591025301) (lf 7231952416195958210572) (lf 134702591025301) (lf 134702591025301)) (lf 52233044189211) (lf 3244321)) (node (node (lf 963870386017198226) (lf 8486484160886587736122) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916399665325) (lf 792721501656055840) (lf 103916399665325) (lf 103916399665325)) (lf 909421) (lf 3391835)) (node (node (lf 1351717) (lf 1022424876948422668) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 882808887232200764) (lf 1646665) (lf 1646665)) (lf 1085498367919390896) (lf 1785946)) (node (node (lf 33538393350157) (lf 1022431476434206768) (lf 33538393350157) (lf 33538393350157)) (lf 1071970524325265550) (lf 1153060609606975676) (lf 117659287601196))) (node (node (node (lf 3288473615) (lf 139653412798566) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 140746884349964) (lf 105015777091751) (lf 105015777091751)) (lf 69825364418639) (lf 3162411)) (node (node (lf 14563877015) (lf 9372026965513663807564) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866551) (lf 1153024869840420902) (lf 140200551866551) (lf 140200551866551)) (lf 1958115) (lf 3309929)) (node (node (lf 1026919682362613922) (lf 1022435872199081998) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663051) (lf 7969930297422576746566) (lf 1663051) (lf 1663051)) (lf 2056419) (lf 112162400469046)) (node (node (lf 8707709974640019669132) (lf 882808887701962812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948497) (lf 1148555360443678910) (lf 7527091331768779194412)))) (node (node (node (node (lf 598033) (lf 8486484153190006341676) (lf 598033) (lf 598033)) (node (lf 3691405331) (lf 140752723673156) (lf 3691405331) (lf 3691405331)) (lf 1531274456747098180) (lf 3293449)) (node (node (lf 1812111379) (lf 8855401024664405458996) (lf 1812111379) (lf 1812111379)) (node (lf 101717040857240) (lf 1153018271562596372) (lf 101717040857240) (lf 101717040857240)) (lf 1892579) (lf 3350935)) (node (node (lf 10805797005) (lf 9298239994716249522262) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 1153040263674527792) (lf 1597507) (lf 1597507)) (lf 16980484325) (lf 3219847)) (node (node (lf 3825541159) (lf 1022413882771505178) (lf 3825541159) (lf 3825541159)) (lf 51132458639373) (lf 7986667575) (lf 139651667968076))) (node (node (node (lf 1812062219) (lf 125356540198966) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 6789041407241773760524) (lf 33538930286629) (lf 33538930286629)) (lf 1108004270019068054) (lf 3162391)) (node (node (lf 12147925139) (lf 9298194941127789690934) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1153024868766679062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584145509) (lf 3490125)) (node (node (lf 158331889188880) (lf 9372026979807314968678) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 7969930289725995352120) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 102266124582956)) (node (node (lf 3959775267) (lf 1022420480512458788) (lf 3959775267) (lf 3959775267)) (lf 52232238784527) (lf 2089211) (lf 138553095848026))) (node (node (node (lf 13758734477) (lf 138552290541646) (lf 13758734477) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 1153022669072302092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 137453652033738) (lf 3424547)) (node (node (lf 2214797335) (lf 9372026955618059157562) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021037) (lf 846764697184600096) (lf 139100906021037) (lf 139100906021037)) (lf 892971) (lf 3195229)) (node (node (lf 10773348923201055662114) (lf 124803965747212) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5436416069) (lf 1153035866433257532) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 2064508)) (node (node (lf 90673421238057828838834188) (lf 140754334122032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 62127843418129) (lf 69826438225983) (lf 131952938975276))) (node (node (node (lf 5435957261) (lf 7527091336166825705524) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1153009475066789902) (lf 105015642742935) (lf 105015642742935)) (lf 1576329145188302926) (lf 3457325)) (node (node (lf 14563942553) (lf 9298140911126400680014) (lf 14563942553) (lf 14563942553)) (node (lf 17047216314) (lf 140748629180454) (lf 17047216314) (lf 17047216314)) (lf 1859755) (lf 3285391)) (node (node (lf 56628540153895) (lf 1022401787740766228) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107521091) (lf 114355518275664) (lf 6107521091) (lf 6107521091)) (lf 1728691) (lf 125356540198966)) (node (node (lf 62125695672337) (lf 936852083230507068) (lf 62125695672337) (lf 62125695672337)) (lf 745555) (lf 17249050865) (lf 9297996777246626889772))))))
set_option maxRecDepth 524288 in
private def p19516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4235fc6eb0d7d13b638384ec8dd31c1c382414d8e360532373c71b0e311a2638d86888d9f1c6c36746e18e361bba34fc69f0dd11ac634f86b08dbf1a7c37c46cb8d3e1b2a35dc69f0d751976373865c8d571b9c37b46818dce1a02339c6e70ce519a637386688c0f1c7c30346858e3e1b7a341c71f0d55193638f864c84471c7411141c38e3a070a024c71d009119e638e86e08cd71c7433545678e22159a33bc70f0acd197e384856684471a0c111465d8d0a088a0e1c6770385188633c81c2829b197c0a6461f8cba0532013c621004d186630f80268c2f1864013460b8c2e009a005c60b00151836306800a8c13182400546078c0e002a155c5bb05550ace2dd82b2855b16ec15642b18b760ac22e3c5b50b8d17362da85cc972f16d45cb445b8b72116a22ec5b908b9129e24a84a69893127c6244c5d87d631725ffc52917fd2e662e18b9897f716fc5fd4c058b7e3012600c5bf1801303e0d7818e97df071c5f74be98b7a2fa25f5c53717d5043e2e0810e978f170c5e345f38b7e17ca2f8c5bf0be117d62df85f48bdf16fc2f745f78b7e17da5c4c5bf1711118e2e0846288c3170423042bf8b860afa22fc5c108bd11962e084648baf16f42eb41558946055225ec49f097912ae24e84aa8977127c25d44b9893e12e225bc49f096d0ade2e182b68573170c15c42bb8b860aea15ec5c305792e8e2da8ba2895b127425644af893a12ba2edc5bd0bb517662de85d88bab16f42ea45d38b7a174a527c5c1181d180e0eb81d3149d0126301800a808f01a402380490a0502ce01380bb0c6e1862025c5810166012a634c4ff039a072c2c0840d8816103400c404b89fe13f40258bec98cf2b8459583131615319609d813518c7010c03043c5878a0ca6194835098c301240354c5f8a1e056c0ed4c3b80220e3c61d4c5d8a7a0e0c1e94285802602b40c882848d2716d43494c5b8a1617262da85c898b31a2c33fc7070cfd172e2da85ca989714e42aa4bd185ee312a349c5c917a21a4a360c7070d81315e23985e097ef16d45fb85c898ab086412346f18de21c1c3454c53837a0b146094c518dde1c6c33e4c4f842e0a24137470d8e360fec3864c3f804e30fc02b4c4d8a7a0fb42a94c4b8a7617c2624c5390971311e5d486a0988b1c1c378461b8e26186c013465b8d9604fc34f865a984f009c613815c98871bbc38d8726985b03d401a463f8e3a18fa392c0fd18591c2e392870b0acd244e09f89130c8518de38f86369883009c0288c3f9862186261ec09d01912f2607b80d28c4b2f243124c3b86a60f5a61cc3f700691a4638d8690986f1c6c386c70d0acd30d6329862f8e3a18ba489c7130cad23ee61a88fb122530d6239847711fd30ce3628c318e3e1892617c0ff185b025401a4c2b812e00d2614c02702be309e3318618984b06e410546658e261992611c08d00692e465c883149843040401a48fb88ea23ea60fc1bd059a0aba60ecb9309ba171a5ccc2dd1731306e11a823317e130662df85a10a7e17c260bc5bb05ea083a369c71b0da52f5e04c80348d3b1a9c34e472f8b760bd45eb46938e5e1a4c2f1c5b70bc6158c1554c1597521c82609c5bb05de2f5a608c5950a661782607c4fd0af61192606c1b90545302e1c183ac97e7170c5c582bd171a08cc11a8bf29813194c325c71d0c95301e32c861d8c3a009a5c5c5c30a02072c0e68b8a8dfb146c2a944ed8dfa13b2602c53b0bdd300e2eb856d08bd30062d185ee8e47170c08c846308c214042bf82be8c1f183c39145c58b8a18025fec52917f92ffe0e382dd17fb017c0fa46d58e621b522f3c5b70bcd2fee29d85f488831c8c39286a2841f16642f2420d841e00ac106443d888215cc21e4bf9871e0e2c00c4bf797ba2fd62db85950a66178a37dc38317cd185630a86fb09d91b7624f84a30321184630886dc8daf1c9436b4bf387260e4400c4bf187120e1400c4bef85be149c0f94bed8942128c00c4beb8b2e11dc2f046bd8e0e1af25f4c5250bb11c0e39187250e051816302862f00cd2f9e2948bbc97cb0ffc233845a97c716dc2f14be183fa152a5efc49d0a462ef25eecbd10e5d2f6e048821097b3017c0fb4bd784360aaa2f0c5b70bc12f5608082a297a71b545e8c7310e412f3e05480c28c3b1bfc30e4bcd86460d425e5c1af029e05da5e4c71f0ca9043e2048460821b043c000810c978f089c15b4bc581a616ac06a4bc381f200d25e0c32907060d3a5dfc36b06da0eb25dec5c3038e140a5ddc1b300692ee61c38502976f0474090825e976b04a4096825e8cc71c7c3314bb3836206525d8c005004e0d0430b86b38e3a1aca5d7c3ef00692eb62de851f0b0617522e7cbab0b9e1c8430a86930e120aac27485669757136426f856705561c3438d8696974b17045d24ba98e621a4a5cec5b7043616641598b9f0bc51b3624a850f17391a9636a83ff065e1854366841e8953127425445618b6e14dc1be85e10ac2116a309c6130d492e9e2e08409174b0e3422f4ba38a260b542e44ba18b6e179c26b85c8973f1ccc34ac7250d292e760ad84a6973716dc36a86d70c2a183c39087330b8e135c2f04b99838e0aea14fc22d06010a7614f802f05392e5e28885c8972b0a442d94b938b720ffc234845a97231a845c7c7310e5d2e36232857f05792e2e232840f082200625c4c5a50bed) (ReplayFast.packedGroup 6 0x1ec041895a9a5718dc6954dbb808201b26dcc549040936de32280c89b6b00ac01482a2923b00c401982a2922f127424f8917098e24726d9c0511b63189409f4da1893a128c6d04daf97521a1a6d6c3c906a136ae06f80c89b5328cc2d889f09b4f12742508338855b1a5415649eb936e27ac18989da9b4b06441414da38cd6182a6d0c1b702ed367e0d881909b3b02ac6cdc04317d936662fc8c049b2f0ba46cac5830bb5364e08b811300313646297858d17c532c62c38cb09b1f148c2544d8d86460ce26c5c0f7086a36261b784509b0f2a041898a889b0b195431b80ba9b0706cc0c94bcf81e22f3a6c0c14f02e535fe0d884ba895f148419984ae9afb14a40fb4a6194c22bbc0ea8b089af702246394d79870e118a6bbc2f7171119462cc8be28bab18d432842db8a320b6c2ea4d6198fa17822aec15b1ac1156e2ae84ef0ab535d628d83f10aa535ce07980d49ae32f4c22e471d8b8e2f4c38e459f842e167c32f44c5834e1312638cc710b6535be204843a98af165c62b4d6d8d3a1ce45f14d6b97c613941554d698d121b9c61b8249082a16ca6b3c1fd03b531561488c549acb08b415b4d638a76300267cccf917c5358644682171945357e6428335064610ea36dcc450db5357635f86f29ab7085c32f4d598a5e0bc468a4c47851e0bbc6298c470629355e11285809aab07f418a4d53837a0aaa605c3e9181535465c78be29a9f08ac05f825a9a9b07e40fa8167039200626a5c2cb0b9135265f988549963148c658463d8c7a0cd2057c0b1015e16026a3c08900d1351607b843501a90ed61da84f3075d196e041865b07c1350e11981cb0579350629184aa9a7f195c09f4d3d80fe182a69dc4f50a020ec2340c25501850f5635d8648879f0f3c1ea44c98a7e17da102c6190d020812262c147098a060c33586610c1613240af4d2d9a5a198267dc03319f533860178ce0800f031c00381809a7313bc27c83b098531a8418b44c5898a12fc6144605807e181269bc35d0c3534d601982109a67141416885c89a63149c697c5850bb534b633581829a1b021c686463d87d20d3a315c15102ed0096011801f004a0574334863d0c5634ae05d800100a134a613e82750b01349e00080529a4b0584691c1850cd61982690c6690c79347601c8d1c9a3f30c43184ceb817633ac0644d1d80ce3474318464f8146042c06486430c9d347661880529a37042c32586229a330104043806a8bc72e3c5d485e29a2f15f42b882829a2b16ec2af84ed0d321cdc2f1455f8abe15945cfcbe3173e0aaa689c1b502ed344612d825f1a1f06dc0ba488d842e0a2412347f3911a0b143f947ff859e0b0c3ff4d0d80820182685c4d717c5342632f87148b9f086c2e74d078ac60aaa682c0a3018d340e01f80669a0303e412f4cff8a26172267ec69f0c9133ee01882a08e230dac3884cf98dce1cd267bc14702b933d60f281748fcb0b4c16382d10fc933ce28985cc99e315bc15e4cef81e60362037c08900dd33b605d8ceb8c6e1902674c4f505790aee15c82bb0aea13ec2f84ce7845a0bdc15c4ce58a1a3312671c21905860ab2670c0290421337e1bd83a499bb16342f24cdb80fe0f9c619805499b314442e64cd7815a035266ac1c705ba0ada669c4fb057d33462a085a7199f0d3425b4ccd842e30da2eac5850ba9332e26f85cc999301ec02b4cc782b6091a662c32f094d330e0b8825e99830c0465fc2d9195932f60da821099770a3c2d94bf997f2140a65ccc690579327e2f985f50aea327a65bc58709510b5628982d4897b169c25e4cb5888e107a659c0f101a532c60b884aa995f169c25c42d585aa17322cec4970b3a30da656c227057132ae32f8720995314040fa4ca784360ab2652c0f701b1328e3468566994306cc0ca4c9f89f60ada64ec0fd0541326e113825a98df0b746374c9981e6034a5f9c11917e5325e1c38b9a992b0ba42ed4c93858a06f41574c9187fa107a647c1c7056d3236113858084731b3c3738c37084208e42d94c8b8a16171a644c1c7178d116e1ff845a990f0e1c22f4c85864e0cd263fc5a10a7e17ba5cdc52900be0ec2384c51305a6172222dc4690e122e6c22d873318fd320e35386c699032e3c22d8c7f89c6178263ecbdd0b9131ee0a881728e571b443954c7986460d3a60ac5c9182a0ab263bc0ad17891b5e36b845a98eb147c2c185d28cef184433b4c73808a01a2638c60f0e2d31be0e382bc98db0b6415e4c6b8c3219cc0c04c1f97a6173260ec32f16e51c2636b860f0e11300e008806897cb181c3184bd9808a01aa5e8c4f30ba52eae1f4838307992e7620f86d10de52e3628885c68e630234037472589f217ba0bdc1b502f51c7e1ff871d86fa116a38dc0ad01a51c66204845e8e27150c2f743cf89f20f3a388c32306a51c3e024860a8d930dec36445cf8b6a173a142c23105091c262da8c1c89b7136c5d547078b82300a382c5c31719158623a85608dff0bd45ce46f98b7e2f4237bc1b90e491bbe2dd8c1e8dd714a45ec420f8b6e083a364c5b917c90abe2dd82ae8bcb16dc2f2465f8e62197a30fc7310c3d002e37f800a8ce31bfc33846678dfe199a314c6ff0c5118d637f86348d6f1bfc36446b58dfe1ada304c7130c111ab638986ac8cdf1c4c33746438e26190a31cc7130c711a9e38986b48d1b1a9c34646d18dd6)) (q (ReplayFast.packedGroup 6 0x17c69d8bfc9d4b0bbc6534d5d9aba337a751c5ff10f53a8634486e71ad209242d9841913d13a7e20485809d3b14d430a4cdf88ce337a118c23100313a1674287609d3738340b04cb587fa32d274cc2c318a935f6081846294b314946f54a5794b20e6452b48dd898e2372623c05f1afa311a306c6690c193a5e2d084b8898b164c2628c4e9d070dcc19a4e8188ce3a025f8c2e300be1bac09b813902ce121c05f8bf1173535f6171814101822c82623c4fb1a7235f40b68bae87070e0c7414b1383fa311a1d7c3b506d60eba1cbc3970a952c46589848116213a561f783389d270e0c1d84e91802a046a661c78f0e8f0b143a34ae38b0e330a181c31106062b8a747cb4107362972746c4f30aad2ee628d8bb89cfb119c73e4ccd8b263332745c5a718913a26017802904153a1e04880609913048c0fb4ae795d210645734b2180be04ea58ec2d719112c565908b1d082e2c52150c02b00520a82742c5fb0ebd3a0e1f483d2926f24dc260893c9cfb0cbc73e8e8187fe0dec22e4e7f8cbe1bb273ec6db094d39ee27c83ac9cf306e41504e779602115c581416b82d60062192c325066939d618082b89ce7009c36583e09ce3164422385b2968f2d1c3f14e6f8a4e176a1a5c34b0031399607b80d4968f07f443d4b399cca117a4f6c9ed13d2197a55ccb47157210bc59c4d6587fe11725c4cd6509f62e220eec50903b939b61ce8de498af16e41ff870a8daf315c20284730dae1cca2b1c599171e2ea45f184e518250abe62d872117522e3c2858c15055e158c2728be29cd7163435186a10c1e2e3c68585c89cd30e446c9846108c610441c98018881f06340aa4391881e0e4422f4e67838e089c3758167038e14a460d8e2e9a03340412c4e658af6140a731c22718dd2ebe1f98bae9cc314740e381f29cbf0b1c2e4872117520bc42cc8c1309ca31f272ecc7d1cab1c842728e549aa710246434d138a5235f468981f48e0f1764279870698fb31f45f14c3987ea30e2203c2190592354a052c407014932e62e18cb88ca314143284de580fe37926e9c1a11ba5095e07c82568c7b0db431e4c698b8631a2397c5990e5d12be17184ae8e07141438145e3858a178a70bc0a31c2d37de0518df69cb716346b04e5981be04fa2afc4e10abd37560738dd49bbb01e46ee4d8180f2360202ac07900a937060cd8dc09a3b01cc68e414d8936053230fc49b0c3d394e0488e529ca303dc7284deb85ce34ba6cbc0f11bd533de0cd8cf68a3f147c6cb49bb89e226ea340c0f90d0133d60da8cf4987b037461e46f98b4a1be26c6c36b1b1935b61b98da6899316842644c7986d631e21e2c36d0789303e0a78c0e979b0dac5e6472f85ea35b43974e3585ee3592115c22b1c69306e5f88c1b02220af2328cc7d0ca1395e17485d89cab2ea415544af8b0e05c437584af0392071400c822b017e097a5cfc4d709be2e7a610c1b91841394e0da81e50425394621b80d69c9f1c2c347826e9c9b0d94042860a9c970dd42284e498a4a176a65bc0e30c3505ce0b98cb702e9391e019802d041539160a3815e9c8700640c680d29c8314f42ab84f307a538fe28e85569c7b022c6394e3b89f614041eb406d811a01b271cc3951c0138de1d58e009c1b198c7064e3584520062719c53d0706146c2814e318a220dec23583a0985703cc6154c8d8b863232623c2c5188d38be6378bbd1c5b04540888bec992311b46484e2b86f20e82381c1fd0e121c0c2a54e298942127c2bd85710876389e1b683508f5b1edc3d684710f8121762a1853f10b914b624b852d0c29365628f8d94875f0ebc1d885211b1938960448bd89c470d7c19083b91bd937966f183b91bc9388607a827901a52f061e787111c022f042a083d29c3f0e7470ec03900e6014a6fcc3211bf1386e1dc8df89c33115c23d4e1780ea37da70ac36f0069377601f8ddc9b6336c4029434f86da0f241a74e138d76009a708c37107560cd2707c61d0cb204fa0fcc653027d07c60f884f503f1383632a813e9c1710942284e0987aa0d126ecc0ff1bb136166c2813e9c0f05cc6c781769c0b0dcc2284e0386e230aa18fc015063e035421283409c030c8c1b583349bff01fc1cd80529bfb00ec0294dfb8b46375a6f2c6c70d8a1a9c6188de51bf30d641a04df781be244c0644df5807237ce03980669be304041504def86de0d3a6f6c42f068137ae05480d49bd316942f94de78a8617d26f2c00500a5378e1ac83b907c134ae6188d2a9bc30e7c02942578186093c12b85809bbf150425c4d81877e019a0d7c1af1b0137761dd806680ab00e41cd80549bb703dc66b4dd9811e00d21e3c3c70796140a6ebc5430bed34c61e78383079a26fc69c45e385e206f42f142e585ca34c2626c5171899375604f82430175374e1ae84b50c3219cc0c24dd1802e004c19c80310185373e00b81769b9b037c0518913018d372e0568bc89b93066c0a381608cef00a40168450814b028c052867708b9371e01f806493c701145f649bb89fe371a11fc23f1376278c122898492eb01d44ba4dc783ee26040fa4c958a4e15ac64a4dc581ba02740634dc3893e131c260832f11e537061228cf6810f021c4dfc04100d1262601d8050930312742518d12847f26fc4c4823f130126fe1208243137d340614e8d01054136fe1b38363142d309e0a38c269b7b) (ReplayFast.packedGroup 6 0x134c225831b0a0a171c39686130e4e1a4439486e90d7a087417684c904e60b4c0fe831d0746383a139c723103d087641d842105820c5c18a8203043a32dc69f421d84e209cc10e8da3030510865f987d887bf141423681c30e4e1cb437386131ce2130c18dc3df1076201440182238232043a10ac0090b263a1428282230b8e1c9c3738e710986131c2d984d109a6112c18d821487bf0bb4264879886373a141ee85050b8e1cb430987290dd21af4130831b062a0c741768b1d053a0e8c09f86530cf211f45a543a387be01ec2a584e307450f7616082d117e60f0e4188cb110c90c6e74285050406152474285c70e521af40fd826106360f0c23c83790746013416e81c703e207d460784ef0a463a5c43643c387860c4416e8b6487872dfc2438ae886371874372422388da085616e8d488387172438482c117e620120a5cc35027d0026742859d072a085400481c304460a54149829108d20ffc28285c70e5a184c39086d50e5219fc2da87d305a607f418d845d0986213c26482ed06320dfc0ee84e509d21c0c04184d10b5e052c305437f807601ec6d8431b83fa0b4c27584e306fa0774381807f09a239ca111c1c300123a1428284690b8e087e396861309861f5a0e1c009042a16741ca8e85038617a428284690b8e1c8436a87270d9e1ca433f83ff08ba13ac271837f06fa130c42e8d770fa20b4c0fe81dd0e0601fc26384d10b620f843ea841e83873a1428284690b8e1cb430987210daa1c9c37383ff1ce2130c0e1810310fe210427387d0838711741be885d1aee1f4441d82ed099217dc2d188ba801308542ce8e85095e0c6c10f81c307fe141423485c70e421ca4374872709860a5414982910d9e0e5436985b5098e13442d885af083e108404f8223109e14fc2d084b7067e134426383950a0a16d41e1854b09c214c432f88010862031c32386410cba1a0c00483308787213c29f85a1096e0cfc1ee8801086233b40634223804e186435883c30661070e14a82930a0a11a42e387210e4e073c1ca86cf0406070a0a5c65f0c2a029c0a582228a8f027c05d41c388d20ffc28285b5098e13442d885470c16009c20f86b106621264002800906fe070c30a43c38932002432e865e86373a1410f850508d2171c39386e71ce21c8426186d506361c7c400431b8a0a11a42e387270dce39c41ff87290dd2130c367872d0c261b0422c8801109e14c429f85a1099212dc176833f0786152c18a831b07b20f74168813d0c623a9c2104631813e03946c243c38a62134c26882030a920f0c6e3803f0c6618c430d864d0896108404f81088fab1b1c3568330843f141423485c70e421b541ff845d06ee0df43ea85af08d20ffc28285c70e421b5422e837f06fa130c1bb87270da61b3c1ca83ff098e13442d8821f083e108419886a90d6618fc1a18dc508611f5626185050b8e1c9c3738e71043d12be10a84af0bd3040c43f874c895f167429482151d0a141423485c70e421b541ff845d06ee0df4261885d1aee2ef424f8840843f131c3fb42158b3a3a1428284690b8e1c9c37383ff051e164c2638e710b66134426984c30896087c10a84af0a0a215a273cead107512be10a820d0a0a11a42e387270dce0a3c73884c704c20ffc2da85e9053a27a45808ccd03fa1f3a1c1c849109e21342d1853f097213246588382842b085428284690b8e1c9c373828f0b26130c73884c70d222124427884d0b4614fc25c84c9095e0e0e0be82ed189e20b210ac1030b260a3c130850508d2171c39083ff1cc60a74637821513d9087e13085050b8e1c8436a85b508ba0ddc273837f07020df432f821d043e1fdc400885d041a20245808ac9053a0a8408a82d900d22c1c1c182d30fa92026101870e8fef1fdc400c8471092334442747f790ba2f9c5ef849f10d91676742859d10121fdc400874f0206083441a887f845a0bdc6698d76906b0a743e88835052220aa41ac1fd1ced20062ce88090a0a11a42e387270986098414e828f0e5a184c1ff85b5041a20040fe883b139e0bb466684c91069200628284690b8e1c9c75087ce8fef141423485c70e5a184c39086d507fe3a0422e84e306fa20043fb85a51122221c3fc88c10522375c176883a8fef1cb430987270dce21fc3fb88b3052239c441d88b505da37ea448c2f70b4a13246eb84c311c520262ce880911221d3c08182d919ce1d32448c50508d2171c39386e7051e131c73884c30bd2141423488578b8e1cb430987d78fa620ec17684c9109d17a6081850508d2171c396861305b232fc17685e90fae20ee1698d548faf089c3ed87d70b0e32e2404c50508d2171c39086d507fe3a0422e84e306fa200442282d910760bdc5c448018e5a184c39386e7051e164c73885b309a2130c225880105a607f4381865b06392006400880319a220222cec857112216743a74ead85da1322750c593051e16d416882171d411676081850508d2171c390872707fe071c16e8e35173231bc14e82ed0bd217ac10a874d0d2216d414785930b3a197c13789e102fa0b4425c876e9123141423485c70e421b5439383ff1d0211741bb84e706fa21142da81c705ba38d441d84c7199a224c448854317bd215e42b81031cc6131c658884c90af141423485c70e421b547408cb1098e215a755cd8d07993aa61c684629d4f11142454bfd85c6))) (q (q (ReplayFast.packedGroup 6 0x2262574c141071a14f41f68ba7079a362424447e18fc211421a6c17d06991f8628d83f106e639ec6ba471584360acc0de87e08d430fb4247415f828e057a0c1c1471a5a05820afc6730cd2060c260815e895f0b0417a85630e2a17a410d8593051e1a7434886a1062e0c54040826f033a12ba20ac5e9082610545748253155d234e34a88d3021d0ab608182ac9603040c2304ae9851e17a42098b4c959336445f184bd8a6e226a1a6c34d0979207e2c9881e92371184231856d17a1207e10d82f5103d183620081010919100e658891a88031234725848e8383125439b87350e66311461b869519ca100c20082b3099e05240ae81c10c19217e29b885e93db0fc424749e98ea6273e668875a8713016c1c483b091c703c406b48d7838e082a0b5c58702d5234e0818ca691772e7c63e44d987fe13623fec8bb0ba51c2e28e855489b311a438584d909c21ff42e346518a5e1942463c689048d23060dc8bc2917715b422f48b5971a2f745f548b38d2a183c66582aa912303d406b486787fe315c61b87330d2e305c22b82b28e1716d43858c370e661c9c43343a387fa0e8a443c219037a056c1588daf049921fe27d81f490db145c25448679a16171a42ecb8f175235aa08bc1170726119242bc219173e39746a5484b843232ac6a5484988da2e32118c22f0461211e03a813e908333f423d48398bc619ea3fdc5370ff5145628a8838907b046415e883b8a02119241cc53706f2345241acba9080d0a4e2ee8292905f09c4062843e905b046473a482b87fe0a3c2c685b71c9e05f462445678b6e159a40fcb9f1cbd1fde1fe87f687bb080c1ee85ca901314245f047f78fee11e62dd869508f12016239845a900716a462448018a5e141463e47fd9aa21c822afc2f10b1a16dc14882190586157c6b4869d8d2e1ff22b3c55f0ace30dc34e87fd8e6a35aa2afc4e90abd1fee28982d318f91fe624b837d1d391fde38b8e708fbb168c2f947d9805a34d23ebc52505c217623eac119171517c62d285f088f311e438547d387fe11a41c143eb8a360fac74947d185c6089c0e38e2f0dd6059c60d471f86e20cf2381c2df191d19c633885e88da70b143f546c1838e38d2338c7150cbb164c6ad46318b76086c2c98d090bd118161b9833c82d705ac25545eb827a04c22f4c5931975173e1f88c968b8b0fc428d859d870e0ec229ac4970a6a0df4276456580be34ec5f843a3888e0e8c20f45318d9e16d424a832f186e16b420f4383858e0bbc1c144e78b5631a226dc30119a9132607a8c0c801300242fe8760895f112425744c58356383a257c44b1c1d11f61d88e95076511e62748565055510861b3842088831294198443188d23592210c07f038b07140294411844e31b2207c56d08c90f7e1978e2a87470cac254437f86ce0f8215bc6050d850a4e1808b1c8493017c10640099d0a1714004875c84430de42764203858e080c1ee84df0b91080e163828f0b26086c60983dd0d2e172437384db082616ca004c00905da13240dfc4c30eb500260048e85058e14142e4872117521cb430987290cfe06fc39d81bd03fa324c15b81dd06320a541bf846d044106fe00481bf1d0908060c086710c8906fe16385050b921cb4309872117521c9c34484c7039e1d64658874b0522086462a8249062e0c5415580e50402080c0df8e0d02bd088616385050b921c845d48407098e0b1c28285c90e5a184c3908ba90e521ba433f86bd037a07f415b82ab0632076c1d18293052a088474d43dd8e422ea439386e70d220a3c2c9821b1d4a304c73885b304e207041edc44b0c9d0f0e65884c7107d0e0e2c985ce86370a3c738421f8b26087a004c0090eb9087e10b8d68842b03ec6c441c598660f820e1c2dd17e5002600481c30e9e0a3c14881c50e460bdc41581c985b22fca0e2c28f0635070e0048e85038608540e281c91aa6087c39386e71ce2130c3fd88d31d5a0ada10fc7090e7d07263fe82b705da130c26488d6838b08544258c8708220e441c385290b7e130c427853f167207240e28018842b085410f831b8986219c29f8d7710790ade384844110750856282821507060bb426484c3056e1c9c3738e710636219a1c1c5930a0a0adc393872d0d121a4437386130b6620ec225842105820c5410183df043e0b643f542b78b921c241608420843f04646bc4215842a0bb426484c3043e1c9c3738e71056e0c6e6a987b2856f13244334215839e164c261821f0e4e1cb434486910dce184c73884c70b66112c1ee831504060f7c1e18d53042a0b5c417421f8a0a172469982c1042a219c418853f1ccd08560e385290b7e0e1c6438b390afe17ac15b41c380123a1410a81c30a0a087c261884f098e20e4425884d1cd207141178169081d09ce0c68e688387141418d81c30e5a184c261827305da13243cc82ed099221046bb87dd0a5621741ed870284e720ec3e882f7099209ca0e1c5c708da070a18dc4c709860c6c29f85a1097212dc6bb8c0f1c0220fc29184ac86372104116821d85ee335210ac2151d0a141410e821f843e171c384846d0ff108761308e85043a130c18d8e850a0a171c39386910b26131c2618e7107050f7e10b84c5048d0c6e23688c705f2132210ec5050e2e183c2e3846d1089085600485931d0a141410a83df0b8e1c9c39686e70c2639c426185b309a2) (ReplayFast.packedGroup 6 0x15042b48cce8d2315a400485ee8d1f0ffc234871c8c8f14a43234671820619767408bd31091191e62387d08c8715bc2b682d9107918c602f8412885b15b42b4842d0bdd17e62c387588b2714dc23a85e08aff2ba435045678bba00220e8c1d10749157636486db19c915661e682b386de0d4a109c0950425063e0eb8a7682a7054c0c7424b8336309a003c6430cde001a10fc30b165d070e10f81c302260b84428421f8012070c1608261053a0a3c089887d0b6a27bc12582b3111e235410f8727172e172c46584691aa62362159c28f13de16d416082dd0566087c39387090b96206c234822310490ace14788a104461562125c5b5051e111c1fe8e710ce21c5c447860f05ba1c243fa41c385660024130829d051e044c2c989f3165627bc2ae821705a20b3c4708829038e070c49983ff18ae3334338865d0d1e1b6422284470d0e248c2b388f90dd62d340ab84190495159e740810318de2e642ba857f05da20ba2aec2b31162044c4478261053a0a3c0048bf30ab322a42348b4c8567098414e828f02261564159888f0a5622a4233800916990ace2ac8261053a00245d6828f022615742ec84f50a320acc46e88de8abb00242ae8415104a0b3c595455d88ce2d322acc1130b26159c0048559175a232c4788bf3082a1254475880d0b720ffc167855c8acf225c2acc00917d114ae3ea82b287bb146c1ee41838336060a257c5b90ff111061b1844088f317045dc42b385c2046415e856f05661c12225c5ef0ae6117a216c4f908bd10562938e5688270fc4201cd391ae90f761f8855887070fc44f6848902821f821a6c3d907610bee1f4848e855b00c415642f585ce2ce2159c4f30bb50ab601483f884e300fc327426f8bfa358a10dc0dd02bd044e0898117014a00245fd82a504c20be2101c5f90a32174c2b48d9882bf0274675411782be080c0528009022d057e101815f014a21aa101c0a5058e21f400482b28227029400482030226045e17785930436045c34a8479194e0fec58041138406057c177811307ba21a2101c2c7014a0024101811310f2130c63f8874840709bc22981130c020bbc14780a50b26086c1018941162620a413887f7022e234c4914271858622c465884c7127509be0898601014a09bc101893284df044c05287d30f99044e08982ef051e029410d8261001209bc138891b055a045e147811684df0b04383826e85670b0416182c50bb2175c29385850fe9057e052800907fe0bbc14785930436057a101c2ef051e086c13082c704060e0c4598b4d16ce1c5c20a829c84e3044c052800904c20a3c1378c7505de0ba417382711626131c40e4271924e208446388a484df17642eb85270b0a0a7459582c30da5044e1ff80a500120bbc14785930436098408982c102bf11e408bc6a30e2e0c5c2f4813d0e19044e5f485d90bae149c2c2829d169a2cac23382c3058a1f9a052c4af022e0bf42af828f05f6045c17a859302262f8c27084e309ae13945fa8c171b22086c2dd826f07fe315c43384730cbe159c3188e4f0d1e1bb41628449089609c405281a10192191c355815f09aa33141598cd110e50ace4728a59113d09be13782f5022636442af88a505f6045c17282b285f7045c25782fd04de045c17a859302262f8c29b8d91095e086c47e855f07fe2b242b382c51b2a0b9440942b3851e09bc17a811317ea305c6c88593043624ac4108c53058a1a5c2b3869119a209c4216891084df044c17a859317c61394159838d04dd0ace2af811702260bd42c98be30a6e139425787071b2a09bc2ff8b0709e634ba08bc11705660bd42c9811317c614dc29584e117ea305c6c8821b051e0bec20182f5043616ec498893d07fe11cc727834d123d100e10d82f50226305c5fa859317c61384159887510d211cc41585a710c50bee47f88fb121224342d3882a8567045c08982f50b262f8c272826f071a217a137cd7d0dfd044e39a869105ea086c2c9828f04de05f4399869518a60acc08984af0abe365417d85690b0a1fb420184c118921fba17dc113095e3654399869518a60acc17a859304360a941308e490bae17fc20982fb092a131c62b882085f71774403881d18ae119c17d8a128827044c39a86e7095e176c27985d70bfe36541478e710e661a5462982b30e322054263881688071fc426387ec85fb14642ff85d88567044c172873505ea086c2c9828f0dce17a4130829d0bba16ec15282b305fa27942098c3685670a9417d8b2c8227044c08bc2c7103d044e39986950e6a1b9c10d81130566045c1478c531ce21ccc2c9881918ae1254201433786460cda159c1130436164c17a87350d221ccc34a86e7084a0a3c1388c570bd213a424c849b08960acc0838105019205ae3038640822f0bd410d8593051e044c39985dd054a098414e8c5705f62792089c1130e6a1b9c1478e710f69044e39986950e6a1a4417a85930436044c1478c5304de208c0be855f114e32c449484c709822dfc49841138436164c17a87330d2a16ec2048d53021e1c6408b83910206044c279871510b2073c67181c1106e05ac4374b7f9d1624b25b2c53d17f108862888220969713e41d94b398b0a175a463c21b051a056c20382c9118e1a5a386c44509191bfe17a821b0b760acc37f845f0d2e1384386469d8dce1a72409c813098e203a583c89b098e)) (q (ReplayFast.packedGroup 6 0x185a2fbc4ff01d228646e582f908220a7214dc2ed030215c427b84f103e6274c14d8a170a9217dc3ea855705e6210a14dca1f139207cc4e9819d10ce21a430b8081053521a6072829b890e26ba0f9ca1f037203d40c089c910ce0a6c6f881a1143203a430b807103e6285c143c551042107ce2be849d094615ac041807f135e255c67a8bb483032724336857109ee127427884a304c20a1c13c80f50bee287c43381a1030e12d450a8181028e27046d081b702ea094464a860103e630e41b78a170aae286467a80e912ae01fc30b4807810604fa143c2610c820a1a159c425093e1284214842f14320acc50a466184f60984143cdc51331067e0d0861682fb287c0be80eb01de26bc2428a1882fb19840be8287033e127425188070e2a33d40e789570c2e182c618866b0302000c02848079382051c635417d82fa0984134853913310a1e50f8dbf0902201a0bec2870fde0a3c0be486786ae201c1ae88638fda28523f7c57d0ad61c7412d898082fb262c073819f02fa27040a38243030219b433586630fde1984266860a90bf28642428a1e907718ec6df861c8cc3067c41d89c1028e1984335828f030121664d7883d890e287a330c66110762704038829119ee073c41e89af00ea01ec428c971137e255a41ec287107a25c403c8a170b62120c50c483d907a255c03f8a170906121c6d4483d906e34341f48d18907720ec4e9808100fa0c344d78957025a27e241dc49d09461c7467a89f912ae0c3c03f89af143e121c50b483789fa13c4417c3ad1a1920ae07280ba904b1c540e7805090470c4c4e9481d8072127c2508d811be6285c1db83c11c4e285240dc4f10ad6176a40cc075010225aa40bc9950152260a40ac49f094606c40c940458946128402280ab0031204e1ca833a900f0d8c1b48a188fdf27046e489c88413127c2518d8283e713c427f84f7006a082471f87ef03e5201650f84a513891f4627f857d0fa11c5624e84a30e291fee4ab839d142d1fe637e8da68fef1f9441482c511c11fbe27f84f103ea05b404980348fdb127c250843506a51f8624f84a31b3d1f563ea849d10e11f5624f84c110ed1f4e1b88da68fa338b415e47cb893e128c6cf8d1680b713f4278805a8e57128c250872a8f2713c42b585d28e8f13c42b5812d0bb51cd64e289f10486264a395cd93149d1c7624e84a303c61c560da81748e0b270c2528a1a8dfb13f424e84f109420dc4349c3b106751a4605689e28ccb13d427d85548c870254612462186ea308a0c6c017031a0d422fcca9507822de22f2cb8316fa0eec54d45d197ca019a2c3c5ab045e16022c2c1191d5115961ce83bf1a391506188830b16a514e60548cb28a632d5c553841b16c1133e178840687bf0db41fc42df8a4e0b7c0e38cf10bb50e362358b8c86f30db41a942af87fe30da02dc05b07650a160de82cd05e21a4a139c5050b910886016825f04b606dc64e42078ba212aa0e8c5c11d3d05761788149973e22ec72a85c881671e24089877a807b2a9420e8b54805b17e4263803d001200b42b48c050eb9029e29d86fc814b0e1c1d6402d8bf2131c01e80a50292057447b84c1127e13b44908cd1005a243a052c1d1029205742fc803d0166029411b84cf099a029a059c4cf0982133411b88f5014f0cbc1ff84670a16212432e87290e4e1af436785311c62337c211841f014e01fc07480b283a317e4260803d03a224bc2b68207174a242a103c1490bf2130401e815d03a200b447a41d183a205740528149007a17e41038cd109da2452103c1d102920574052803d005a24020e8c6430ad231240a4815d014a00f42b6802d174a23440898273117105762fc84c7007a057443d41c1836208420aec15d007a14e40048d7482bb17e4260803d0f9105262c2803d10f900b62c385f90a1611b464587290d7a0f7c1ca832f007a00241db8b731b1a0cec19e8b7b002200b41dd806b1531029601e885b0a7e1a4401ec1c1040e16342fc856d0a1600f417882c70aca0abc29b810308ca0e343a9403d840e15b464385f9007a029426084ed0bcd029610386430f0900f610380a50ada11dc643803d08da0a143c9403d840e15b464385370b6e17e411b8c8b0e521d4435e8c450a1612541978379044233941d2814903a2133c01e815d0cca1882103c757014a11cc23a82070eaa15043a94207840e1d6a276c44709d9159616382f118f913b619788490e56324222dc2f30ff5076e0ef807d03b50e2616388cc85531b5464040a5814a0702153c10319810a166a9810f02321e12052c58d08b61d5c2b68285014a1d3a142c11910761042052c58d0bf202942f281c0840f13042fc41c18b0a1d7a052c2c70b0a1d1c2fc8585058e029426387ca814b177415282f1014a0bfc5b740a58a3a0b1c05282a50bba17e42c385850ad207041f8805f0c62325c1c48bfd05fe34e41da8565040e363408d84b7050a130445f41c185e2337416380a50bf2161411b856d0ad21e7423384c103821efc5d288ff116e24241398c4883831cdc28681cf0b1a16dc24a853706f213b415382a90381179662d8721171e17922f3c9e90ea9179617885e4841f0bcc10744e585e213920e8c4eb03a113962f385e509ca341a37fc5fd1809108e1ff832f08ce108a36dc56d0ad2110a369c32f1aba3392364c2c7109d1a5e2cb88048a83) (q (ReplayFast.packedGroup 6 0x13dc03183d907a213c42b581270bb61eac27e84f700c60f641e884a30942364c2348127135a38b41c44175893a128419d4125893a1284409835900f20f84361862f1bb902fe24e8d8c8097012c51583bb144902f60798cd680a3121c51c404b877e0f045104025804a262c05e89a3009604744d7404b943a02f44d1817512e200944c58075024a048c4fc8957009600e440e8d1f00a102f605e80bf143605d44b88a1d08ae15ec27e810308ca13dc50b83d3077e1e8a0bec3bb1a3905d650e8175142e05f40f98999056600944c58045134637dc0f389ae83e705d450b8025131602f450d80a917da287401b804112ae1fec03f80530c5a1b2c6f18a1503030dbc3f64175817a02fe2408a1e817b00944c584a30942079c4d78205025e27e40ba89990302020403a89d312e2010400c830f017a02fc60689e682eb00944c5820501522fb4020897103ce26bc03a81f513462864076813f0ca618bc68183b703e6287471483c102e90816012898b03ce07d42bd89af12ae01ec0c08999179e13f427883b308ca37ac0f68a1a830307d44d181f303ce26bc50c81811bed07d650c81e7135e03b4012898b008a0494091897113f2255c03a804b007236ca0f9c1e7091507b60f6846708da1efa0f6c79d08d21e520f3ca1b004a262c27e857b09fe15f42788129023a04ac23283b3134627e440d82bd107a1fec3ce8a1d08ae0b1c4614181884a10ac0ba417781522fb20baca1502bf127c25083788097073c0ec81d713821c544e94025804a05d44f380b5035206944e987ef138100960128a1702ea279c073804b133202740bb8957030202ec31d815f0cce021414d89d313921f2c40a418182ea279c24e84a3046e090c12089c113f207b40bc41778096266404e8025142e05d44f380e7016a1274251807f02be02ec11b824313821fbc0bc89d31b7e06020afc17513ce039c41d404b804a285c0ba89e701ce012c0bb863b02fa057c4b886171862079c4e082431baa02ec4d1809b1b3607ca0f3c025142e05f4025817513ce039c0af89710c2e30c40bb863b094612840f382370176026c04f80191346010c0f9c9570dba38720f3c175016a1fbc4e989e701ce127425181790303073c6dc415f804a285c0be81770c76012c0ba89e701ce1274251818113a6079c4e086911346027c05d823704822f2c0bc89f91392073c0f6819f12ae30c40af41e782ee18ec0ba89e71baa1a444d1418182ea279c05a87ef1382375471e89a282fb01c403c807f10a105de0128a170cce05dc042829b13a61f844e44177804a285c025817513ce039c30e404b86ae0d941ac8863143100960ba80b50afa15ac012825d0fde274c4f3831310b100960ba89e702ee26bc41180251346027c0ba89e701ce012c05d863b0cce02d43f789c1093e128c50f85511b3e08344e481cf19ed05de0ba89e7093e128c0bb817d1b3e27220bbc181138200944d1809f02ea279c073804b017618ec31489d302ee255c0ea815e82ef274c0ba89e7025a05da0c0c0251346027c0ba89e701ce012c05d863b0c5202d424e84a30fde05e44e981cf02be255c0f68177861a27e20afc03b00fa0142025c025134605d44f381ad01ce02d42b8857b0afa15dc24e849f094612842b58243048227044fc87ef02ee05e40f689d30066073c4ab807d1312189c30d8d3710ce28546d6804a804b05d44f38025135e057c120812113f1057e0ba80b509fa15f427884a3094215ac0af895703ce270412e818113f226ec0ec8d9314360ecc3f584670fcd079e01289af02be05d405a84ff093a13c425187ef03ce05e409081f483cf05d42be80b50ad6096c0c0c0250301057e012811f135d00960ba89e701ce02d4012808100f601d44e9895712e21fbc0938691047e28744cc82b302bd00960ba89e701ce127c251830f0626287c4fc89d30aa21c740938d9f1382255c4e48243028e08340e78025049505d650f81750902286420c8a1a830304844d741758302198c0f989c9053605d44e9819d041626bc0728a170a9236fc30d8633040a0c440e781e713f2255c27e84f1075a049c68689a31b8e25c2105ca1b0832217a0f3c49d0946073c0ea8d0f138105d60c0866303e6272414d8c3102ea25c40f389570072082c4d78051039e1c542fb89c0841705d44b881e712ae00e40c0866303e6272414d8dbf1862039441289c10336383a0f3c1b90122190c0f3820a8c87128c24e8cf5138207cc4e481810cc618dc4fc82451b82073c33080431346027c05d80e50c8626ba330c4fd09e20eb47434209813e20aa0bac1810cc607cc4e4829b0c6e05d44e08209135e0394330804117da026c41789f9048a02ea417c4fd09e2079c417466183e627240c08663053605d410489af1862255c33081cf19921b763fd8a1a8cc3022c612417583720604618849d094636840ba8cf5046e073c4ab8d2b131203744d18691133108260c0866303e627244e0820912ae17de2fb89f903b237022fbc9570302198c0f989c9053630c409089a314361fec6fe4209825a20dc10489f88537285c24e84a3010a01e403f808313a625c44ab89af025a33d441b89f9138208260e78dc083e706cc36e41818c8206043308208830306044cc8641187a0acc50e4181830207cc4e94181830201c403e807710a106064e4819d053628440c085f710ce) (ReplayFast.packedGroup 6 0x8323f5c07f0fd51fee535807914811fe656c8b0b061e2c123f6c36706ba2de23f5c07314f11fa63f48a7d00e6292a3f4c07b00ea28f23e9c141028600d23e5cb0515b20c2458747ab83f6319c188830d15b90dae1b580348eff07f439d474780ee01f451d473f801a0182165c0ad01ad086e61e864104361934165810c8e3b2b6c56b830d15bd07960f28e868e2b06ac0d681a115e51bf613c889089cf08b4273438987820e22378c35907720e22301c6030de229dc1cc8a648de30e6c1ce8b728c072dc4538839f17010a1e2f283bf07722a3a0eac2870c060752291c49d0a46140a225c50109f6112a36ec3591bd91b4e0d680e71a6d1b0e041839d0c52194c32a863f1862349c6d546a58b6a212a0aec2190586057234ac15b18be314467244bd811600d20ecc52f0979075e3528e8083a729840eb81d303b2294a0ebc1d714991a4e66386f10d99129625287da85ef0bdc6f442db8bfe0b6a348c32f173a3392334c5d70bb215bc67443978a5e06f40fe82f1058a178c1228d150e020e5a11fc219047d199e03e861c85570b2c15546338146042a0cec14f1cd1031e1128258800f0394040860a80070674003863300ca000400180c683eb028c0fa4661836a0962122c1bd0a5e07f441c81dc84771254122823b1cfe129a205c4ef0bdd0fae62e808707d50e361bd838d08d635c216bc40b1a99062e0c5880282e30b5c73181c7044e2b8c29181711911190e04983f8855b0ab424541f3858e0bc40f9463d85e62fd22bcc24d18b2077a0eaca6303aa2bc2119c579046a08cc0e38b648c6b0dd45eb42af8b720aba314c07b1cb1161e25185868c03143436945f78592221a2f5c50d1cf916260168bb687a303741e84563805a326a27fc02d1919137e0168d4e84b300b412c425f805a097a12dc02d04b512fe016858888cb14246b3444185e6158a1f1cdc300490f5e191863c87a3027405d438981ba027421780671b6d0de666182c705a61cfa155c60f0d2a08646a584df055505762cb815c86db03b407585b286830fa45d583cf010e34e219fc42f1bed019e31a86b500ce00141a0433781f6381216ac4770f5d087e10f8ae5060e2b7210fc313043d0b3607180c8856f2ebc5cd42b39b3e0a0a14dc469183e10c2146c4ef09f607da143cb0b14aa0764576425d865e11b416a8c430d99092e29785051ac109065888b16847f125461b41d783ae2baa105c39b1c3907462d5802d044a0742102c32f0d9908061788469058e07ce5f18bdd0b95051e046814683df0dac19b414786da0f241fc40bf9a423752025c133026a07bc030404589fa13c41d9401f803e009403d8075009602fc6de89450fc225440f98959064212d40a38949008a252c0518201068a0f546d5420183e625642178960808b00940f98959064201144a38961085e079e7048c3c828f01ec05f8075128a1a4405f807b009601d44a287e112a236f40f98959096a00942b8857b093a127c0f380f11b2e10ec31081b5028d079e03d80bf009601d44a287e112a236f40f98959096a009424e849f0bd61c740a3c94f094a1f0a05fc14703ce02fa0fac4290191051e03a81e7028e012c03881f503720a1c4be41f592ee16c44b6414780ea079c0fa8973004a012c251849d19ea259c2528071093e0dd40a38965040225a425a8c210f9625b413488bc828f0dd4102802500ea079c0fa89730642012c251849d19ea259c252801f00e215c424f80f7184200d44b681b112d212d4481801d0d5e11041ca83f90dfe1ae44bd87d508ee0d1200ec147003a19cc3348185051a3722102c1e703ea13dc27e83d68403205461087ca82f3006c00f817883eb0094025807503ce128c24e8cf512ce1294038815f06da00944bc81f50fda105c4bb41f58ae215ec24e8965087e30843e5896d102a25a4134877e83e70f2424f84a11c4d079e020807100d105e60bc80c8818f080406341798c8a1ad41a0404b8102276c040881902f2020c4eb804b00822fb404d801b004a10744c18d9d133e079c1db83c913ba275422b842f108203220f3c179103201c46dd404b80822fb440b8025083a276a012c0251ada00943e9804a82f3020403d895282eb0034034404b809604f424541258ace180205fc08312e9012e012804b09ee13f424e8da71b1a0dc437e83cd1a31018e48b84c309822462025c0bf00c6012c0128979024a258c242841912ed04963e981f4817f00943e98d6d0915018e0258025017e13dc27e849d1d56018a05fc7d30049018e4be8d190ff1012e012849f00c60edc5e68da706e2012a031c025093a04940318d8d1361018e01287d3004a05e403184f709fa13fc2be849d093e02fc1e881e702ea0e5408f805f025a1d1c4d289fd057a08140f98909109e0b344084205920e203c16688ce83e70d9c03c84bf056e0f8a0bcc49d1b1a2882092c025024a05e43e981f303eb04a40f341f38fa626346b68a27083228a20e2c457085e193a0bcc7d31365049609289b7024a009427e833f09ee018c1ec83d103ce13f427f857d093a128c2b5811f0e8e04b409482bd140e26440ba8b9b1a221274251817903ea270a092c33f07b20d640128125038a079c08f812912fe07cc6d341f5848a222444e82cd0fd107ce1b98419134d079e27e849d09e2128434941c5933a079c03c894d00720e740e241e789fa))))) (q (q (q (ReplayFast.packedGroup 6 0x9419584fd0af626dc517801f06c203b424583ed0aa2117c51a8e2913b623ec18889eb061606ac2e58a070c321c8412886ab171e1c145fa84d48f4f13f42bd845f093a127c08d83e308da11a44734063946a127451785710af610ec511842700c51cd6092848c8e4b009439a8a2e8aef00943928a388a4700944dc89cd0a46007c2bb83630cc6067a3c7c09906ea30823bfc01f1c1d1dce1cc8a2c8e8f0094094873588362642392c417146518ae3928024808b04bc022457781ca03ac4c24251804a0cac2b8857b0aee12742b581b704a218aa392c417083a263a38ec7e50ffe1fca135c4c10eb10996043885a84c7098c132826a8e2b14dc3d347118efe1d72147c291051e1d8a34ec3590686320c1f245d395f22144560440f881e174a2d9cbbf06a112962c68cf90b6509ae1358af483a72bbc5ac81d30949191e72981c102a9140e64a81c70a4e206c40e85028c671634148821905e2217461445f991ee075c49c454b85220a3c441438d82060e321d8c3f10a360ec21bbc5190bfe174a1a6cd590a9601341bb834c8237046c49b45f596c62afc2148b68861f0c3c38e457389e613e42a9430f861e2ca41898b0885df1d3c177874c860b15cc16382d10ec90c0e1818b0d060a2b522f7c371190917561b88324831f2d9c0c78b22861f0c441878b028a8313d427d85568a6315045858305161d065e0cb85d51a0500f6298803d082e106455145e5867a0cec0198dce8b7700b46ab41b38126318a0a9c1b302a508fe2dd823e8b7f1e3419787848b070b0c16287f4850b141429782848ae71e3c161877285ff0bc417f8b508ac314cc2a1c5130509052e03a814b1a0513462a684d08a6b1d34089874e8a47009419589c5139a1cd44028dc88a0f00941cf839912b513662c682f104321a745ca44d18a9e140a216c37310cd102e1b1802487e70a3c148888087571664179821709b10e5e178874e871f11a417b43898a7a3a341e642fb91d20cbc49242f78b961c8436a8b8f0ac1079e1ac81e685ab194c32a863f1862349c06442b5814636aa119c57d04650a1e17186468083328402042598b7214d20ebc46703ad07d607681f48493141c1cb424188ea0b52118c19b1c89081e2c18206845f140460d422985d2343210fc21f0f95079627e84f707a5065e01f8632832b3aa46308462810f0bc4422406594ae0e741cf8b30809706bc63d8280808f01e40398a6e8083303c0cb822904b1003e0468c7280071fe42b3800301f6100400181290082000c07d800e8083159c00180fb0802000c07d85671c96047409580411096010e23084630ae61c92020c5d70bb215a42054003800603dc7258870800706542b3804b05f6012c2b387130ad2000c023809118fe01040218c6303ca35043e140418ace012c0ca8041091d012e00180470a8a09241184047832a159c11782fb0006065411782410ace1c4c0328c7f0082318c0258711010e011a025c5690ace31fc6c787c2808f1c4c2b4854318fe16fc71d85230f8501062b387130ae2150c001819500ca16fc14380410096011a143c5670e2615d40ca83750b4a150c6f3800300ca31fc61d806118de0be2117c56700060654222823104820f641d5805f0efe08bc54f42418ace123a118c56700060654032854504620dd41fc42318ace0654247422f9646107412041958a8a20ac0ca419d850e17e42f241958ace065463f838e832b03fc24180031a32159c63f8811108621040ca841d08a20dcc2a48b16832b1fb454a8b79158e2e0c58d80770711064603c808515010196049848e8007000c07b85f5001f392c43140038ff221a42b385f5105e04cc09d848f07d20fcc5ec87470c1a100406d85ef00060ad427784f9102e11f2001c5ef10b20ccc290840101b6183424783e907e62f643a382b5032a17b417c8003045e003c141842d033a12aa001c74718fe06446d28003046204fc6c380370ca618bc032419598fe37a40ca871509a2000a15acc7f05ee0ad40ca821f161e217c00148698bea03fc2418862871f150c2418353011201a4008838f0ab1148e2918d8e8cef131c3ed45f58bea159c38985a51bce21a409d8873026517d62a2887106ea19dc1fc45ef8bde17d42d28873856a0be2438c567091e21a62a2882b0ace120c07f845106e621a42a4883c8fd301f403f8b1a8be717cc2fa857519a51b761dc86dc8e8f1d1c3f4429b86f60a6a437c75f08da1d42434caad170210745b8486786ea0ed2001cad914fe219c558800315a5219e56e8ab104d22b4a431ce0507690e161da852518ea0ec41c2833890bf0c24582474781021d1a42cc4ef169521461358269165d098e5608ab304c62af23fcc54510551cfe17a84150e7e030a3d5c7ab0ff1210e4218a9e909707b442048438a922ab2420cb810a922c8a41ecb23153e107458b483b9812042a1d6c4f109fa0eb241cc0a911c5148e41b852289a31344707483786e60c92417c033005e1142415c7d919c2114240bc391102d209607b82ca904701fc61f481d89e632a240dc4ef10fd206626384c311d920461b783548237130c2638934801f003c08d462b9c0e18ac408481780223a421a9c3cf06de0d4a3e1c4c709861f0a08dc01302350e2e22b82910ed50d4e2a183d3079e0e2c1a9481387822cda408c4a30b01203e08a8018900706c401a41e383c6) (ReplayFast.packedGroup 6 0x65e08e8a9f16462a040128b1b187a19046188e1f0289051e08e8a9f083a2c8a012c483163e2c8c0128417162d051608f8a54804b120c58f8b23004a106454f4025804a0c8c241814502de0d3a0a2cb2509062c7c21480e316462a0408e8acb08ae09c2012c483163e2c8c20c8a9f023a2c942418b1f1646031421e84291596115c01284630f5d01b656c8b25091a123c0368145001e2a020a2c0df164601d442386530caa18bc618814514aa00e470e8df51bc20e541e08b171c022c620a2c0df108e194c31f8123153e30f441e842f1c6e2c62036cacb01462b645918b2508ae01b452a8629007620ea036cb2315962c9422b8ad900da05146bc89ed07d21ef40018240828b2b645658b23164a115c036809306ea037c0a383ed028a018400880371bde071458c414596462b645658375164a051c22b806d1596051456c414788ae190c1db8147067e065c58c83c91501051e05180df00ea2a040a38b19085e07140028178828b2c941f6851d1896204458c833f028a1c2a036cb2501be109415a8e170c9e192454080370d3e11ec1db806c844b1fa401d817d873a346c029416f9646109458f8417162e05bc55a8b25091a122421e811d1c6e2b2c52a845700760f6a0b7cbcf05ea00b407880a913be1234244811d193204a40958371178a08945858d5f06be32e41bc83a905ad054619c816f018d053e1af8bce828b020c03a8b1b15020f2c68c4073827a123202fc05f150e2d0c1dd8b3a80bf017c54183b91509017e1df881280af0fec55c4047845e071c16e823517fe1bac0b4805f008e2c840618dd1076a0fc4670404785ba071c375822f02a20adc1908d4317fe38f40a78145036a2fcc0a18141023a1f4c5d78047042217f431840478286050416e81c70dd62ffc0da805f076a0dac2168357072a08d40e784710a8a247426d8261008e01cc3f580570c5a1b2c1f38aa10b622aaa039ca470b622912023c047084a05f4199807300f21fec20c8a6c86670ccc1d383e70d8e119452d86d314d1119607484190c3606b452e43a794d6299c52880e91ba50cce01c8e1d19b6189c1998b3f0da62dda199c4190b622d020bec17d06660e9c6f28a8d0b622a0a1d3ca410b6228fa199ca910b622a120beca97150e290c54980e9035a208a023c24101aa05f41d380dd034211940238333148511c60a182dd038e1bac65e8bfe88cb30fc5398c3f083229d21d3cafd08322bea199c07f15250ade16e81c70dd608bc0b4801700be14a427c847c846b08d40888c6e845f017c16e81c71a260b741178bdf038e1bac5ff81b500be0adc0a08859026e0ccc1d341c3838622120beca7b14922b0c0be8ac486db07f433b40af815e2f2214ac36d052a0c5a14fcc6f053e2e62103c67f040d117e2d48dde8493224c12488ac840f11940ab8206881701e41dd806687f710ac2148b3a87c7169437f439b8a22142c47742418f5a0e6c3d6824108e61e821e6c02d1a01091628e8244878f0bcc3be4045808a136a1d6c4710d1d0e9e088880e85670b64159438d8ce23302159c02d044e0acc65c83fb0719044e3c281130eed0e7e5c88d90873709043d14361811a2f6200fc01f09a10d7e00f85ba86a3007c69441d1803e0742190c01f0df50bee00f84788587007c71942b3803e13fa12bc01f078d094600f8256815f007c0574245803e2ef2119c01f0b0108062998200845313d427d855283cb02b463b8d6f01a9060622387b682ef13e41c98e430971057e2238788825f0b0c31940638bf63a8a02dc2c309b101461628244808b14741194025874e175200fc01f004a13dc2788063008a016c02280630e56007c01284f10ad604bc20b862b12ba04ac1cf85db0fa20142097c01f025218aa028ca030f3a0b1c23488c2808b014400f8025145e0d84097854502be257c392811d135200ec022839b00fe37fc61983e682bf1d1c00f412f803e13c42b587250256176c0928a3880c7007c012832b075a121c241857680b7121424185530ee60602028c01f090a28e2022c0511451007e012832b09e215ac00f85db0f260ddc02d848100c618ac0978045030104be3158025082e0e7c097895c80c715c42bd84f10e4a018c0af843f1bd62f3a02dc01f0ad60ddc27885db00b6009419583ad03020e64283841d025e263202dc02506560eb42b5837709e2176c5148a3503020e6c4af822912f207941df83e3093a127c48184c31209007e128801f090226e400f825105f6016c205848109e213dc2aa878f02ee30e40cc89f101d61dfa0bbc5710afa127c25180fb01ee1fbc15988150a45016e012832b09fa13c424f84a10f4e302c2d987a7090215c4012832b0af610744c980fb1c96110c02d817685f7094400f84811471060624f849d103223bc26088f2803f009419583ad003e13f42bd845f03d9007e128849f094226dc514801f05f60dbc0c0835113360edc06f813f01be00941af801f0cb2301c35b84d307c90bee51a84fd004a28a427b84f114460f3419083b905f615142ab869d096a1f844e542fb94520ee4012832b075a127424f82fb10320cbc261890285f70094190849d0d3a13044824251804a123439a85fd04a2122c1f883ed0aa238a417d841713690bee27e857b08be1f54012849d093e105c4ec8a3106160c4c47d84a508d214cc17d4251891a1cd42fe87d50a8a)) (q (ReplayFast.packedGroup 6 0x13340838c5f03b6077c0d580b700c6014c05c8627049a17dc337868b0d0e04146228ba90cbe129c203832d0c12187c1368186820f0b2410c815b07fe19f4344823f0b5e091a05bc1bd059208640ad850f07fe186c30586270cd6056405b818903be19f433d86e10d1208fc5d482470562101c0838267030e129c0a6832d0091061e25981868313018c0294159837a0b2410c815b0a1e17dc2bc810700a5018e164803b07020622027c0b507fe1dd42dc837b0a1a0cbc23387e302b6097410286910de6111435f86d10742108c1ec815900c6013c2d6823a80c7132c031404f840a1bcc3688423016e0894286837b08ce0cbc35f83a107fe056c34883690c02013c2f5803b0dda157424a8d3d004e192c365823507ca1524134869482b31fdc47082190b621a4a05ac85b0eea02d40a3882905c2056408180090cd1056624a8e810bd6075c36c86cf084608f42d682ae828f119c197850d06f60b442e681470e521c9c62286bd0d9e33941d28e31044a056401d836700fe310205ac77504ba056c10285eb0c021bcc081804d0da2108c05a887d05c204e213bc2dd1cc1018e031848884d306f408442358daa3a041bd85b9077a04240de8614844b0ffc233832f084603a420f41f7898e237a0e0c1bd04320cbc10286950d261bb4183883483130ffc0de82190bee0ac434c869b188a1844366841d08b904ee0c4815481ab053c3ed40c798e21c22061cae715390166172805880bb09dc06340598536147c13487c3050e0ba4737856f09b615a428f80c300b201740e3823504d2151409d8bef1796117c143804704d2151411a81c70186017402c82e91cde15a42b782df09b604ec5f7811f01aa24740db8bd507f2122a06ac51f050e011c1348545046a071c061805d00b20ba473785690ade0b7c26d813b17de2f2c08f856d050603540e08d8b044907062a2848b07be10ea06ac0d51bb60ab209dcce10c8e2f6c0e08c0d1afe0a0c1a580d481870a1c11a82690a8a0ba42de850319c2030c3ec81c70a4e07dc0da8035012a04ea14dc5fb08290a1e143800908290a56462855f11250a1e134851f098e0a1c2af884c850f09a4263851f106509a63ae82e905f905b614b816d018d094e2d5835e849f0a1c02340cb81be244c065423381ee18d20a7c545029d08be2928050829316340a4422b8a6e150a112c70304fe12ea10dc20d168e00920d7c2910b220b1c15586a30e2e0a5418a8317172a02041b484c4832f00b41158232832b101424b86a483232cf45a7842f157905be29d82fa80a314bc28481fd037a178c16280510e020d320a7c1fd0297083401240af815e10dc65241478a220a6a0a2c0ad193104ce05480d71ca204ca058c255035d023607d8d970a7202a45e78bc508660d7a039c3b71a3101b61ea82b480d709a406f8d04804b009455a806b00e62c7c0748a9f015203bc58280ed15b201b406d80c30d0204a409582f5049e07c47108b0b05720de2039c06b004a2ad44ef807315b203ac0728b05153e02a40a2806b00e62b640758b05004a2ad40728a9f01521bf45e782530a6101ce591806d15962c9422b8483163601ac01180db004a2ad40398425021e10d458c83b908f61e8c37183410d4e37e418f8e83162d01ce0368b2315962c9422b806b01b6009455a80d501b2026c0588461043501b6036808d15b101b60368025156a02b403589df01d603940398b05153e051621b813388660942046c06b164604746bd811f153e2a0452a80e9163e120c5928565163501b60128ab500d6036c05e840080d7009455a816f163e01ac5658b2500da2b64247800f1502211c32c8075015a03dc66b8d45084a2c641e0806786ba019a035c16f163e009455a80f7028a01b456c813302962a043108199011a2c8c08189df00d606541f483c916320d747078147082a07b2099cb2302de2c7c0a28b2508ae040c0368ad9004a2ad44ef83b700d62a0401f88470782194c58c864b1a8a026c085406b81ee023468c806b001a39945e48bc5026610cc0a74145891e01b60b78b1f09062c6c5928025156a065c21a8b1907720d642268b2300da115c565822f1c4a2a040c8814507c239cc36281991862376470f8a5480db05bc58f8025156a065c21a842500da0894565422f9af60f3a112c48316362c9458c83b906b2009455a80f708f61b8c37286a7081637e418f8a81162e02245ec8d311d0501b60b78b1f09062c6c5928025156a065c21a8b1907720d64226842501ee2c8c081810f1c321e8c37183410d4e37e4036419782de2c7c5928483004a2ad407b8b23017a2b2c22b8197153e027c6b980d9002639a410dc025156a02c458d8b2313be089452a812d1616086c3b5802d06a2137a10dc2cf05a21d0c20a87be832f00946cb8ab482df009455a8197153e365c0cb8a9f088a05ba0cbc419164505161ce814480db0c7c036414780f601d452a8d0d150101b619a8b16804b01b40cb8a9f1646051c56580a3004a2c6c5928457044a04a452a41979646051c565802516362c940cb8b19077210bc70c8cfd1879065e59181471596028c0128b1b08322c7c5928457044a295407f80b5107a38041ca8d89084a30f4320868508de086c0968b0a828f35ec08e8a9f164a009458d8a8103221bc458c8147162e047454f8b2308322c7c1b980250646065c2128bc11bdd) (ReplayFast.packedGroup 6 0x2f5200ec007132e002c35880270332014c50080e3130e03ec35486b30c6a27fc00e896f0116385401b401d80a62804071898701f61ab431386a90d6601dc4fd801d0122082c4aa40778932125c1dd834280a7014c20d898680d301ec02ac12312a9014e354801b1356014c4d0801b13561a0c32a8007132e048c314895480a718fc003899703ea282200dc6a900a6280420d801b130d014e1b186ad0c4e1ac43548007132e002c24d8499090627fc0298071012a0224047802713a225bc4aa81a10352068c02a8039138e27844de81cf009202c404e898680a7120c4ff80ff06c61aa43598007132e007401bc9fb1c46282200ec6b10d5e002c24b849506de38540cc8027010a27444018c21036a271c4f0801d1379006e003899709361264094811d12aa268401d80a30091001e00d8037000e038c4fb40238902282a003c01b00d233bc29c89870046274400389ff010a06ac06d805280d301a44d0801b0a72261c01189d1135601dc31d8209062608dc14e89e080ef001c4ff801b09321ad403b8ca5084a10d45048e1b13f501de00d853901522802034c01b0a72261c6e5805380422802003c01b000e280402989ab028a2f2429c80151c2204e2029c02313a202040038a0101ee006c005813f0ca61acc02980d7059603ac00a89a11c2200ec4aa400786e2008c4e880771356001c04980f500d1024e00d8539006a1c6c049813080d30c4c4f04007833200bc01580771356008c4e8801b0936126438d80d30a722684006809b130e0da4034800712de00fc024407786e2008c4e8801b0016126c24c8c2b028a025c0cc89a11932003404d836900d225bc03b803f0e1d00de29c8986804700dc07789e10036008c41c8987017a28041198825033206d44d080bf137902f60118a05003620e420c8986804700dc07789e106e202f40118a00817b026407b8233100606640da89c7017a26f2077c1b90265008e01b8371004602a601089868047026407888c1006a200c4f08199036a271c4de80bd004500de0548037091503ae24d849901ae026c02481f8806f02a44d5803713c227fc1b980f70106006c005849b093206b41b380eb137a06d401a84bd012225bc4aa8d3d0072036c024809b01ad03ae0d6801b01b6209441c89a1130e02fe05f80ee815300dc4f0801b092e12540548a0106e630bc07081ad036a271c4de80bd1072261c1218182817b125c24a805301b6007435c40a981da00de00d80f51cf1006e05e89c7034203ac4fb803701ea02f44e3801b14020984005849b0932125c0c286750cd619cc35d80a9036e04144e8813313fe0d9469e861912aa01c403c836b12de27ec0a6cd19076e0d0a099c371013230b2082c037015206dc130849b092e02f44e381850cd603ac4fb827913ea006c500800b1c9a27fc1b88c2b061626aa054c01b14020da4130849b092e02f44e381850cda198c24a89bd046200dc13a80a904be19d436f86730016186426a81ff09922742054c037017a271c130849b092e12540548bcf0d0208dc4de819b1a4903be24d849504860582076c5b113c103ae00d80cd9402105c50240bd84f600de4f0801b004716c450040218832281200dc0210046271c13d801a80470684010c021004626ac130849b092e03344e381850cd6194c07b800b100e392c4ff40218046098424d8497019a271c0c286750d76008424c8425086a28244fd8e1b069227fc1db83c112de34641b081308047098424d8497019a271c0c286750d76126401182610936125c06689c7030a19b40108987093202f44d0809f0c0e00dc01f8d4712dd033606689ab090a282a071c41d140903860d88c2e81b710d44fd800b00a60d7470940cd84fe27d413d830913c102be041808113fe27440d8863480a7126424b8023884a10d44fd835d068900864a1808c803706b44f0400b8936125c010800b1356039407580df130e27844cb801b04c209ec5e789c71a46008a00dc00b1356037c4cb80e5130e03ac4f080ed1402036c4a181328017002c00d8145132e037408e89868037002c00d89e101ce03844c38539132d006e4d0801b130e03744cb80e91402002c4a18053005a02ba029c00b0539006e005801b093612640948a0512aa00ec29c899701c6028c50080490c46014c1ce848313fd008e24d84950199002e00d80210936125c130800b140203a407180ef130e265c4f0811d015209ec13e89a1138e06143368c310045033611b82550209008e4a18129140a255401d80531bc20e541ce89f713fe17bc128400b8046265c06e898704c2006c24d8499023a04a450289a112aa028c01d80490016188c3228de1019a27dc2128336828f00ec0948954820f04744d0410582c226f2011c2610042126c24c8497020a25bc011809b015a02a44d08987007e039c30389e10cda09ec0c289c680470984011802101b6250c24d8499092e35cc6a28bc5084a10cc4fd835f068a1ae43398185020d0416011802101b6250c24c8497011205d46b98d45178a109421989fb06be0d1435c8673020a041e4e3827b13c22f3c0738986820b126c24b818504c201a40068bc88173189440340b7807601fc0be40b585e206f41628514814306f43a7404f809e073c3ba879f028e01643e640638142027c22e404f8eea12542dc80b507fe013c40688cb0a1e056c10c82c9037a))) (q (q (ReplayFast.packedGroup 6 0x3a0c19a8371091101262cb840505521c842e684d709ba1b5a01fc5fd07b900e6175871d000100de148876c804f1c7c2ad40238b32116a00ec0c500ad006e2fe86a0802b14141cd400f83e2074a006c2630ba5002e59785b116d90016241855880030004002801516c500160068abf00022aa406e8a0d000e0014570801b001604fc32986550c7e18dc61e8dc507a20ff410b828b0b3e1a1c0d3824680170014570801b001a2afc0008aa901ba04fc707865306ce18fc5af8c3d084a2da45b3842f083a2d741eb8b5a800b2d9c5b4848316be03fc0068abf00022aa404e80dd083a050c5ad8373006a06640058acf001e2d741ac81c5077210bc00281791761003e5b48b6700162b3c22b8e011af21d5a005cb6716d2120c5af811f14c615946bd8a8a80030004005800d157e028c00e800f16be00040068abf09062d8c2fa82cc803b1904326800d157e028c000812914c600ec5b3810b08ae2da2007cb67001a2afc0078acf014600045b48457025202dc531400f823a0002005c11d159d00062468001084a2da40068abf085e08545ae4001801a2afc57080df003604fc32a8c310ca618fc24680fb1bee032c6d58acf0002048c5b3848f14c637841ba82d516b60e5474185ef072211441ca8e0116ba18145d68e83002e195c00684430b4e002c69b8261033205fc0c98af6801b0034247801d16c603dc0078e4a8037020c00d8b5e803b0034386400f801e0034247400f801a12342128a0f086a2d740468039001a2b84507808d1552039400d801d027e003c32c80671515006e040807b00ea009c5858a6315160fa400d401d8046007401b803f076e2da421a8b5d07822a2c68c8361027100fe006848d003a00346ed81348073003409a4037801a2da45af84910772362c5ae402780f601d45318d191515008e006848c803b283c6cb83b716d2008c5af873115160f045ae84390039008e6cb800d16d20f641dc8b5d086a1242006c00d09122d9c0068b6308322aa40118b67001a2d8c507841716b60dc4642801c804700345b18b6708322aa40798a0f175e0fbc5e78417003a14e45ad8327052e054200acaa908322d9a006cb67001a03cc6cb8aa9083a38145ad400d89062d7c0798b69084a113421a8b5d06b20ee400686f7004a0214013808f17762bdc2a484b507ca320c1a3400d965610cc21b8a0f006e00540068197004500de5b4848316be109421a8b5d141e009c595843316ce03cc069811f04a62b3c087838a804f2d9c7368a6280472d9c5b480d1015a2b3c08784570a9500766cb801d0a7100860e7814e803b094c5e7401b9a1a283c0f081eb04ae3462005c46708da24b2003c00b140202a4003800b80460082003ca01000e002c4aa400780aa008400d89f7000e265c71b8129024627ec4d589a106b601b400e400b8042006c4fb804d001626f407681b701f21a040558e03026d002e00d89f700420dc400581a3034a27444f080991181002e0108007132e0da42d889e10016196450584870c5226aa005c01b13ee00841b8800b0c3a199c03888c113a100864ff80271356020c00d89f7000e265c0058499141200844c3809d027e194c32c86b30c7e1adc36e8dab13f6109401f402193fe009c4d5803712aa006c4fb802114020dcc003899701f6281470586c2806f27fc01389ab006e006c4fb80390246261c0038997013a020c00588070ca6196431f86b71b56109402989fb007f31e470083b7072a0dfa01cc03712de00e44c38007132e027401389ab12de27fc00d89f7004228041b9800b100e194c359863f1b56109401f89fb178231e201fc35900ed00e601389ab13fe002c0918955140a02e470f403793fe001c4cb89a1014600e44b7803f006d00e601389ab000e265c4d089ff0106006c4fb800b09c213a4024803b12aa00e43268a051bee201c6e684250ca619e402989fb18f228241db845708fe1cbc086405393fe009c4d5800b100e194c3598499092e0d640a64049800e265c051849b0932181c01cc655004e26ac4ff800b100d009e00d89f7004228041b989ff000e265c005849b093203fc01389a1014600e44aa807f0076181c024862300a625bc04480350332185c1ac8dfd1c7227ea029c007132e028c01b4039807204a44c34039804228045028027134200e400389970016282422b8c3d04e219244b7869f00e6386201cc0ff003627dc1b98e0a804f006c4fb8007132e009c2128a09085e27ec6c68e0118f2148408f8e92804f001c4cb801b13ee04744c3809d13fe126c24c8c3d0c82181c01389fb1b1a3804290811f12aa3a4c01c8e2512dd009e24c849703cd008601389ab0042261c003899700a6028c0834053804e26ac010898700aa014c08e814713410156003899708522822029c007132e126c24c816b059900de03c801b13ee001c4cb800b0936126430380370c820edc1dd80c913f6109463c4037893612642e84027815227fc0418365003627dc0038997001604fc32986b3003a27ec70083950cb60edc63c84251bee0b5402a89a0803b126424b842b0689006e066801b093212541b18331004627fc1cc8a0480370d8c00d89ab0d5218fc003899700a62804071898701f600740408083015e01a44e889ff138e26843c7806b13c1007607189870d62014c500800b004e066400e89d10352068c4f089bd04aa) (ReplayFast.packedGroup 6 0x1d4018811f053a0a3c52f8067157a2d3c544856508522d142418b48804f159c2ba8c6f004d00362d28079001a0a741508b1d184900362d285a100f22ecc2ba85670b46335474480d9001901e62b3807b043e01e42f9407b8ace00942d2829d163a2fec38840798242327a00fc2d9003d01de2b38de680eb168c3aa40738dd219fc0fe84eb09c60df41c081dd08422022038c289111a0c540ab81fb04ed0046008830480c300440f6405f802221ba02dc01106f10166008812480ab00443da4053802212fa028c44b02dd00fe01f875d0ace31fc0df403f8072014429d803f04de159c60285690b4a02cc027811280a3159c29d803f04de30142b486f90ea21d54027c8490e4e1b9c367846d09da32d418d832b10da20fa01cc0110ebd00de2b38119008500ce01b87d9006500de012830d165e33ec019c3551962004457c8b6b023612d4364402f802200e2015c11518dd0046039802b04060042015c059004f083400cc71100490046039802717d21d44013807300ee01e417e85d70ad2176427984ef17d2016401b80110c0600bc302833d0bca12dc24980330426075401287db09820db441340118032009c039807705fa176427984ef17d201643b080371a1a00ac0a1806100220cec1e9804f08ea1ea426387a4809f2e1c5c1839916e901365a78acd08ae2d32015c027006e01e40398493005636d404887aa805701cc5f4805900563192013c03700e6123c02c803700ee01cc0968027082601341c24027827a0b843b08079004e014c0978784804f04b402c803700ee01cc02780270c05013e301833d009b00cc1098081004900de0398019009a016417087d705fa19a40d980770002013c2338037041a063a027c05900f201dc02982cf0fb6131c405404d80b21d843a78079009a0fb41f88077009e1f6c2af80830529013e03b871f00f20064039855f00a6119c60e404d80f201cc03b8019009a2fa416083e900a21d84027874e80a3006403c807300ee013410d874f00ee14940288676809f0bc42af81d9113622ac3f8837d0a1e06f468a404d8e3e0134233805516e50136027804d1192157c44a4055865e03543b0805511550136026804e80ab157c46d404d898e0a5201bc7db098e1d1200cc059003201cc17a803705c20bf40388000806f1d3c00c807305ea1f042af876a805703ec39f401980ee01cc17a807b00be016402a80370a320ddc1c8804d0ffa13e401585730a5601d424684450032183402d82910b7e2cd200cc3930a0215bc01e844f1872062c1e286db01a204ec00c407580e6246c0908706806f00dc03d406580ca3a3c59940378eba01cc38382c10a56016403b807305ea00dc33b405580b201cc17a873d00e60bd4295876500ee01cc17a805f00b214ac029807500aa15fc05a87688107222c05a889880eb19dc263807480ab01cc17a877080a701cc029805480bf017c02c807300ee052c040c36d0eb901ee03d805900e60bd4295807701020bf43e281f70b06020c3a440818582020403d805900e60bd429587490f22020e0e08774810301dc3e2407b80ee1f1403982f500f6225c5f48525070e103c0938413098e22ba03dc07b0f3e14ac0398be90a4a0e1c207812708260ecc19586cd0dea1a340ad84c71d32237a03dc0590e9101e603982f4804f0cf4723802680ef31d4039c00900b217fc03987df00b201dc6ca80730ced01de173805900ee01cc2af87ce80ef0b843a7407380e617fc3ae407380ee365417080771b2a0e5c6c88737014201ca01bc1fd098e00dc3c682f1073d01de263875880eb222c117824880e70b0410340718582365403882cf1146131c45240718cee2082036c2ed0e4501ae0e8803c80d332f4146403d844614d201ac2c70e9d00c616c811d0061007600e8ab91576109c55b4031844e0882017c3af1c0100ae0bd8554805307bc1618bcc803f123c007c00f0062003c11383f50fa601a401786650579003e00f8551090e003c014830f07da2fcc120400f87ee0fd401a83f107da0b6c243854f0aa200a400f8227005a39d403582410056097c25583cd02461c7c180800e8057121c1f883f707ea00a41f6802b00d6007c12085510a9a095401e8325048a319201ecb15007a0c44061406b844e0fdc1fa8035105a00a62fe8029006300ac24640298dfe16941138221023a0af40148664803f09bc035822700620af400f85c304a6017461c816300d901762e18253044e0af45e3805d02aa01b608a840c80d701c4018c02d09ce0c040e681cb195a044400c801f005a139c38d822718d2169c27a802b087a0c8c2548030801f0c3c0db800f03da0c0a018c26b0eb500be08e8589036e096a014c227013201a446b401f803e00ac03580fd0919007e01480310056089c2e1854d0a9e01ac07c803501ea097c1f6802f003e303c657806c805f03d401781c70396054c0b98caf179a10f2038c301178d01b61e2843c80d703042b1402b844e00ac12d810104be06dc61c402b81f630e411380fb00d600ac2408664805703ec1ba802b04de1142015c227057a2f1c08e802b01f601ac1ba8301006a12043d5406b8c6a01a60dc8660806b0a5c14c803480cf0a3c14e8b4c80bf14941c382fd0b8a17fc093840e801b00343a640578a960f3c02f87a280ab225402c80210fcd014e2ff82f50ecd013e02788f0809b)) (q (ReplayFast.packedGroup 6 0x1c43ae405787c61d72014c0290eb901562e7875c8037006c3ae40538a821d72028c3890eb9013e137875c809b39043ae404b8a7a1d72022c51d0eb9010e28b875c80830fb43ae403b8aae1d72006c03b001a004c01c400d801a1d8201dc00d0ec2003401d803d8ec211cc3aa403b8eae1d5423b85850ea500de02c8000803f159c00f403389861dba012c46b164d003e0028453001e009400a8001025a00cc1d88060806713e41ee8060804b00dc53b803d170a00cc007802500fa00542e580010e4e0484095868915a22abc04f803b1bfa03a43138623186218e432585470212112474c81a30c2d00de0968036807b003c01e4033801e00dc019803d8906156a019c2c1025600142358cd90e521af45c28aaf09120f6420d8e30801f04f400281fb002a00040958033001e11ac66c837b155e1c8439686d50c26018c18e80e7052200f42d88b84807b04ac5578483025a2e043018a7706ce0dcc03f80bb01c218dc0cf8afe8067005400083f1025a100a007c0150002001400a81fb027a003c3968613063a0c6414882ed0ece000c16c8264801f0054007402d8ace001413786f90ace005400085b50b921c9c16c828f053a1d544f784050e9633343a640278ace0b74000402388a6001400485850446114c002802300aa009c28985110e76093c42940238ea62fac399860f0072008c3848751049e1cea013c753002a00242c6853700da31f2011c5370a2211dc0138e5a800b010401e87530066008c01c846d10921c845c7802d0f5e010c00287b70a6e2f8c176872303e61e22002c6ff07c6001405940438b16163437f87b6805b212439386cf08da145c2da8591088e0ff445a83a30ad200b451b82390dfe1dd2020c041007a1d4c01980390046014c3d8846d116a1f141f1804e8083008c019803909da1d5201ec0330072008c2bf87af09da31343dc4037802a0002019c03904de004c3b040238072008c3ca80330706004c3e040338f2a0fc40534023804600cc02887608067008c3cf86ff07c6001408940238afe008c3a980330e422e3c5f5801310a500ce01180150002163467f874105ba0b8c043874f10ae1d9a011c75307e2146c2ce8d191aa6029463c819c8027004c01e8033004600542ee8469001e0bdc39087790daa2e3c22082f3075616645f187870ed2138c1538430804700541e3877d0f46166429b8023103e31f43a180410f1500ce009803d002a17746688033078e1df401b87330c1e207c67f86510f161d0c02287bc806733440098033002a003c3908b8f0c7a1d32019c013002a17743c082f3075616643b78801103e1f1c42783eb071a1e62009c0130066273a009c01300921d4a019c01300861d3c009801500662fd4399860f001d00ce116804b0a66125c00980150b6e0bb40198cd906f614443908615037619c415f403399a208b466a873b00ae1c845c7858d00261b5401985e10a2616dc026810308b20afc3ad875107d606ec296875c80af00540258cf2809b08b400980150ea20fac00784310eba1ca400a8cd500e61cea025c4690025012600a838e8087165410040178b261d4a009c7570b5600542e08d5300d610247348719174a161c08784f300a6010c0678013002e12b40b2816905461cec02585130b1a0bb45fb871518f9005e5e6883703c9004e009801702ed010e27c85ab088610fc2268329031a12e2020c511049e1e5201bc7bb0c7a1df201ac2dd00421cea019c4e30bbe2e4a018c72d0e722e82015c2ed0005007e0028712802b0054169873a802b0b440188035003e0a4c00a401f806a093c01982c1045a00ac00f803702e2010442a886509da2182020c1c70b86094c02e8167081900de1688031806620c400fc035002a177414f8103049e19743a84015806a0b0400a86c1049e0a7c081803310d619743cf4015801200cc01a803710d6093c0208e6302e211a40818031003e00542e387270dce123422285f90bd20f0a020c2d1038500de01a80050dfe0032019c035004f0b045f9401d82320a7a00cc2f9000500462398048801f11a42e5400b8ace010a001c56717f61d7400680190ace1f740018c19001e009c008814302821f6410681e30dee07a400587c305de12ac2d2801c801f159c00c80430066003a00cc027023e0062019c5670fba000c246856718321f7400882e300721d3c3aa875b0eae1d2c282859b032900462b382bb0002050c02d80110ace1f74001803f042205b40dc82ef001500662b38c190fba01dc013800d02860484000801100b600642f8804105de00ca013c5670fba000c246401d805a15bc3ec8803181a0a0200cc0691035003e2b38018801b003401c80050ace1c4c01b875d0a0a1d543a983ad0ead003601c80050ace00dc600853f007e083412782dd00020b4400687bd0f360acc3b8400d89861eec3cc82b30edd00162d18567000a1234001875d0b4a168c2b38005091a329403a85a1003e0a7400d8811051e0642002c0270b4a168c67780750b4200141f683f509060d5400682d9001d003614e828f0039001601385a50b4633bc2b380750b4200146bd803100ce0a742448811033a0fcc0c84005828600dc013800d0bda159c2d285a10b4608a4208829d091215cc002806f1022015c0ce83f3009900160338c030009019e2b383ed06a61222013c0271af616942d18cef0ace) (q (ReplayFast.packedGroup 5 0xc01c8015003a0b74023886b004a1e7a003c005053a0a4400780030072002c00a85b50bba163400e82dd008e001c3ab8b2708d61ddc10b82f3001a39ac02c84551945003e39d800b0022003c00f876109620a4401c87090e422e3c39386e700260edc73885e680271634001800b002e008c3ab401180721cec2898003001600b401c400d80720bcc0058015041e00c4399868d0c26183c02c8ba30e75002e00580090072005400080350005002e01c8015001a092c2cb800a801f00143a5400d801a000a002c003007207243ab846905b207243ab8039002a0004014800f0011000e3a78005000600e400a8029001211a4007c0110ea9001600287568007004c00c800305da00e400781af0ea9003e007873b0072005400082e30e950066007873b0072005400082e3002600e400a804f00060bb463f8273007e1cb40fd8613062a0a4401940138ec200e4007873b002a0004171803900421d2a002c0390032001401087608017004c3aa4005803200e40028505043200540158c150206002a002c0190072114c00280090043086400a82f102910066007873b0042114c00c82a50072005402b8005005e1d2c17182ff001100be010800f0e76015402f40218e9600e400a800f0e760b8c01b4019854a0be40018117004200e43b180190f060574009877a80330a9400c40218e9a00e400a881f001e1cec171801b80120002007c03d0ace00e40e78021001e006c3a98c7f005d008601e8567004100f601c803d050a0024010403d807200f43a9822b0ec100f63b0804300721c243908ba9171e005417884e50dde040c754875719a200f2021c0390e121c845d48043039e1f2401782f10ea61bbc08180130f661a5c75487ba808700e42b08760805f00e439d81bd0e121ca43908513045600bc3e484af00120012017c567000a09643ad401f80721cec5d187270dce0a4400f802f1ce21eca017c039009e004c3e4401f852200e439d8ba30e422ea411b858f018e007c01780290012133c0af402980ba00e200fc02900721cec5d1858f0522031c3908b8f0a26008c3ab80430ea6007c0c0803d1821010e01c802d0b260602014c58f00721cec5d18721171e144c0148753005a008c3ab85930ec100a602585c300721cec5d1858f0522031c22284c10e5a184c11b801500b60104030829d091604f418e81fb007601440268053008600a468680650f2d018601c873b17461cb4309822d008200e400a8061027a0c5c18e82ed03f601340298d7b057d018601c849100bb004c004400d8a8a003201bc545006d00b6016875c8047008c3ae400f801e1d72002c0050eb9016e1f5875c80b3) (ReplayFast.packedGroup 2 0x50e96002c0078045000600e400a8007045a335417682910002012c02080091cd60c540fd803a801300e400a800f00060b7400d4001800e00340078003003a00e400a82dd0eae00043a9804900110036001822d043a003a003c00f000600e400a8027000e0a44002829d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19516 : (runProg 6 (evenMask 217) (s19516,get4 s19516 0) p19516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h64 h78 h79 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4053 u15 15) u23 23) u79 79) u87 87)
  have u66 := (R (R (R (R Z4054 u15 15) u23 23) u79 79) u87 87)
  have u3 := (R (R (R (R Z4055 u15 15) u23 23) u79 79) u87 87)
  have u67 := (R (R (R (R Z4056 u15 15) u23 23) u79 79) u87 87)
  have u42 := (R (R (R (R (R Z4927 u15 15) u23 23) u79 79) u87 87) u106 106)
  have u60 := (R (R (R (R (R Z4934 u15 15) u23 23) u79 79) u87 87) u124 124)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s19516 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5127,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1200 32),Z6549,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u57 (R u42 Z2091 42) 57),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z351 4),Z5316,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,(R Z6981 u64 64),Z1389,Z1389⟩,(R u112 Z2497 112),Z3550⟩,⟨⟨(R u68 Z592 68),Z5731,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z7639 u110 110),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u117 Z2751 117),Z3826⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z6114,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u53 Z1891 53),(R (R Z7839 u64 64) u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2945 121),(R (R Z4961 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5168,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1253 57),Z6630,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R u42 Z2159 42) u58 58),Z3359⟩,⟨⟨(R u1 Z396 1),Z5389,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1445 u96 96) u124 124),Z7122,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u121 (R u117 Z2550 117) 121),Z3614⟩,⟨⟨(R u78 Z681 78),Z5813,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),(R (R Z7682 u110 110) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2785 117),Z3873⟩,⟨⟨(R u52 (R u4 Z980 4) 52),Z6253,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,Z1945,(R u121 Z3036 121),(R (R Z5003 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5217 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z6726,Z1300,Z1300⟩,(R Z2240 u111 111),Z3424⟩,⟨⟨(R u78 Z478 78),Z5521,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1500,(R Z7264 u64 64),Z1500,Z1500⟩,(R u60 (R u52 Z2668 52) 60),Z3684⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5871,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1787 u3 3),(R Z7719 u110 110),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2844 117),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u53 Z1043 53),Z6370,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1995,(R u121 (R u117 Z3148 117) 121),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5277 u23 23) u87 87),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1341,(R Z6845 u111 111),Z1341,Z1341⟩,(R (R Z2344 u110 110) u111 111),Z3488⟩,⟨⟨(R u4 Z554 4),Z5586,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1536 78),(R Z7452 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2726 53),Z3750⟩,⟨⟨(R Z888 u2 2),(R Z6018 u111 111),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1833 4),(R Z7759 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),(R (R (R (R Z4936 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1105,Z6493,Z1105,Z1105⟩,(R Z2052 u48 48),(R Z3232 u64 64),(R (R Z5071 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5133,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1224,(R Z6557 u111 111),Z1224,Z1224⟩,(R u121 Z2121 121),Z3321⟩,⟨⟨(R u68 Z365 68),Z5329,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1395 32),(R Z6991 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u112 (R (R Z2501 u110 110) u111 111) 112),Z3566⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5745,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),(R Z7649 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2757 53),Z3833⟩,⟨⟨Z945,Z6130,Z945,Z945⟩,(R u117 Z1907 117),(R (R Z2998 u106 106) u124 124),(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5192,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R Z6658 u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2196,Z3376⟩,⟨⟨(R u65 Z415 65),Z5396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1455,(R Z7136 u64 64),Z1455,Z1455⟩,(R Z2607 u116 116),Z3632⟩,⟨⟨(R u78 Z689 78),Z5826,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z7694 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2789 117),Z3877⟩,⟨⟨(R u4 Z987 4),(R Z6278 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1962,(R u121 Z3040 121),(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5226 u23 23) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u58 58),(R Z6761 u111 111),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u60 (R u42 Z2256 42) 60),Z3430⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5528,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1505,(R Z7339 u110 110),Z1505,Z1505⟩,(R u52 Z2678 52),Z3692⟩,⟨⟨(R u1 Z817 1),Z5962,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u3 3),(R Z7726 u64 64),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u52 Z2878 52),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),Z6418,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2010,(R (R Z3180 u58 58) u64 64),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),(R (R Z5290 u23 23) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨Z1349,Z6864,Z1349,Z1349⟩,(R u42 Z2354 42),Z3495⟩,⟨⟨(R u4 Z561 4),Z5682,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1546 78),(R (R Z7483 u110 110) u111 111),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2732 53),Z3757⟩,⟨⟨Z897,Z6050,Z897,Z897⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z7767 u64 64) u111 111),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,(R u121 Z2930 121),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨Z1117,(R Z6517 u110 110),Z1117,Z1117⟩,(R u112 Z2058 112),Z3244,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5143,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6570,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u121 Z2128 121),Z3337⟩,⟨⟨(R u68 Z372 68),Z5352,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z7022,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u112 (R Z2505 u111 111) 112),Z3575⟩,⟨⟨(R u78 Z631 78),Z5792,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1620 32),Z7661,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2761 53),Z3841⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z6154 u110 110),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u117 Z1914 117),(R u60 (R u57 Z3002 57) 60),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5200 u23 23) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1277 121),(R Z6678 u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2213,Z3384⟩,⟨⟨(R u65 Z428 65),Z5417,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z7201 u64 64),Z1472,Z1472⟩,Z2613,Z3641⟩,⟨⟨(R u78 Z699 78),Z5833,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1735 u2 2),Z7706,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u53 Z2809 53),Z3881⟩,⟨⟨(R u68 Z1002 68),Z6322,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z1974 u110 110),(R u60 (R u52 Z3072 52) 60),(R (R Z5023 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5234 u23 23) u87 87),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1325,Z6812,Z1325,Z1325⟩,(R (R Z2292 u106 106) u124 124),Z3446⟩,⟨⟨Z535,Z5541,Z535,Z535⟩,⟨(R u32 Z1513 32),(R (R Z7394 u64 64) u110 110),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u60 (R u52 Z2683 52) 60),Z3713⟩,⟨⟨(R u65 Z845 65),Z5978,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u67 67),(R Z7737 u110 110),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2905,(R (R (R (R Z4925 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1082,Z6453,Z1082,Z1082⟩,Z2026,Z3199,(R (R Z5058 u23 23) u87 87)⟩⟩,⟨⟨⟨Z334,(R (R Z5302 u23 23) u87 87),Z334,Z334⟩,⟨Z1364,(R Z6873 u64 64),Z1364,Z1364⟩,Z2412,Z3503⟩,⟨⟨(R u68 Z574 68),Z5697,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1557 32),(R Z7530 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2738 117),Z3780⟩,⟨⟨Z908,Z6070,Z908,Z908⟩,⟨(R u68 Z1857 68),(R Z7807 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2936 121),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨Z1123,(R Z6530 u64 64),Z1123,Z1123⟩,(R u112 Z2070 112),Z3259,Z5084⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5163,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u57 Z1242 57),Z6610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u42 Z2149 42),Z3352⟩,⟨⟨(R u68 Z379 68),Z5367,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1423,(R (R Z7033 u64 64) u110 110),Z1423,Z1423⟩,(R u57 (R u53 Z2524 53) 57),Z3594⟩,⟨⟨(R u78 Z635 78),Z5803,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7672 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u117 Z2781 117),Z3860⟩,⟨⟨Z970,Z6202,Z970,Z970⟩,Z1935,(R u57 Z3012 57),(R (R Z4997 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5208 u23 23) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1291,(R (R Z6698 u64 64) u110 110),Z1291,Z1291⟩,Z2230,Z3415⟩,⟨⟨(R u42 Z456 42),Z5463,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1496,Z7243,Z1496,Z1496⟩,(R Z2661 u116 116),Z3649⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5859,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7713,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2833 117),Z3886⟩,⟨⟨(R u68 Z1013 68),(R Z6346 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1982,(R u57 (R u53 Z3122 53) 57),(R (R Z5030 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5256 u23 23) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1336,Z6833,Z1336,Z1336⟩,Z2310,Z3472⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5565,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u78 Z1532 78),(R Z7433 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2722 53),Z3737⟩,⟨⟨Z879,Z6002,Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z7745 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2909,(R (R (R (R Z4931 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1093,Z6474,Z1093,Z1093⟩,Z2030,(R Z3208 u110 110),(R (R Z5065 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5308 u23 23) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1373,Z6895,Z1373,Z1373⟩,(R Z2422 u48 48),Z3521⟩,⟨⟨(R u68 Z586 68),Z5707,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7604 u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u117 Z2744 117),Z3800⟩,⟨⟨(R Z915 u66 66),(R Z6086 u110 110),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u53 Z1874 53),(R Z7822 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2941 121),(R (R Z4955 u15 15) u79 79)⟩,⟨⟨Z1128,Z6538,Z1128,Z1128⟩,Z2079,Z3292,Z5103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5129,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1202 32),Z6550,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u57 (R u42 Z2093 42) 57),Z3317⟩,⟨⟨(R u4 Z352 4),Z5319,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1391,Z6985,Z1391,Z1391⟩,(R u112 Z2498 112),Z3553⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,⟨(R u32 Z1608 32),(R Z7640 u111 111),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u117 Z2752 117),Z3827⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6122,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u117 Z1900 117),(R (R Z7841 u64 64) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2977 121),(R (R Z4965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5170,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1256,(R Z6638 u110 110),Z1256,Z1256⟩,(R (R u42 Z2161 42) u58 58),Z3372⟩,⟨⟨(R u1 Z398 1),Z5391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7129,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u121 (R u117 Z2551 117) 121),Z3615⟩,⟨⟨(R u78 Z683 78),Z5816,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),(R (R Z7684 u64 64) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2786 117),Z3874⟩,⟨⟨(R u4 Z982 4),Z6262,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1948,(R u121 Z3037 121),(R (R Z5004 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5218 u23 23) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z6728 u111 111),Z1302,Z1302⟩,(R Z2241 u111 111),Z3425⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5524,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u32 Z1501 32),(R Z7275 u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u60 (R u52 Z2671 52) 60),Z3689⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5914,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1788 u3 3),(R Z7720 u111 111),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u117 Z2846 117),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R Z1044 u23 23),(R Z6386 u110 110),(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z2000,(R u121 (R u117 Z3149 117) 121),(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,(R (R Z5283 u23 23) u87 87),Z281,Z281⟩,⟨Z1346,(R Z6847 u64 64),Z1346,Z1346⟩,(R (R Z2345 u110 110) u111 111),Z3489⟩,⟨⟨(R u4 Z555 4),Z5658,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1543 78),(R Z7457 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2728 53),Z3753⟩,⟨⟨Z892,Z6030,Z892,Z892⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z7762 u64 64),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,(R u57 Z2922 57),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨Z1113,Z6494,Z1113,Z1113⟩,Z2053,(R Z3233 u64 64),(R (R Z5072 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5134,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z6565 u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u121 Z2123 121),Z3323⟩,⟨⟨(R u68 Z366 68),Z5334,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1396,(R Z7000 u64 64),Z1396,Z1396⟩,(R u112 (R (R Z2502 u110 110) u111 111) 112),Z3568⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5746,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),(R Z7651 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2758 53),Z3835⟩,⟨⟨Z952,Z6138,Z952,Z952⟩,(R u117 Z1909 117),Z2999,(R (R Z4971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5193 u23 23) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),(R Z6662 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2198,Z3378⟩,⟨⟨(R u65 Z418 65),Z5404,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z7158,Z1469,Z1469⟩,(R Z2608 u116 116),Z3633⟩,⟨⟨(R u78 Z690 78),Z5828,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,(R Z7696 u64 64),Z1712,Z1712⟩,Z2806,Z3878⟩,⟨⟨(R u52 (R u4 Z989 4) 52),Z6309,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,Z1963,(R u121 Z3041 121),(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,(R (R Z5227 u23 23) u87 87),Z225,Z225⟩,⟨(R Z1312 u58 58),Z6781,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u60 (R u42 Z2258 42) 60),Z3441⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5531,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1507,(R Z7342 u64 64),Z1507,Z1507⟩,(R u52 Z2679 52),Z3696⟩,⟨⟨(R u1 Z828 1),Z5966,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R (R Z7727 u110 110) u111 111),Z1805,Z1805⟩,(R Z2883 u64 64),(R (R (R (R Z4921 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u117 Z1067 117),(R Z6434 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2013,(R (R Z3181 u58 58) u64 64),(R (R Z5052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z5291 u23 23) u87 87),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1358,Z6869,Z1358,Z1358⟩,Z2356,Z3498⟩,⟨⟨(R u4 Z563 4),Z5686,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1548 u96 96),(R Z7509 u111 111),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2735 53),Z3763⟩,⟨⟨Z899,Z6054,Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z7781 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2932 121),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z1118,(R Z6518 u110 110),Z1118,Z1118⟩,Z2059,Z3246,Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5144,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u96 96),(R Z6585 u110 110),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u42 Z2137 42),Z3339⟩,⟨⟨(R u68 Z373 68),Z5357,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z7024 u111 111),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u112 (R Z2506 u110 110) 112),Z3589⟩,⟨⟨(R u78 Z632 78),Z5794,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1623 32),Z7662,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2762 53),Z3854⟩,⟨⟨(R Z967 u67 67),(R Z6166 u64 64),(R Z967 u67 67),(R Z967 u67 67)⟩,(R u117 Z1917 117),(R u60 (R u57 Z3003 57) 60),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5202 u23 23) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R Z6686 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2219,Z3385⟩,⟨⟨Z436,Z5443,Z436,Z436⟩,⟨Z1473,(R Z7226 u64 64),Z1473,Z1473⟩,(R u52 Z2622 52),Z3642⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5837,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,(R Z7708 u110 110),Z1744,Z1744⟩,(R u53 Z2817 53),Z3882⟩,⟨⟨(R u68 Z1004 68),Z6326,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z1975 u110 110),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5249 u23 23) u87 87),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1326,(R Z6826 u111 111),Z1326,Z1326⟩,Z2295,Z3469⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5554,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u32 Z1515 32),(R Z7422 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u60 (R u52 Z2684 52) 60),Z3719⟩,⟨⟨(R u65 Z849 65),Z5982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u67 67),(R Z7740 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z2906 u116 116),(R (R (R (R Z4926 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1087,Z6462,Z1087,Z1087⟩,(R Z2027 u111 111),(R Z3205 u110 110),(R (R Z5059 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5303 u23 23) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1366,(R Z6875 u111 111),Z1366,Z1366⟩,Z2413,Z3505⟩,⟨⟨(R u68 Z577 68),Z5698,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1560 32),Z7567,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2740 117),Z3782⟩,⟨⟨(R Z911 u66 66),Z6074,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1859 68),(R (R Z7814 u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2937 121),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z1124,(R Z6531 u64 64),Z1124,Z1124⟩,(R u112 Z2071 112),(R Z3260 u111 111),Z5086⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5164,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1248 57),(R Z6614 u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u42 Z2151 42),Z3353⟩,⟨⟨Z387,Z5369,Z387,Z387⟩,⟨(R Z1441 u96 96),(R (R Z7035 u64 64) u111 111),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3595⟩,⟨⟨(R Z651 u79 79),Z5805,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z7677 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u117 Z2782 117),Z3861⟩,⟨⟨(R u4 Z973 4),(R Z6218 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1937,(R u57 Z3013 57),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5210 u23 23) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1294,Z6716,Z1294,Z1294⟩,(R Z2236 u111 111),Z3417⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z5476,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1497,(R Z7245 u111 111),Z1497,Z1497⟩,(R Z2663 u116 116),Z3651⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5862,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7715 u111 111),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2834 117),(R (R (R (R Z4904 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1023,Z6358,Z1023,Z1023⟩,Z1984,(R u57 (R u53 Z3123 53) 57),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5257 u23 23) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1337,Z6834,Z1337,Z1337⟩,Z2316,Z3475⟩,⟨⟨Z546,Z5573,Z546,Z546⟩,⟨Z1533,(R Z7441 u111 111),Z1533,Z1533⟩,(R u53 Z2723 53),Z3738⟩,⟨⟨Z882,Z6006,Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z7747 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2910 u116 116),(R (R (R (R Z4932 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1098,(R Z6478 u110 110),Z1098,Z1098⟩,Z2033,(R Z3209 u110 110),(R (R Z5067 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5309 u23 23) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,(R Z6914 u111 111),Z1375,Z1375⟩,(R (R Z2423 u15 15) u48 48),Z3527⟩,⟨⟨(R u68 Z587 68),Z5723,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z7624 u111 111),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u117 Z2745 117),Z3801⟩,⟨⟨(R Z916 u66 66),(R Z6090 u111 111),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u53 Z1879 53),(R (R Z7829 u64 64) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2942 121),(R (R Z4957 u15 15) u79 79)⟩,⟨⟨Z1182,Z6541,Z1182,Z1182⟩,Z2083,(R u112 Z3293 112),Z5106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5130,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1205 u23 23),(R Z6553 u110 110),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R u57 Z2095 57),Z3318⟩,⟨⟨(R u4 Z353 4),Z5326,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1393,Z6986,Z1393,Z1393⟩,(R u112 Z2499 112),Z3560⟩,⟨⟨Z618,Z5739,Z618,Z618⟩,⟨(R u32 Z1609 32),(R Z7642 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2755 53),Z3829⟩,⟨⟨(R Z941 u3 3),Z6126,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u117 Z1903 117),(R (R Z7845 u64 64) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2979 121),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5171,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1265 121),(R Z6642 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2189,Z3373⟩,⟨⟨(R u1 Z401 1),Z5393,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1447,Z7132,Z1447,Z1447⟩,(R u52 Z2576 52),Z3619⟩,⟨⟨(R u78 Z684 78),Z5823,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),(R (R Z7686 u64 64) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2787 117),Z3875⟩,⟨⟨(R u4 Z984 4),Z6266,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1949,(R u121 Z3038 121),(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5223 u23 23) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,Z6737,Z1305,Z1305⟩,Z2242,Z3427⟩,⟨⟨Z493,Z5526,Z493,Z493⟩,⟨(R u32 Z1502 32),(R Z7280 u111 111),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u52 Z2672 52),Z3690⟩,⟨⟨Z811,Z5954,Z811,Z811⟩,⟨(R Z1789 u3 3),(R Z7722 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2859,(R (R Z4917 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),(R Z6398 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2004,Z3158,(R (R Z5046 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),(R (R Z5286 u23 23) u87 87),(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨Z1347,(R Z6862 u64 64),Z1347,Z1347⟩,(R Z2346 u110 110),Z3491⟩,⟨⟨(R u4 Z557 4),Z5676,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1544,(R Z7460 u64 64),Z1544,Z1544⟩,(R u53 Z2729 53),Z3754⟩,⟨⟨Z894,Z6034,Z894,Z894⟩,⟨(R u4 Z1836 4),(R (R Z7763 u110 110) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2927 57),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z1114,Z6497,Z1114,Z1114⟩,(R Z2055 u48 48),(R Z3234 u64 64),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5137,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z6567 u64 64),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u121 Z2125 121),Z3325⟩,⟨⟨(R u68 Z367 68),Z5338,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u60 Z1398 60),Z7017,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3570⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5748,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1617 32),(R Z7656 u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2759 53),Z3837⟩,⟨⟨Z958,Z6146,Z958,Z958⟩,(R u117 Z1911 117),(R u60 (R u57 Z3000 57) 60),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5194 u23 23) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),(R Z6670 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2202,Z3380⟩,⟨⟨(R u65 Z424 65),Z5407,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z7162 u64 64),Z1470,Z1470⟩,(R Z2609 u116 116),Z3635⟩,⟨⟨(R u78 Z692 78),Z5830,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u42 Z1720 42),(R Z7701 u110 110),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u53 Z2807 53),Z3879⟩,⟨⟨(R u52 (R u4 Z990 4) 52),Z6310,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,(R Z1971 u110 110),(R u60 (R u52 Z3060 52) 60),(R (R Z5011 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,(R (R Z5229 u23 23) u87 87),Z228,Z228⟩,⟨(R Z1313 u58 58),(R Z6803 u111 111),(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R u112 Z2273 112),Z3443⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5534,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1509,(R Z7352 u64 64),Z1509,Z1509⟩,(R u60 (R u52 Z2680 52) 60),Z3707⟩,⟨⟨Z833,Z5970,Z833,Z833⟩,⟨Z1808,(R (R Z7729 u64 64) u110 110),Z1808,Z1808⟩,Z2893,(R (R (R (R Z4922 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u117 Z1069 117),(R Z6446 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2024 u111 111),(R Z3182 u64 64),(R (R Z5056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),(R (R Z5298 u23 23) u87 87),(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1359,(R Z6870 u110 110),Z1359,Z1359⟩,(R u42 Z2365 42),Z3500⟩,⟨⟨(R u4 Z564 4),Z5693,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R Z7511 u64 64),Z1553,Z1553⟩,(R u53 Z2736 53),Z3775⟩,⟨⟨Z901,Z6058,Z901,Z901⟩,⟨(R u68 Z1851 68),(R Z7790 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2933 121),(R (R Z4946 u15 15) u79 79)⟩,⟨⟨Z1119,(R Z6519 u110 110),Z1119,Z1119⟩,(R u112 Z2064 112),Z3255,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5159,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z6602,Z1235,Z1235⟩,(R u42 Z2140 42),Z3341⟩,⟨⟨(R u68 Z377 68),Z5359,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z7026 u64 64),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R u57 (R u53 Z2512 53) 57),Z3591⟩,⟨⟨(R u78 Z633 78),Z5795,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7664 u111 111),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2763 53),Z3858⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6186,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z1924,(R u57 Z3010 57),(R (R Z4994 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5203 u23 23) u87 87),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u121 Z1280 121),(R (R Z6690 u110 110) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2224,Z3386⟩,⟨⟨Z440,Z5445,Z440,Z440⟩,⟨Z1476,(R Z7237 u64 64),Z1476,Z1476⟩,(R u52 Z2623 52),Z3645⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5855,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7711 u64 64),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2818 53),Z3883⟩,⟨⟨(R u68 Z1008 68),Z6330,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z1976 u110 110),(R u57 (R u53 Z3110 53) 57),(R (R Z5027 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5250 u23 23) u87 87),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1328,(R Z6828 u64 64),Z1328,Z1328⟩,Z2296,Z3470⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5558,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1518,(R Z7430 u110 110),Z1518,Z1518⟩,(R u52 Z2689 52),Z3733⟩,⟨⟨Z859,Z5989,Z859,Z859⟩,⟨(R Z1816 u67 67),Z7743,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R Z2907 u116 116),(R (R (R (R Z4928 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1088,Z6466,Z1088,Z1088⟩,(R Z2028 u111 111),Z3206,(R (R Z5062 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5305 u23 23) u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1370,(R (R Z6878 u110 110) u111 111),Z1370,Z1370⟩,Z2415,Z3506⟩,⟨⟨(R u68 Z580 68),Z5701,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,(R Z7587 u64 64),Z1566,Z1566⟩,(R u117 Z2741 117),Z3783⟩,⟨⟨(R Z913 u66 66),Z6078,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1862 68),(R (R Z7816 u64 64) u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2938 121),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨Z1126,Z6533,Z1126,Z1126⟩,(R u112 Z2073 112),(R Z3261 u111 111),Z5087⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5166,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1250 57),(R Z6618 u111 111),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u42 Z2154 42),Z3355⟩,⟨⟨(R u1 Z389 1),Z5371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7079 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u121 (R u117 Z2538 117) 121),Z3596⟩,⟨⟨(R u78 Z679 78),Z5807,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z7679 u111 111),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u117 Z2783 117),Z3866⟩,⟨⟨(R u4 Z976 4),Z6234,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1939,(R u57 Z3014 57),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5214 u23 23) u87 87),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1296,Z6719,Z1296,Z1296⟩,(R Z2237 u111 111),Z3418⟩,⟨⟨(R u78 Z467 78),Z5494,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1498,(R Z7247 u64 64),Z1498,Z1498⟩,Z2665,Z3675⟩,⟨⟨Z758,Z5864,Z758,Z758⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z7717 u64 64),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2835 117),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),Z6361,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1985,(R u121 (R u117 Z3136 117) 121),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5263 u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1338,(R Z6835 u110 110),Z1338,Z1338⟩,Z2320,Z3477⟩,⟨⟨(R u4 Z548 4),Z5576,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1534 78),(R Z7443 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2724 53),Z3739⟩,⟨⟨(R Z885 u2 2),Z6010,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z7753 u64 64),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,(R Z2911 u116 116),(R (R (R (R Z4933 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1100,(R Z6482 u111 111),Z1100,Z1100⟩,Z2040,Z3211,(R (R Z5068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5312 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,Z6934,Z1377,Z1377⟩,(R (R Z2424 u15 15) u48 48),Z3530⟩,⟨⟨(R u68 Z589 68),Z5728,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z7627 u110 110) u111 111),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2747 117),Z3806⟩,⟨⟨Z917,(R Z6098 u64 64),Z917,Z917⟩,⟨(R u53 Z1885 53),(R (R Z7831 u64 64) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2943 121),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨(R u32 Z1197 32),Z6542,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u57 (R u42 Z2086 42) 57),(R u112 Z3298 112),Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5132,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1221,(R Z6554 u110 110),Z1221,Z1221⟩,(R u57 Z2102 57),Z3319⟩,⟨⟨(R u68 Z361 68),Z5328,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,(R Z6989 u111 111),Z1394,Z1394⟩,(R u112 Z2500 112),Z3563⟩,⟨⟨Z619,Z5741,Z619,Z619⟩,⟨(R u32 Z1611 32),(R Z7648 u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2756 53),Z3830⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z6129,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u117 Z1905 117),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2981 121),(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5183,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u121 Z1268 121),Z6654,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2194,Z3375⟩,⟨⟨(R u1 Z404 1),Z5395,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1452,(R Z7133 u110 110),Z1452,Z1452⟩,(R Z2585 u58 58),Z3620⟩,⟨⟨(R u78 Z686 78),Z5824,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1694 65),(R Z7693 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2788 117),Z3876⟩,⟨⟨(R u52 (R u4 Z986 4) 52),Z6274,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,Z1951,(R u121 Z3039 121),(R (R Z5007 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5224 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1310 u58 58),Z6743,(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u60 (R u42 Z2245 42) 60),Z3428⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5527,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u32 Z1504 32),(R Z7282 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u60 (R u52 Z2677 52) 60),Z3691⟩,⟨⟨(R u1 Z814 1),Z5958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u3 3),(R Z7724 u111 111),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u52 Z2866 52),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),Z6409,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2007,(R (R Z3179 u58 58) u64 64),(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z5287 u23 23) u87 87),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1348,Z6863,Z1348,Z1348⟩,(R u42 Z2353 42),Z3493⟩,⟨⟨(R u4 Z560 4),Z5681,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1545 78),(R Z7480 u111 111),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2731 53),Z3756⟩,⟨⟨Z895,Z6046,Z895,Z895⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z7765 u64 64) u110 110),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,(R (R u57 Z2929 57) u58 58),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨Z1116,Z6502,Z1116,Z1116⟩,(R Z2056 u48 48),(R Z3235 u64 64),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z6568 u64 64),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u121 Z2126 121),Z3331⟩,⟨⟨(R u68 Z371 68),Z5339,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z7021 u64 64),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u112 (R (R Z2504 u110 110) u111 111) 112),Z3574⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5749,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),(R Z7659 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2760 53),Z3840⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6150,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u117 Z1913 117),(R u60 (R u57 Z3001 57) 60),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5199 u23 23) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),(R Z6674 u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2207,Z3382⟩,⟨⟨(R u65 Z427 65),Z5414,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R (R Z7169 u64 64) u110 110),Z1471,Z1471⟩,Z2611,Z3639⟩,⟨⟨(R u78 Z695 78),Z5831,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u42 Z1729 42),(R Z7704 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2808 53),Z3880⟩,⟨⟨(R u68 Z999 68),Z6318,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z1972 u110 110),(R u60 (R u52 Z3061 52) 60),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨Z244,(R (R Z5230 u23 23) u87 87),Z244,Z244⟩,⟨Z1317,(R Z6805 u64 64),Z1317,Z1317⟩,(R u112 Z2275 112),Z3445⟩,⟨⟨Z529,Z5536,Z529,Z529⟩,⟨(R u32 Z1511 32),(R Z7361 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u60 (R u52 Z2681 52) 60),Z3710⟩,⟨⟨(R u65 Z840 65),Z5974,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u67 67),(R (R Z7731 u64 64) u111 111),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2899,(R (R (R (R Z4923 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1076,Z6449,Z1076,Z1076⟩,(R Z2025 u111 111),(R Z3183 u58 58),(R (R Z5057 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),(R (R Z5301 u23 23) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,⟨Z1363,(R Z6871 u111 111),Z1363,Z1363⟩,(R (R Z2372 u14 14) u48 48),Z3501⟩,⟨⟨(R u4 Z566 4),Z5694,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),(R Z7528 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2737 117),Z3778⟩,⟨⟨Z905,Z6061,Z905,Z905⟩,⟨(R u68 Z1853 68),(R (R Z7791 u110 110) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2934 121),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨Z1122,(R Z6529 u64 64),Z1122,Z1122⟩,(R u112 Z2067 112),(R Z3258 u111 111),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5161,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z6606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u42 Z2147 42),Z3351⟩,⟨⟨(R u68 Z378 68),Z5362,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1422,(R Z7028 u111 111),Z1422,Z1422⟩,(R u57 (R u53 Z2518 53) 57),Z3593⟩,⟨⟨(R u78 Z634 78),Z5802,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7666 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u117 Z2780 117),Z3859⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6193,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z1928,(R u57 Z3011 57),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,(R (R Z5206 u23 23) u87 87),Z175,Z175⟩,⟨Z1288,(R (R Z6697 u64 64) u110 110),Z1288,Z1288⟩,Z2225,Z3413⟩,⟨⟨(R u42 Z450 42),Z5462,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1495,Z7241,Z1495,Z1495⟩,(R Z2660 u116 116),Z3647⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5858,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1761 u66 66),Z7712,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2820 53),Z3884⟩,⟨⟨(R u68 Z1010 68),(R Z6334 u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1977,(R u57 (R u53 Z3116 53) 57),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5252 u23 23) u87 87),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1330,Z6831,Z1330,Z1330⟩,Z2299,Z3471⟩,⟨⟨(R Z543 u67 67),Z5561,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1531,(R Z7431 u111 111),Z1531,Z1531⟩,(R u53 Z2721 53),Z3735⟩,⟨⟨Z864,Z5998,Z864,Z864⟩,⟨Z1818,(R Z7744 u110 110),Z1818,Z1818⟩,(R Z2908 u116 116),(R (R (R (R Z4929 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1090,Z6470,Z1090,Z1090⟩,(R Z2029 u111 111),(R Z3207 u110 110),(R (R Z5064 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5306 u23 23) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1372,(R (R Z6880 u64 64) u110 110),Z1372,Z1372⟩,Z2418,Z3517⟩,⟨⟨(R u68 Z581 68),Z5704,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1592,(R Z7596 u64 64),Z1592,Z1592⟩,(R u117 Z2742 117),Z3799⟩,⟨⟨(R Z914 u66 66),Z6082,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1871,Z7818,Z1871,Z1871⟩,(R u121 Z2939 121),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨Z1127,Z6537,Z1127,Z1127⟩,(R u112 Z2076 112),(R Z3263 u111 111),Z5090⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5167,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1251 57),(R Z6626 u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R u42 Z2157 42) u58 58),Z3357⟩,⟨⟨(R u1 Z392 1),Z5386,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7117 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u121 (R u117 Z2544 117) 121),Z3613⟩,⟨⟨(R u78 Z680 78),Z5812,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,(R Z7681 u64 64),Z1659,Z1659⟩,(R u117 Z2784 117),Z3868⟩,⟨⟨(R u4 Z978 4),Z6246,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1942,(R u57 Z3015 57),(R (R Z5001 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5216 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,Z6720,Z1299,Z1299⟩,(R Z2238 u111 111),Z3422⟩,⟨⟨(R u78 Z472 78),Z5501,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1499,(R Z7256 u64 64),Z1499,Z1499⟩,(R u52 Z2667 52),Z3677⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5865,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,Z7718,Z1765,Z1765⟩,(R u117 Z2843 117),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R u53 Z1041 53),Z6362,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z1986,(R u121 (R u117 Z3142 117) 121),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5266 u23 23) u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1339,(R Z6838 u64 64),Z1339,Z1339⟩,(R (R Z2342 u110 110) u111 111),Z3481⟩,⟨⟨(R u4 Z551 4),Z5583,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1535,(R Z7450 u111 111),Z1535,Z1535⟩,(R u53 Z2725 53),Z3743⟩,⟨⟨(R Z887 u2 2),(R Z6014 u110 110),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1831 4),(R Z7758 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),(R (R (R (R Z4935 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1101,(R Z6492 u64 64),Z1101,Z1101⟩,Z2046,Z3231,(R (R Z5069 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5315,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1384,(R Z6945 u64 64),Z1384,Z1384⟩,(R (R Z2425 u15 15) u48 48),Z3531⟩,⟨⟨(R u68 Z590 68),Z5730,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z7629 u64 64) u110 110),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u117 Z2748 117),Z3823⟩,⟨⟨Z926,Z6106,Z926,Z926⟩,⟨(R u53 Z1888 53),(R (R Z7837 u110 110) u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2944 121),(R (R Z4960 u15 15) u79 79)⟩,⟨⟨Z1198,Z6545,Z1198,Z1198⟩,(R u57 (R u42 Z2089 42) 57),(R u112 Z3304 112),Z5113⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19516 ok19516)
