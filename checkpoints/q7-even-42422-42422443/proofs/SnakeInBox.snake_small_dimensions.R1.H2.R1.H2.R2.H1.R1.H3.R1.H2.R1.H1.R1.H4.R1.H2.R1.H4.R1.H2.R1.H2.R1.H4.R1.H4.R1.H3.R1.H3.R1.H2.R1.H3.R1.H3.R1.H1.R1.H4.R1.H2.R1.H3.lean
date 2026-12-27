import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473789) (lf 8117423166527531106340) (lf 286725)) (node (lf 30239724216359) (lf 9060728952) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094345) (lf 1035944470044786772) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 7674512145478718750734) (lf 909355) (lf 909355))) (node (node (lf 1384581) (lf 95666572230702) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 8043591159733843034158) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1022435872199081998) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 8191291195521168441358) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 8926511158) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 98964100202548) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8191093041535610290198) (lf 3244303) (lf 3244303))) (node (node (lf 14832328853) (lf 116557293273172) (lf 14832328853) (lf 14832328853)) (node (lf 4228309039) (lf 963872580610670650) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 990906273875329104) (lf 827491) (lf 827491)) (node (lf 3375437) (lf 792723697592205344) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 126452897726469) (lf 990888681219260464) (lf 1204359)) (node (lf 3288670247) (lf 810742498980167724) (lf 3288670247) (lf 3288670247)) (node (lf 745547) (lf 117656200806486) (lf 745547) (lf 745547)) (node (lf 9224444023323630321834) (lf 8559964868217642598414) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476770955) (lf 98965106835508) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 837765195719196718) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237843) (lf 82470016122902) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800679) (lf 855765297221861396) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295441557) (lf 1035930177937129530) (lf 14295441557) (lf 14295441557)) (node (lf 65424767508519) (lf 981883683269722164) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232909905947) (lf 138000520937520) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 8191183113528157863958) (lf 3178789) (lf 3178789))) (node (node (lf 6375612431) (lf 1026940568519524359) (lf 6375612431) (lf 6375612431)) (node (lf 13624713411) (lf 963872583295090746) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 7969633027961332547596) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277145) (lf 972874282441244704) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1220741) (lf 963864887183458348) (lf 7674701319752812838968) (lf 1220741)) (node (lf 12416589993) (lf 837764096207568940) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 16845135932) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 891790796242812942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 98964972896308) (lf 5301985295) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 981880383795314734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 124804904779802) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 7969822183543728963604) (lf 2056411) (lf 2056411))) (node (node (lf 1677910037) (lf 125353251864654) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750364184) (lf 102262634922038) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6241869909) (lf 104460248924220) (lf 6241869909) (lf 6241869909)) (node (lf 3260721) (lf 8191246163922941165590) (lf 3260721) (lf 3260721))) (node (node (lf 158331889188880) (lf 1035953267547095140) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 1026937269984591950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 936825693675978764) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 882809985133166624) (lf 3408231) (lf 3408231)))) (node (node (node (lf 204805) (lf 94566456066053) (lf 8560181070686570725444) (lf 204805)) (node (lf 12550791339) (lf 963864886311043116) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226540187664) (lf 1044959917515800588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007267) (lf 7674674275065304383502) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 119852807667717) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 98964100005940) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 6644269088) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 7969687076654419230742) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667668) (lf 1026937269984591877) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998078634) (lf 117655797940278) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376054863) (lf 891817186468347966) (lf 6376054863) (lf 6376054863)) (node (lf 3195197) (lf 936833390257373210) (lf 3195197) (lf 3195197))) (node (node (lf 88255274378863047984037892) (lf 126452897874022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 8456634446) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 8117396131735627300876) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359091) (lf 1044949469739221024) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 8560118003799113007142) (lf 286727)) (node (lf 88859811084653856798556166) (lf 8043564137036567134252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 116556689178708) (lf 14564270279) (lf 14564270279)) (node (lf 1630363544824922154) (lf 675618011578810382) (lf 1630363544824922154) (lf 1630363544824922154))) (node (node (lf 1646737) (lf 95665967710215) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 810743598894448686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 124804502126612) (lf 1744981) (lf 1744981)) (node (lf 958517) (lf 8560289127390813863950) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 102263507501114) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 8412670159695316156468) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 1022439172210409508) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 8191102048734865047574) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 1026938371845161046) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819325103) (lf 102262098214970) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 1022438076188426328) (lf 1876195) (lf 1876195)) (node (lf 3359055) (lf 990882084149297184) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335435) (lf 810742494416699397) (lf 7969849220534656024624) (lf 1335435)) (node (lf 3825541157) (lf 954857684640120876) (lf 3825541157) (lf 3825541157)) (node (lf 6241787979) (lf 1035947768579670106) (lf 6241787979) (lf 6241787979)) (node (lf 8523751535) (lf 693632411967373326) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 954862086109429812) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 981880382318821422) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007239381) (lf 124804636573718) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798647) (lf 999880487445200916) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 102263641997370) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1026919679543509044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765561280206010400794) (lf 1022438073504071728) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309861) (lf 999881586957058070) (lf 3309861) (lf 3309861))) (node (node (lf 6375563287) (lf 119855693824090) (lf 6375563287) (lf 6375563287)) (node (lf 8338874188302428700867) (lf 981886981804605498) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 6493929530858903093260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391835) (lf 101159096746016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 122887) (lf 981879285827190828) (lf 8117540271112959230008) (lf 122887)) (node (lf 3154485291) (lf 981879282807193644) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 124803965255692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 999877188910317582) (lf 974965) (lf 974965))) (node (node (lf 95667176464518) (lf 98964502642693) (lf 95667176464518) (lf 95667176464518)) (node (lf 11879702701) (lf 1026916381008625710) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 84669039607834) (lf 52232775720983) (lf 52232775720983)) (node (lf 25502318652) (lf 7674701299961603538964) (lf 25502318652) (lf 25502318652))) (node (node (lf 2214797333) (lf 7516831751) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 119852807864374) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 108858295500860) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 8560226081394077073430) (lf 3359031) (lf 3359031))) (node (node (lf 3422871587) (lf 125351842578439) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 981902372551442510) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7010501415318493364236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211625) (lf 990896377800671264) (lf 3211625) (lf 3211625)))) (node (node (node (lf 335889) (lf 95666437537838) (lf 8560262135479863541828) (lf 335889)) (node (lf 1417261) (lf 981879284820557868) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1022407284896333838) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 990869989521588238) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 125353251864630) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 7896044232040197341236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 124807723647008) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 792716001010778134) (lf 3383707) (lf 3383707))) (node (node (lf 6107127819) (lf 1035944471454072916) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504365) (lf 119854284357686) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967062742) (lf 1044959920871243838) (lf 14967062742) (lf 14967062742)) (node (lf 3547567) (lf 792718200839471130) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 126452897923174) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 963886876006727764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8117423153333391573004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3252619) (lf 1044956066809085984) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 828759092486406192) (lf 548883)) (node (lf 127005338427555) (lf 6862999537914772619308) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 981902374967394390) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 675618013457858574) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 98965106638900) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 95665028251694) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 81370504724500) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547861) (lf 7969669061156398088212) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 954865384510095418) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 954862085505450036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601361141784) (lf 91266109374502) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 2214813719) (lf 117656804786262) (lf 2214813719) (lf 2214813719)) (node (lf 1564849) (lf 8043735281518988918842) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 1044959922884509788) (lf 1876069) (lf 1876069)) (node (lf 3490127) (lf 855775192826560544) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597603) (lf 94566925910060) (lf 8117450194722365145136) (lf 1597603)) (node (lf 7046897705) (lf 94565516623916) (lf 7046897705) (lf 7046897705)) (node (lf 6241689613) (lf 119855224127578) (lf 6241689613) (lf 6241689613)) (node (lf 7449927759) (lf 7674539167076483022862) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 981883683739484212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 95665967972398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771093) (lf 936831192509579286) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528440295513) (lf 8117315071340380995604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 102263507894330) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 98964100481076) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 855785090914435128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 8117423158830949711894) (lf 3326247) (lf 3326247))) (node (node (lf 4228046863) (lf 119855693889626) (lf 4228046863) (lf 4228046863)) (node (lf 6778593349) (lf 1026922978078392378) (lf 6778593349) (lf 6778593349)) (node (lf 9003074083391570215076) (lf 8117243009348296425484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 990893079265738784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 1026915282100977708) (lf 972881979022753852) (lf 1171591)) (node (lf 3154468875) (lf 8043735273822407524396) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 1022418279878557708) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 8191102044336818536462) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 102263507337270) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 95665968316462) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 1022431474957811738) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 693636808134836246) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959257) (lf 9060679758) (lf 5972959257) (lf 5972959257)) (node (lf 33539064487979) (lf 8456355894) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 118753900298300) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 8560280124589605617686) (lf 3277113) (lf 3277113))) (node (node (lf 11476983971) (lf 125352782102533) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 119854284357710) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243941) (lf 7010555458514021908492) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391851) (lf 990899676335603744) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598057) (lf 954858787440328750) (lf 8191291226307494019142) (lf 598057)) (node (lf 33538393350181) (lf 1035922480751755308) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151123) (lf 1022418280012775438) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 7969849201842958352398) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 126452897726518) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 837768494254080052) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 120952923586592) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 882787994900365334) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 116555749425159) (lf 14698111123) (lf 14698111123)) (node (lf 1423171021246464044) (lf 125352379449398) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1827033) (lf 1022438074846249028) (lf 1827033) (lf 1827033)) (node (lf 3260741) (lf 8191147086930162090010) (lf 3260741) (lf 3260741))) (node (node (lf 125905692598437) (lf 9060679792) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 8486484175180238897236) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542600) (lf 8560172032700990390284) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 7010555471708161441828) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 116557292929029) (lf 882802288551755824) (lf 1204357)) (node (lf 1035923583082487942) (lf 8043591158634331406380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 1026938371241181270) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 7674521152677973508110) (lf 1958059) (lf 1958059))) (node (node (lf 2885787659) (lf 837768495797583924) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 7822257252446690033710) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1022435872601735188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 738671705165398036) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645284720644) (lf 963872583899070522) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 963869284760207412) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368585) (lf 1022431475763118118) (lf 14564368585) (lf 14564368585)) (node (lf 3178785) (lf 8560081966206000955414) (lf 3178785) (lf 3178785))) (node (node (lf 2214780943) (lf 117656670683222) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 954865383637680186) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 6789041407241773760524) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408215) (lf 828759092217905184) (lf 3408215) (lf 3408215)))) (node (node (node (lf 172037) (lf 837764092583575559) (lf 855785088431390776) (lf 172037)) (node (lf 15637749927) (lf 7896044227642150830124) (lf 15637749927) (lf 15637749927)) (node (lf 1495245658788495372) (lf 125352782200932) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7449731119) (lf 828740400520101902) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 954858786567913518) (lf 62125695688745) (lf 62125695688745)) (node (lf 8117540287063797563540) (lf 1022438071759241238) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496543863466164312) (lf 7231916391796985692180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963853893275631750) (lf 117656670355534) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136281) (lf 954865381221548086) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 1022435875017654328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359023) (lf 8117450180428713984022) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613844508694) (lf 119855693938778) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 117111478853827) (lf 102262635364410) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 792710503452639244) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 114354578489376) (lf 3424613) (lf 3424613)))) (node (node (node (lf 139271) (lf 94565516541959) (lf 8191291221909447508030) (lf 139271)) (node (lf 11745468587) (lf 954857687056285740) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 1022424876948422668) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 7969786151448175050766) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 116557158711350) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 963869282075590708) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 124805710135328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884494345342271550) (lf 7010456384819777716246) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14563877015) (lf 963886877416013908) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455803985946) (lf 116555749425206) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 69825364451407) (lf 122052435230780) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 84666422132762) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 126451354222597) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 125351842578510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 828739301277106188) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408241) (lf 1044943972181000224) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384583) (lf 981880385338818606) (lf 8191345269503022563398) (lf 1384583)) (node (lf 11068316686594672508964) (lf 810743594062610478) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14698586323) (lf 1022421578547707918) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 7674728318260832927758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 9060614198) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 963869282075787316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 1022413883442593828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 990874387567869974) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 116556286296071) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8053981238) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810641) (lf 1022438074980466758) (lf 1810641) (lf 1810641)) (node (lf 3211591) (lf 8191210137324945391642) (lf 3211591) (lf 3211591))) (node (node (lf 8412526037914533249156) (lf 9060728944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 8486529211176512684116) (lf 5436416069) (lf 5436416069)) (node (lf 128108541313192) (lf 5534689832924518449166) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375485) (lf 8560118002699601379364) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 6789194543922755797030) (lf 548869)) (node (lf 30239724199971) (lf 6641611587432091074604) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047159881) (lf 1035944470581657684) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 8117234003248553295886) (lf 811083) (lf 811083))) (node (node (lf 1646725) (lf 95666438078510) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 8412526041208705155118) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 990869989991612430) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8117540248023215046670) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161191059) (lf 8456159239) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 98964502855732) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1022425978070679588) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 6494001593950499291158) (lf 3178773) (lf 3178773))) (node (node (lf 14832328845) (lf 981902375437156438) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672815) (lf 981886979388588090) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 1022438075651555408) (lf 843875) (lf 843875)) (node (lf 3440973) (lf 828752495148040224) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 9060679685) (lf 999895880608219184) (lf 1335431)) (node (lf 3825541159) (lf 810742499382820908) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 117656200872022) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 693632410088325134) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 954862082686615557) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 837765196256067630) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 124804636344342) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 936830091722489876) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136316053) (lf 102262098051077) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 8486529193584326639668) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 1022421580829409328) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195173) (lf 8560117995003019984918) (lf 3195173) (lf 3195173))) (node (node (lf 6375858209) (lf 1035947767908483077) (lf 6375858209) (lf 6375858209)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 8190993956846249820172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293529) (lf 990888681219162144) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1351813) (lf 981879282806915077) (lf 7674728341350577111096) (lf 1351813)) (node (lf 15637815465) (lf 837764096744439852) (lf 15637815465) (lf 15637815465)) (node (lf 61029271347279) (lf 1022395190134030348) (lf 61029271347279) (lf 61029271347279)) (node (lf 1657386792662138960) (lf 936826793187606542) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81605370723237347941498886) (lf 98965107114036) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 981880384332185646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1022407285701640218) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 8117396136133673811988) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 126450682937349) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 102263037575222) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6241869909) (lf 124807320944700) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 7969930271034297679894) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 116555749425230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 990868890009731084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 891817184522125344) (lf 3424615) (lf 3424615)))) (node (node (node (lf 335877) (lf 94566926499884) (lf 7969930296323065118788) (lf 335877)) (node (lf 11745452171) (lf 963864886713696300) (lf 11745452171) (lf 11745452171)) (node (lf 14027391120) (lf 1022399588314824718) (lf 14027391120) (lf 14027391120)) (node (lf 2007251) (lf 8191183109130111352846) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 119855693643830) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 98964502659124) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 15234203680) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 8117261029244364079126) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 1026937272199315540) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 117656200593462) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8523604055) (lf 1022431477373730878) (lf 8523604055) (lf 8523604055)) (node (lf 3244349) (lf 972862187813208090) (lf 3244349) (lf 3244349))) (node (node (lf 88255274414891845003001860) (lf 126452293746693) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 8456699982) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 855760899175579660) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391859) (lf 999917870841004064) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 990883183661121574) (lf 155659)) (node (lf 88859811120682653817520134) (lf 783720901215895596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 116556689244244) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 6124994650483552600078) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 95666572345390) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907596) (lf 837765192095285294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076883) (lf 1022407285298987028) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852564565) (lf 675621310113693716) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 102259816349703) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 8486457135990288580660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865689) (lf 1044959919126413348) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293461) (lf 6789194535126662774806) (lf 3293461) (lf 3293461))) (node (node (lf 14765211796) (lf 1035945568885194757) (lf 14765211796) (lf 14765211796)) (node (lf 12819316910) (lf 102262635085882) (lf 12819316910) (lf 12819316910)) (node (lf 1892579) (lf 1022439175700070488) (lf 1892579) (lf 1892579)) (node (lf 3408207) (lf 999889283538255904) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 810742499852582956) (lf 8117423173124600873008) (lf 1597579)) (node (lf 7046766629) (lf 963864884029079596) (lf 7046766629) (lf 7046766629)) (node (lf 6241787973) (lf 1035947769519194202) (lf 6241787973) (lf 6241787973)) (node (lf 7584211023) (lf 7010456380421731205134) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 963869285229969460) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1026916379263615022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237781) (lf 855766399216762902) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 1044916484389994516) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 102262634921989) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1035926877858742324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287405265141786) (lf 1044959919931719728) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326245) (lf 7231979443291280621590) (lf 3326245) (lf 3326245))) (node (node (lf 4228079631) (lf 119854284357639) (lf 4228079631) (lf 4228079631)) (node (lf 1613893) (lf 8486529196882861523002) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 7010438364923710062604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440987) (lf 855785088431357984) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 1026915279751708677) (lf 8191327247407931654200) (lf 188423)) (node (lf 3959791659) (lf 1026915279751987244) (lf 3959791659) (lf 3959791659)) (node (lf 100949364581849158054887438) (lf 1022407284762116108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1044913185855111182) (lf 958563) (lf 958563))) (node (node (lf 95667109314694) (lf 98964973010996) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702697) (lf 1035923580263383086) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 124804905009178) (lf 48934106488855) (lf 48934106488855)) (node (lf 208914994659388) (lf 8560145015501272629268) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 3825410069) (lf 9060614222) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 125351037091894) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810651) (lf 124807857881148) (lf 1810651) (lf 1810651)) (node (lf 3408183) (lf 8191327228716233981974) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 125353386180708) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 117655261069390) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 7674584201973245181964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309929) (lf 999903577189629984) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598033) (lf 95666571755566) (lf 8191345268403510935620) (lf 598033)) (node (lf 33538393350187) (lf 981879285223211052) (lf 33538393350187) (lf 33538393350187)) (node (lf 5704933395) (lf 747675610113163278) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 999877188910546958) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 125353386082358) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 124807857881120) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 828744798566613014) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 1035944471588290644) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 119854821228598) (lf 4094124085) (lf 4094124085)) (node (lf 14967087321) (lf 1022425980218163268) (lf 14967087321) (lf 14967087321)) (node (lf 3424579) (lf 7010555466210603302938) (lf 3424579) (lf 3424579))) (node (node (lf 125905692565667) (lf 8053981189) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575462789254) (lf 963886876543598676) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 7674728317161321299980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375481) (lf 1044957166320730144) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8117396151526836600880) (lf 548899)) (node (lf 783718705347707014) (lf 810742496161595436) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 8486529212276024311894) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7010438366023221690382) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 837768490630152197) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 95665565122606) (lf 34637904994343) (lf 34637904994343)) (node (lf 51133264076821) (lf 124804502355988) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 8191029990041315360788) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 954865381221548039) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 8412679166894570913844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384981) (lf 124805710315558) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 7969786155846221561878) (lf 3162395) (lf 3162395))) (node (node (lf 2214813711) (lf 117655797940229) (lf 2214813711) (lf 2214813711)) (node (lf 1515697) (lf 8412670162993851039802) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 1044959923018727518) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 936839987327189024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 94567060127788) (lf 8117504237917893689392) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 94566053494828) (lf 11342766245) (lf 11342766245)) (node (lf 1495245659191197764) (lf 1035953266137808996) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7449927727) (lf 8117261024846317568014) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988683) (lf 981883680853491719) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 8043735274921919152174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1022431474689376278) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 8560036929110215540756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84023517546404981246148614) (lf 102263037575175) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 98964503134260) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 882806688678707256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 8191210135125922136086) (lf 3244331) (lf 3244331))) (node (node (lf 6375530511) (lf 119854821228551) (lf 6375530511) (lf 6375530511)) (node (lf 55531042054213) (lf 1035930176393625658) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8191029985643268849676) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 999900278654697504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 1035922479140667397) (lf 1044956066809086012) (lf 1237127)) (node (lf 3959775267) (lf 8412670155297269645356) (lf 3959775267) (lf 3959775267)) (node (lf 5436465225) (lf 76972458213388) (lf 5436465225) (lf 5436465225)) (node (lf 974931) (lf 792711603769704462) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 102263641554998) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 837768490630168628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151126) (lf 1044959918455324698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 6493947550754970746902) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5973155865) (lf 8926511182) (lf 5973155865) (lf 5973155865)) (node (lf 33539064422427) (lf 963886874261880886) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909938767) (lf 124809065988156) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309881) (lf 8560289131788860375062) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 125353252077668) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 119854821228622) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 7231916387398939181068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 936857579513495584) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605869320014184452) (lf 954858787574546478) (lf 8560226107782356140102) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 94566053969964) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 78071969841166) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 8117423154432903200782) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 7516635141) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 837768494790950964) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 124809334456352) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 891795194289324054) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 116557293158484) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 125352782102582) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 1022439174357893188) (lf 1827025) (lf 1827025)) (node (lf 3293509) (lf 8191183115727181119514) (lf 3293509) (lf 3293509))) (node (node (lf 125906229502117) (lf 8456634373) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 981901274516242516) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542568) (lf 8191291194421656813580) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473785) (lf 8560081973902582349860) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 117656804573189) (lf 891809487940714544) (lf 1335429)) (node (lf 1035923583015338118) (lf 8412526040109193527340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1035945569556414550) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 7969669057857863204878) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 98961281417221) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 7896044228741662457902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 1022438071625023508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 792714901499150356) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 981886982274367546) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930791) (lf 8412697181293080428596) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 1044959919260631078) (lf 14564368537) (lf 14564368537)) (node (lf 3211553) (lf 7010591492808599076886) (lf 3211553) (lf 3211553))) (node (node (lf 4228128791) (lf 117656804900950) (lf 4228128791) (lf 4228128791)) (node (lf 5570617411) (lf 954865384040333370) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132933) (lf 7010402336126691033100) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424599) (lf 96761050169376) (lf 3424599) (lf 3424599)))) (node (node (node (lf 303109) (lf 94566926106668) (lf 936849882932019256) (lf 303109)) (node (lf 11879653541) (lf 8043618180232095678508) (lf 11879653541) (lf 11879653541)) (node (lf 1495245659191148556) (lf 125352782266468) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16040911023) (lf 78069352366094) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 1026919677798285319) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 954858786970566702) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834406036) (lf 1022439171270885398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164280) (lf 7674638249566820237332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117657945956486) (lf 117656804573262) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279119913) (lf 981886979388424246) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224362949183415074970) (lf 990893079735795768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457327) (lf 8191237156723686408214) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613844508686) (lf 119855223881735) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 125908377182403) (lf 102263038017594) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 855760899175350284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457381) (lf 120952453562400) (lf 3457381) (lf 3457381)))) (node (node (node (lf 335879) (lf 94567060602924) (lf 8117540274411494113342) (lf 335879)) (node (lf 11611234467) (lf 954857687458938924) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434513) (lf 1022425976460066828) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 8191147080333092323342) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 116557292929078) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 981883680853508148) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 96763667415072) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 7231817313704694988822) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 963886877550231636) (lf 12416393365) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 116556286296118) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 127550328954940) (lf 6376087631) (lf 6376087631)) (node (lf 3473723) (lf 855768595756744730) (lf 3473723) (lf 3473723))) (node (node (lf 29140078370853) (lf 126452897808486) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 125352379449422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 7010591487311040937996) (lf 62129454243881) (lf 62129454243881)) (node (lf 3441009) (lf 972891874627551264) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1646727) (lf 1026916381478387758) (lf 8191327260602071187536) (lf 1646727)) (node (lf 11068262641749675245580) (lf 6862999539014284247086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 1022424877082640398) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 8117459183229922230286) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 8926462006) (lf 3422773267) (lf 3422773267)) (node (lf 93091568007182266614972436) (lf 981883680853704756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 1022418281489170468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 999881586956828694) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868939) (lf 116557293224020) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341807) (lf 8456634422) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 1022439174492110918) (lf 1777873) (lf 1777873)) (node (lf 3227975) (lf 8191291202118238208026) (lf 3227975) (lf 3227975))) (node (node (lf 8412526040113556504708) (lf 8456699909) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 1026937270790029396) (lf 5973286981) (lf 5973286981)) (node (lf 128108407095464) (lf 666610812324053006) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391869) (lf 855774093315112996) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 792724797909237798) (lf 90119)) (node (lf 56628540203047) (lf 6862972516317008347180) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1035944470984310868) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 8191020979543525720078) (lf 811051) (lf 811051))) (node (node (lf 1253521) (lf 95665967710213) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 810743597954924590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 999877189246369806) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 8191327224318187470862) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 9060728886) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 7896161325630509187124) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 1022431475628900388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 981902375571374166) (lf 14832279693) (lf 14832279693)) (node (lf 8523341879) (lf 1026922976333381690) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 1044959922079203408) (lf 811075) (lf 811075)) (node (lf 3457357) (lf 90163980304416) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 9060728837) (lf 1044931877553012784) (lf 1597575)) (node (lf 7046766631) (lf 837764092583657516) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1026940569861783642) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 954862085975212084) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 837765196658720814) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 1022408384944848918) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 972858889278324756) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295670933) (lf 102263507779642) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 1026919678603984948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287955625000986) (lf 1022424879364341808) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227941) (lf 855766396733718550) (lf 3227941) (lf 3227941))) (node (node (lf 1812127759) (lf 1035947770123173978) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 981886980865081402) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 8559928838321111941132) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342681) (lf 999895880608120864) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 981879285692973100) (lf 8117450199120411656248) (lf 1613957)) (node (lf 15637881001) (lf 837764097147093036) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 1657386792662138928) (lf 972855590743441422) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 783705509597364358) (lf 98964972961844) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 981880384734838830) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587207) (lf 1022408385213284378) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852499005) (lf 8560117993903508357140) (lf 7852499005) (lf 7852499005))) (node (node (lf 3825410071) (lf 126452897726542) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 116553870327862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 761947) (lf 107758783856700) (lf 761947) (lf 761947)) (node (lf 3424565) (lf 8117504223624242528278) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 125351842578437) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 116556286296142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266394310) (lf 999876089398689804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 936853181466918944) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598021) (lf 94566456066055) (lf 8191291225207982391364) (lf 598021)) (node (lf 12550758563) (lf 8412697176895033917484) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 1022401787338113038) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8560117990604973473806) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 119852807667719) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 837768491972378676) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 124807320944672) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479))) (node (node (lf 3959644179) (lf 1026937269984591879) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998013082) (lf 1026940568519524406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523604047) (lf 990896378270679102) (lf 8523604047) (lf 8523604047)) (node (lf 3309885) (lf 990876586591125530) (lf 3309885) (lf 3309885))) (node (node (lf 95119098552483) (lf 126452763705446) (lf 95119098552483) (lf 95119098552483)) (node (lf 963880284776317062) (lf 8043744303011894837332) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738633) (lf 7674701295563557027852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 1044953867785797664) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 8191246172719034187814) (lf 286731)) (node (lf 96218610196643) (lf 783720901618548780) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 981902374027870294) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 6493929531958414721038) (lf 1941731) (lf 1941731))) (node (node (lf 1646745) (lf 98959670804485) (lf 1646745) (lf 1646745)) (node (lf 1062944631225090188) (lf 95662746550318) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 1022408384810631188) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 7010438369321756573716) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 102263641718842) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 954862084565925940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691760790363645214744) (lf 1022413883576811558) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326229) (lf 792716001816215574) (lf 3326229) (lf 3326229))) (node (node (lf 14765211788) (lf 1035945571099918422) (lf 14765211788) (lf 14765211788)) (node (lf 12819308721) (lf 102263037739066) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 1044959922616074328) (lf 1859779) (lf 1859779)) (node (lf 3440975) (lf 1044925280483049504) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 810742494416699399) (lf 8191210149419573297200) (lf 1335443)) (node (lf 3825606697) (lf 981879282806997036) (lf 3825606697) (lf 3825606697)) (node (lf 5436383245) (lf 119854821408858) (lf 5436383245) (lf 5436383245)) (node (lf 7584210991) (lf 7231817309306648477710) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 963869285364187188) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 95665028448302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771141) (lf 1022424877619511318) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 102263507845178) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 1035926878395613236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 101161714024504) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 7674701301061115166742) (lf 3162407) (lf 3162407))) (node (node (lf 6375563279) (lf 119855828041818) (lf 6375563279) (lf 6375563279)) (node (lf 55530236715075) (lf 1026922977138868282) (lf 55530236715075) (lf 55530236715075)) (node (lf 8707908163813707907236) (lf 7231799293808627335180) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490139) (lf 936849882931986464) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1026915281966759980) (lf 8191345261806441168952) (lf 319495)) (node (lf 3154468899) (lf 94565516820524) (lf 3154468899) (lf 3154468899)) (node (lf 100949364644900102929465358) (lf 1022408384273760268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 7010501416418004992014) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 98964502642695) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 95665565597742) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 1022421579353014298) (lf 47834326425623) (lf 47834326425623)) (node (lf 25502122044) (lf 8191246162823429537812) (lf 25502122044) (lf 25502122044))) (node (node (lf 5972893717) (lf 8053702661) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 7516831798) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 114355853721660) (lf 14832853205) (lf 14832853205)) (node (lf 3424567) (lf 8560262110191096102934) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 125353252028516) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 117655797940302) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 8560036924712169029644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342697) (lf 1044939574134423584) (lf 3342697) (lf 3342697)))) (node (node (node (lf 335897) (lf 837765197128482862) (lf 7969930297422576746566) (lf 335897)) (node (lf 33538124898341) (lf 1026915281094344748) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1022408384407977998) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7231979438893234110478) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 126450682740741) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286643) (lf 8412553066105004310580) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 124808529051680) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 82467398877206) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426299748362) (lf 116555749425157) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4094124077) (lf 119855223881782) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 1022431477776384068) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 7674638252865355120666) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436579) (lf 8926462064) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 963886876946251860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 7969876222341210996748) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408249) (lf 6789194542823244169252) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622469) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 7822230229749414133804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1026938370301657174) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 7231799294908138962958) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 837768495663366196) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 95665967775790) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 1022424877485293588) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 8559964871516177481748) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981044251920580612) (lf 954865384644313146) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098979476296204436) (lf 963869283820683316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384969) (lf 1022421580158320678) (lf 14564384969) (lf 14564384969)) (node (lf 3490079) (lf 8117360108436166410262) (lf 3490079) (lf 3490079))) (node (node (lf 4228128795) (lf 117656670634070) (lf 4228128795) (lf 4228128795)) (node (lf 12752191664) (lf 8486457139288823463994) (lf 12752191664) (lf 12752191664)) (node (lf 13134604255219359170628) (lf 639588115048153100) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424597) (lf 999890383049900064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 837764092583575557) (lf 8191327243009885143088) (lf 1089541)) (node (lf 11879653543) (lf 94566456148012) (lf 11879653543) (lf 11879653543)) (node (lf 1495239061718728716) (lf 1035953266674679908) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 8523735119) (lf 8191048001141289992206) (lf 8523735119) (lf 8523735119))) (node (node (lf 11611021453) (lf 981883683873701940) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 8412670156396781273134) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1022435872735952918) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305946681) (lf 792714902304587796) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118207768879251) (lf 102263642112058) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136309) (lf 98964503199796) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1022424879901212728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457325) (lf 8560145016600784257046) (lf 3457325) (lf 3457325))) (node (node (lf 6375858199) (lf 119855828107354) (lf 6375858199) (lf 6375858199)) (node (lf 6778691653) (lf 1035930176930496570) (lf 6778691653) (lf 6778691653)) (node (lf 57731273252903) (lf 8559964867118130970636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 1044936275599491104) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 94565516541957) (lf 8117450202418946539582) (lf 1368199)) (node (lf 3959775243) (lf 8486457131592242069548) (lf 3959775243) (lf 3959775243)) (node (lf 7583965263) (lf 124803965485068) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 7010555459613533536270) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 8926117942) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 98961281433652) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 124805575901216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 6789095455934860443670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268893333) (lf 8456355847) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051498) (lf 981901273039798326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 69825364451415) (lf 120952923586620) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 792718200034033690) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 125352782102535) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 119855223881806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 7674638245168773726220) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 972886377069330464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 963865986695086126) (lf 8191327255104513048646) (lf 1187975)) (node (lf 33538393350157) (lf 94566456623148) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107586579) (lf 124804099702798) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 8191210130727875624974) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 8926396470) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 837768495193604148) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 127558583386144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 936831191234117654) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 116556286296069) (lf 14698111115) (lf 14698111115)) (node (lf 34638576148527) (lf 126451354222646) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832836817) (lf 1044959921273897028) (lf 14832836817) (lf 14832836817)) (node (lf 3342661) (lf 855768595756974106) (lf 3342661) (lf 3342661))) (node (node (lf 6641602578041397330052) (lf 8926511216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 981901275053113428) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 8560226075896518934540) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3187075) (lf 7969822192339821985828) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 119855827861509) (lf 936845484885508144) (lf 1597573)) (node (lf 1384489) (lf 8486313016404165951532) (lf 1384489) (lf 1384489)) (node (lf 647243) (lf 1035945570093285462) (lf 647243) (lf 647243)) (node (lf 1859755) (lf 8117243010447808053262) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 98964972617780) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 8043618181331607306286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726246480931749908) (lf 1044959918052671508) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 828743699054985236) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 1026922978548154426) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930775) (lf 981883682330198068) (lf 34638441930775) (lf 34638441930775)) (node (lf 977398781112287384) (lf 96763667513392) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244321) (lf 7674674279463350894614) (lf 3244321) (lf 3244321))) (node (node (lf 6375612439) (lf 1026940568519524357) (lf 6375612439) (lf 6375612439)) (node (lf 97322144410151951708749891) (lf 963872582355566650) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132901) (lf 7231763265011608305676) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211609) (lf 855780690384781344) (lf 3211609) (lf 3211609)))) (node (node (node (lf 565253) (lf 954857687928700972) (lf 972878680487854136) (lf 565253)) (node (lf 12416524453) (lf 8412553061706957799468) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 126452293894246) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040902830) (lf 855761998686978062) (lf 16040902830) (lf 16040902830))) (node (node (lf 5301739535) (lf 1035926877187244037) (lf 5301739535) (lf 5301739535)) (node (lf 62125695672361) (lf 963865986225324078) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1130525562327777302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466033208) (lf 8117360107336654782484) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117657878806662) (lf 119855693643854) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279119897) (lf 1026922976333217846) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1022438074040942648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211569) (lf 7674737329858134196246) (lf 3211569) (lf 3211569))) (node (node (lf 10551960982613844475918) (lf 119855828156506) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 125908377215173) (lf 102263038083130) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805324288199) (lf 882782497342226444) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506533) (lf 122052099407904) (lf 3506533) (lf 3506533)))) (node (node (node (lf 598023) (lf 94566926450732) (lf 8560262132181328658494) (lf 598023)) (node (lf 12550774955) (lf 8412679162496524402732) (lf 12550774955) (lf 12550774955)) (node (lf 7583965257) (lf 1022431474018287628) (lf 7583965257) (lf 7583965257)) (node (lf 13651122103079349665842) (lf 8560081961807954444302) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 117656670355510) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 1026919677798301748) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 124806381305888) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7305604289999667413014) (lf 3227907) (lf 3227907))) (node (node (lf 14563877013) (lf 981901275925528660) (lf 14563877013) (lf 14563877013)) (node (lf 11584834533905444192282) (lf 116556688949302) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8523604059) (lf 127558583386172) (lf 8523604059) (lf 8523604059)) (node (lf 3506491) (lf 882790193923620890) (lf 3506491) (lf 3506491))) (node (node (lf 55528894341157) (lf 126451891093509) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 125352782102606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 7231952416195958210572) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 990906273405468704) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187973) (lf 1035923578652311557) (lf 8560262142076933308496) (lf 1187973)) (node (lf 11068316684945203691532) (lf 810743595673223214) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 1022425976594284558) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 8191246159524894654478) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 9060679734) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1026919677798498356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 90166597746724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 1044917583901622294) (lf 3260685) (lf 3260685))) (node (node (lf 981886983751221386) (lf 116556688949253) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705583) (lf 8456699958) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060556402896) (lf 1044959921408114758) (lf 122060556402896) (lf 122060556402896)) (node (lf 3260743) (lf 8191345245313766752282) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113757855876) (lf 8926511224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 1026937271326900308) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 6493920524759159963662) (lf 909411) (lf 909411)) (node (lf 3416479) (lf 990882084149493796) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 8560081975002093977638) (lf 155655)) (node (lf 88858040197222780681601030) (lf 7822203208151649861676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 116556286525524) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 5682272792713718054926) (lf 614443) (lf 614443))) (node (node (lf 1384593) (lf 95666438127662) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907620) (lf 810743598491795502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 1044959917650018318) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 8191345238716696985614) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 102259816349701) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 8043735278220454035508) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882073) (lf 1022435873675477028) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 7674593214670058078230) (lf 3227925) (lf 3227925))) (node (node (lf 10335977612) (lf 1026938371710943318) (lf 10335977612) (lf 10335977612)) (node (lf 8523341871) (lf 1035930175722340410) (lf 8523341871) (lf 8523341871)) (node (lf 811043) (lf 990910671921840216) (lf 811043) (lf 811043)) (node (lf 3490125) (lf 855774093314916384) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 783720902088310828) (lf 7674701315354766327856) (lf 1204363)) (node (lf 3288670245) (lf 94563234922540) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1026940570264436826) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 6789095451536813932558) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 954862082686615559) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 954858784151945262) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510599237829) (lf 82470016352278) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 990873288056242196) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 102262098051079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 1026919679140855860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955624935450) (lf 990888681689284656) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260709) (lf 936831191234347030) (lf 3260709) (lf 3260709))) (node (node (lf 4228079639) (lf 119854284357637) (lf 4228079639) (lf 4228079639)) (node (lf 14161600707) (lf 981886981401952314) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 675616912067182604) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359067) (lf 1044931877552914464) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 981879282806915079) (lf 8117504242315940200504) (lf 1105927)) (node (lf 1400875) (lf 954857684640317484) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 1022401787203895308) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792661942320) (lf 990869989521358862) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 79174434898054) (lf 98965107179572) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914660876304) (lf 1026916380605972526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 1022418280818081818) (lf 52232775721031) (lf 52232775721031)) (node (lf 25502318684) (lf 990873288056471572) (lf 25502318684) (lf 25502318684))) (node (node (lf 5972893719) (lf 8926396494) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 117653516173366) (lf 12416622761) (lf 12416622761)) (node (lf 761941) (lf 124807723647036) (lf 761941) (lf 761941)) (node (lf 3522869) (lf 8191291199919214952470) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 125353251962980) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 116556688949326) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266394278) (lf 1044912086343483404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178857) (lf 972881979022753824) (lf 3178857) (lf 3178857)))) (node (node (node (lf 204817) (lf 94567060717612) (lf 8560226106682844512324) (lf 204817)) (node (lf 12550758539) (lf 981879284283686956) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 124804099473422) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 855761998687207438) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 119855827861558) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 7822257255745224917044) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 138001460477984) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 8559982887014198624278) (lf 3514795) (lf 3514795))) (node (node (lf 6107127827) (lf 1035944469373550597) (lf 6107127827) (lf 6107127827)) (node (lf 1126002723126591642) (lf 1035947767908483126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070935) (lf 1130524465500487742) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 999883785980084250) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063587) (lf 126452293746695) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035937878814244998) (lf 8412679184486756958292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 7969849200743446724620) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539315) (lf 999920069864292384) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 8191291208715307974694) (lf 286739)) (node (lf 127005338443943) (lf 810742494550982700) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 981902374564741206) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 6789077437138304417806) (lf 2056429) (lf 2056429))) (node (node (lf 1646761) (lf 98964972421172) (lf 1646761) (lf 1646761)) (node (lf 1062946280693858444) (lf 981880382318624814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 1022418280415428628) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 7674521155976508391444) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 954865381221548037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 954862085102796852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900403601495359512) (lf 1022418281623388198) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 7010555464011580047382) (lf 3162391) (lf 3162391))) (node (node (lf 14765162636) (lf 117656670568534) (lf 14765162636) (lf 14765162636)) (node (lf 1564857) (lf 7896161328929044070458) (lf 1564857) (lf 1564857)) (node (lf 1859747) (lf 1022439175968505948) (lf 1859747) (lf 1859747)) (node (lf 3457359) (lf 792724797103849504) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 810742499986800684) (lf 7674728336952530599984) (lf 1597587)) (node (lf 7046832169) (lf 1026915279751790636) (lf 7046832169) (lf 7046832169)) (node (lf 6241787917) (lf 119855224062042) (lf 6241787917) (lf 6241787917)) (node (lf 8523735143) (lf 7305604285601620901902) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 981883680853491717) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 95665565319214) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307415701) (lf 1022425977131155478) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577773782) (lf 8117306064141126238228) (lf 16577773782) (lf 16577773782))) (node (node (lf 5838659603) (lf 102263037575173) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 1035926878798266420) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 124806918275128) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309863) (lf 7969849206241004863510) (lf 3309863) (lf 3309863))) (node (node (lf 6375858203) (lf 119854821228549) (lf 6375858203) (lf 6375858203)) (node (lf 5704851525) (lf 1026922977675739194) (lf 5704851525) (lf 5704851525)) (node (lf 9003056068993060733092) (lf 7674521151578461880332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539291) (lf 972878680487821344) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 1026915279751708679) (lf 936853181466918972) (lf 581639)) (node (lf 3959808043) (lf 7896161321232462676012) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 1022413881831981068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958515) (lf 8191093037137563779086) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 98965107228724) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 95665968250926) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 1022424877887946778) (lf 52232641372183) (lf 52232641372183)) (node (lf 208914994659388) (lf 8191291198819703324692) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 3825475609) (lf 8926462030) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 8053702710) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810645) (lf 124808529051708) (lf 1810645) (lf 1810645)) (node (lf 3227961) (lf 8191345243114743496726) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 125353386246244) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 117656200593486) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 792710504258076684) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 936856480001851424) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598041) (lf 95666437734446) (lf 8117504250012521594950) (lf 598041)) (node (lf 24741897609229) (lf 1026915281496997932) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 1022413881966198798) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 7674701296663068655630) (lf 2056403) (lf 2056403))) (node (node (lf 936845489248256140) (lf 126452763508790) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286629) (lf 8486340042399976734772) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 124809065988128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 855766396733489174) (lf 3227913) (lf 3227913))) (node (node (lf 12550627475) (lf 116557158940756) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 125351842578486) (lf 4094074925) (lf 4094074925)) (node (lf 14967054545) (lf 1022435875822960708) (lf 14967054545) (lf 14967054545)) (node (lf 3195205) (lf 7969786158045244817434) (lf 3195205) (lf 3195205))) (node (node (lf 99517413531813) (lf 8053981191) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 8412697198885266473044) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 8191237151226128269324) (lf 128108608659625) (lf 128108608659625)) (node (lf 3424633) (lf 792723698397610020) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 8925921287) (lf 855780690384879664) (lf 1138821)) (node (lf 1035920284480454790) (lf 7896017206044386557996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 1026938370838528086) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 7305586271203111387150) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 837768490630152199) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 837765193437495342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995510293) (lf 1022431474555158548) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 8191048004439824875540) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 963872583764852794) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 963869284357554228) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 1022424878693253158) (lf 14564384921) (lf 14564384921)) (node (lf 3522847) (lf 8191147084731138834454) (lf 3522847) (lf 3522847))) (node (node (lf 6375612443) (lf 117656804851798) (lf 6375612443) (lf 6375612443)) (node (lf 1597507) (lf 954865383100809274) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170596) (lf 6493893502061884063756) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490133) (lf 1044926379994693664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106501) (lf 837764097616855084) (lf 8191345257408394657840) (lf 106501)) (node (lf 12416524455) (lf 837764093925867564) (lf 12416524455) (lf 12416524455)) (node (lf 1495245659191197708) (lf 1035953267077333092) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 8523735087) (lf 792711602964267022) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 1026919677798285317) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 954858786031042606) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 990874388038123542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66527500640313) (lf 7010555462912068419604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83573018345606) (lf 116557292929102) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279136297) (lf 102259816349750) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 1022431476971077688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522861) (lf 7674728322658879438870) (lf 3522861) (lf 3522861))) (node (node (lf 6375858191) (lf 119855223881733) (lf 6375858191) (lf 6375858191)) (node (lf 97926681115941660810297348) (lf 1035930177333149754) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 747674506507845644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 104457765879840) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 94566926385196) (lf 8117504245614475083838) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 954857686519414828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465169) (lf 1022421578413490188) (lf 5436465169) (lf 5436465169)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 9060335670) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 954862082686631988) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 91266109194272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884026638398) (lf 693636810013884438) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416393367) (lf 9060728910) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455804051482) (lf 1026937269984591926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087639) (lf 124809334456380) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 828746997589868570) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 125353386295396) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1035953265466703950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 8117360102938608271372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375473) (lf 999907975236206624) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253511) (lf 981880385204600878) (lf 8560262136579375169606) (lf 1253511)) (node (lf 33538124849165) (lf 94566456688684) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 855762001170251790) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8560145012202737745934) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 7516635143) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 954862082686828596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 1022408385884373028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 972859988789952534) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 116557159006292) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 126452293746742) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 1022435875957178438) (lf 1810649) (lf 1810649)) (node (lf 3162439) (lf 7969849208440028119066) (lf 3162439) (lf 3162439))) (node (node (lf 8412490009117514285188) (lf 8456634375) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 981901275455766612) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 8191345237617185357836) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3219847) (lf 8117396144929766834212) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 119855693643783) (lf 972874282441343024) (lf 1138823)) (node (lf 2751782949) (lf 810742498443296812) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 117655798153302) (lf 614467) (lf 614467)) (node (lf 1663147) (lf 8191029986742780477454) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 98961281417223) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 8412553062806469427246) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726248130400518164) (lf 1022401787874983958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 81367887249428) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 1035930177802911802) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 981883682867068980) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 124806381404208) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 7969822184643240591382) (lf 3277089) (lf 3277089))) (node (node (lf 4228128783) (lf 1026940570734198874) (lf 4228128783) (lf 4228128783)) (node (lf 13356277955) (lf 963872582892437562) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 7674485122781442850828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227993) (lf 936845484885409824) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1155205) (lf 954857688062918700) (lf 990893079265771576) (lf 1155205)) (node (lf 15637749925) (lf 8486340038001930223660) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 8456700016) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856913489) (lf 882783596853854222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723147) (lf 1035926879402246196) (lf 5301723147) (lf 5301723147)) (node (lf 62125695672337) (lf 8412697177994545545262) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 1044959918186889238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496542763149099064) (lf 7674674278363839266836) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1253401) (lf 119855827861582) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 102262098051126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 1044959920468590648) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 7969885235038023893014) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613441822734) (lf 1035953265466703877) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 954873085387358340) (lf 981901273039798350) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805324288167) (lf 891789696731185164) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359079) (lf 127550328635424) (lf 3359079) (lf 3359079)))) (node (node (node (lf 139269) (lf 94567060668460) (lf 8191345265104976052286) (lf 139269)) (node (lf 11745452195) (lf 963864885774172204) (lf 11745452195) (lf 11745452195)) (node (lf 7583965201) (lf 1022439170599796748) (lf 7583965201) (lf 7583965201)) (node (lf 2023669) (lf 7010591488410552565774) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 117656804573238) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 98963563135028) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 124806918242336) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675))) (node (node (lf 14564139161) (lf 981901276059746388) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 117655261069366) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 1022424880303865918) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 891797393312579610) (lf 3522875) (lf 3522875))) (node (node (lf 88253503491431971867082756) (lf 126452763656294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497987) (lf 8053981262) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642341) (lf 7674674273965792755724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 999913472794427424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 95666438012974) (lf 8191345275000580702288) (lf 1253509)) (node (lf 97318390243469) (lf 7822230230848925761582) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1022431474152505358) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8117504219226196017166) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 8456159237) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 98963563331636) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 124805576097828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7010501420816051503126) (lf 3293453) (lf 3293453))) (node (node (lf 10403094669) (lf 116557159055444) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 954865381221711930) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1022435876628267088) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 8560289133987883630618) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 8456699911) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1026937271729553492) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 7010429358823966933006) (lf 909387) (lf 909387)) (node (lf 3441021) (lf 7674701308757696561188) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p29298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b40be4755a2ba1d528cdc24f06ea0d528ccc041008642c23f2c7f108ca1f9285ed0bd0cb9465e0ee8cfea32b087c68d518ba31601ca3e1c4790a9a12fa3c6c7c30fe21e323ddc7df0f75464e31785b68ddf1fa43778072a2fb11848be8072a3231ee43f887fe853f0a7c10a470f8fea1c3a3f1c7fd0fc61972417c36b06da20ba378c6f100e5433e3ce87058fee1c1237cc6f9219e0b1a8c7ca2306d629128c6c0730162462e8c086ec8f3f1e7c3f491898e3a07023a6c7f10e99461e34691858fe21f963f2865ca3071fa43cf51818fee1be2879c31f21e520ae1b6836b10551bc637881150faa1c228bfc51121e301cc87887a0a2fb1bbc3f487928e4b1fa4392517b93a6275c048517982be02428bbc24b06da0d628bac14502a6134a260c6870d8d12e625c8663098145ce1d3839f096d45361bc9150865b1aac196479b8fe21e6a887c7690ebd1f163ef87c4a20b0de488247d385b60ddc1aa44fd966a13f4304d14d163d13f63048b3509fa2bcc308860f221e2cc431487d3162e11fc2b3854b0a69201e40387550da645c632a83548fa71fe44048807166a448458046098c1211e42a38b0e8c13184429f860f0a6a154429d8163166a13f4579837f16622c0431a8567162e1a8c368880d0fe21f9440787df0fa61e3c2b98571118e43743ab8a210d8a188c59381710b02107422a84490c120d4432e84c5099a04f47a1516f86ae45b685d87f8a21f1b1c366868506da2c9c3118a2095c305dc1b2478982ee4242372c8090f1113f6580863509fa1ea4372880b15c143fe350862f0da142ce30d86730a750cb6098832ca1070f4c2db464d8c9a42ca27ec4fd02c643fc0bb8b1f221e151429346e981ca031a27ec4fd06ca2a1a27ec6e9210613f2896c41101212b8687f8ae08dd31ba458f9083870e18dc87f91170dad1ba61c3863721fe231c46283670a7e1b5c40386e90ff21b1c343854d161d0d9e361908306ce421417282e722591c4e3fa8712a2d743c403950838d86187c1328267210545a638e874f8fd21d3a3a9c7b10ea5459e23684d2a2af144c8ab47a78c521e9a8b2c6290da1458e3e98608a2571b0c33b82e505ce44ac29e47fb8dca1fea8b0c4550c8d457e88b9150a2bb1ba43fc86c886cb1b0c130838906c9456e210908aa2b315143d3c64d0f4e42ca8abc47709f1424e332867709751e9e3d386d10dd21924849512590121e9a859c5270a4a17fc892417b8d8605ec21390b322ab1b0c133817b06cd454e31a86d6a2a31a9436a464d900e202c37486e50ff21ea4292864d0d8d453e082813ca29b44cc580514b8d860d928a4c32f228f0ad41ca514588f611f401950ffa1fe2cd227ec177163d13de27e866909ed450e31b86a507061b4a8a0c6c7222244fe350862f0da516ee2c185baa27b144c2be513b847208cc2d551398b16163c10a47cf8dd21f3c30447ad8c121fe440487ce8dcf1b9c3d651378a36024289ac6c306cd44ce2a290ad8ab244cc36387f90dd21e9c40390aca267156421186350c9219343689131a16a148a897c7fd0f5144b6213912b884a00ca85ad0b50f5144a631483870dad449e886880ca24b194c36851238b1a163c01951218d46157c368511f90021e163ef878495c32b84368511d8c8a446e3fd87fd0fb1446684487d68e73442c322873910121f5a88bc42110161b943d488070dd21fe42a286c70c9a148a88ac6290da5444e2c4862321a9444687d8806a21f108c580510d8fe21f0a885c249056e0a5a884c6190c160a1a3e8c7d10c11441e228864695c31a94570510585b60d52881c24f05b60d72880c159026d43fe2b28b00a1fb1e9c87dc8090ff11cee3ef873aa1f3084c31d8216a1ef03f409350f580aa084c31d90c4a1e70d0c039875121e31f5437850ef873e0f9a18ac0430466072c0fc430b8616199418a50e988fe14da080c103020219e21b0c2df06c11386203846289b7136c27086789fab43a47ea83f31fb543b68768f9904623e9a876c22d045e3ed2875d0eb1fca10047ed50eb88060ffc7f050e987ea0ffc7e950e78082056c04850e58b16170c31050e3839607da870c30f06161a4c11f85f6a1bf0c3c34a859f078543761b68756a1b716242c683c0a1b33f0c1fb8fcca1af08d41198286a1ab1b0c12e8620a19b096486650d3844208bc7cb50d180aa08dc0484e9f82fe3a7a867c7f70e79433631d82aea197015c2058090a1930e3c1c98f9ca18f10542fc47238fee1c8a862c23300aa072c10b50c3853e015411a82188eef1fd43bb50c18d4a0e1436c50bf8d9e1fe437487550fc20d54302865ca17b1f943f88758a17720243aa50b985b61a941ae90b7a1461b4a85ac6e5101542ce33b853ca103420429e50918d86424284dc5810d1a426a858c2df062516a62c485a8a15f04940c550ad8c6a108c36886530a4542ae0b5835c837304c40dc509f8d120dbc3644757a13e1ba43fc90a70eae1b9440590a98daa192436450a786ae429632786c8a147202c850c7fd0ead427e3aa880706ae195436a509d85b20d5284dc1dd0b3142663618360a12f10442fc50958f4e1ba4849c7f90d8d424612e8364a11f182440587d18ffa1f42846c67d0d91422e23485430a4542264048806a10f1b9c40850858a7619dc1b350838a7642062428487006517ce127824b141517c62f8808f0be5) (q (ReplayFast.packedGroup 6 0x1a8c2b685710cfa485490b812f0d222dd45b783d30ba61efa90bc47911f223d425d86c9024a2b7c1b591f5167d48569058b790cfa159c5af8b7b169a448440587fb24022d62909c24b05b20d6a908c4670931483e12e9098a41b0b7c33c520b96d22dec8998b4c91ef1a6433e88f691e723cc40552098d0a1b1a903c25d06c1481613282672289480e23484d0a3930e8c1df51c1815e09f2548c389239123de84a85230bfe1b1c88886d089a31a1c2a191c7212a148c40584d08f271da43c948f38ff61b1a268c5ff0da109462e783c90b8904be33d86650aa2159c5af912110161fec097869515be427c3648a3106d62cfc126c25d02ee44d2097c67b16be448440587fb2382204438a880d0f4a1e6c407873b0d46198c32f863511e623dc5ac846716f2140c35c86bd09a2134c2e7823107920f441e585c50b96185c31d81ff0a762a440b1838701820a740dd829b049a094406e812ea403151c36351ff817a107422b844ca3e707ac019513b8b8a172c305863b227647cc10951fd88f212da8fdd1110d9147e631d85c4a3ef073c0fa51f582ee0d9a3cbc797100547ce0e585aaa3e30b641b5916ea3df0e7c1f2516fa2de1b228f6c2390bf547ae23b84b6a3d308e410951e78a0613428f2c7dd0d72478e3be87eaa3c3029406251df81fa04da8eec7fb0fd9476e08291d982ae04da8ebc25d2269417612285f88cb71d0c376435986fe196c1ac4f4d9fca3d340cd905ca3ab0b641ab51d3814a032a8e8c6ed0e860b128e7c1f306194736405912f22b5472e87e86cea393098484c51c78ff613028e2c1330e1e1b8a8e1c6910b51470629f86c6a37f029437451bd814a031a8ddc4790a6946de2a290952325032607380c8a32711b42a284210a45458e2a58534a217090c2fa510388d2437e2118522859f0b441678090a17315945a65087820a04da842c4210a4d420e3768743058d120e27b84f5090604da840c56708fe14d2404c3b50b291ff6127835c8fef090c2fc47f581ca03223f8c2490f6104be096812f0fdf1b6c37147e98a061ae23f3c04521bd1f8602891b68e730adc39c47df8d8242023eec6a721051f5636190848f9b0de485c47cb8b06421a3dfc58323250a7e02a829e8f7318b488547b786ea440a2cac5810b29044e01c81128b6f160c2db41e1807607820f1c03b03c5077e01d81de876f00f41db40b1806e02c2099c04b0265045e01c8116818701240614209809a0822105c04d0415081e0268206823300e408c4115807204521ebc04f07ad0f6602783d887ab013c1ea43dd809e0f721edc04f07b516e62c185b88f671ff43db46f390121bca3bec8090f7d1d2640487488dbf1f5436f47718faa1dc2393c7d50e4d1bf63ea86fc8e831f543a0477b8faa1df236ec7e90db91c1e3f487068ed31fa43bd47478ed21d1a39bc7690e6d1c5e3b487168f2f1ecc3cb47878f661e1a38ac7b30e291ec63ef91628f531f7c3ee439d8fe20e723d2c7f10fdd1d163f887448f2b1fc43ca47758fe21ee23b3c7670ee91dfe3b387cc8edf1d9c3d2476b8ece1dfa3b2c7b10f951d863d887648e871ec43a1472f8f621cba394c7b10e511cce3fb876e8e5b1fdc3b046db8fea1b6a37ac7f50e5919763f3865c8de71f8432e439d8ed60e7212bc73304ad01ce37a80728ddb1bcc03946eb8dda01ca371c6eb00e5005637180148dbf1b7c00a46e18dc2005236ec6dd00291d7e1da868b087202bc14681d70b31196e3af876910261b621acc55d06fe05ac1ab865b06b2181c32a86010db2202c3fe87a90a55165e2c085968b3316042cc51a780ae469a8d2c05123490ea62c683a8a203014c88046e980a21ba287ac23321e943e602a90f8a277162489d50f7808243da877c05721dd453e029914ea24318d489050e98d8243a21b0c6c306c1438e11990e2a18f0914863421380aa084a10ac0550429085e02a82168437015410d43e980ae0fa21f6c05707d90f9e02b83e687cb015c1f243eb80ae0faa10cc055043107de02181f68a731b0429c45378d8214da29ec6c10a7914d636085348a771b0429d41d58b1e0752065c051019517362c585cc8273014c09c413d80a604f209dc0530275032602880c8818b014406240c780a2031a05bc03f016d049e0208126826f014c09b45ab8b1216aa2d7c5890b5d172e2c585ca8b93162c2e445c78b16171a2e2c58b0b8907d602181f483fb010c0fe41f9808607e20fdc04303f50f0602283c0877f01141df43c5808a0f121e1c04507850f1e02283c686c71b0c1b145ad8b1216b22d8c5890b6146a602891a8a1671b04859513980aa44e286dc04521b51b6e36d8014a37303740708faca36f031405391b5815218828d9c07302261c1437651b18c3a099c1328679235f12042418032a35b4014808831f1e1946ae0c7818b013e02da843c62f0b711e4631a844d0db2421c3c851a981ce46928d3c3a507cd469605480c69f13014402a82ae9ebb077413c4ef180ae13da767cfd10b263e221d4c409081e0ea2766cecf1c0a11047664e3f9c7e3bc40d28f5ca3473d9477c81a51c8d468684487b48d53160c31986a9040a16e28cfc5471221467634286c88e6b1f7c39a508b8846422a87dc0410086324c67f82f31a5d4276127909c900f1b2487d88068f1f1f7c3c7515d8aaa1b42296c041007e006400b818f030e) (ReplayFast.packedGroup 6 0x17a47e6823f0763168c2fd43ada5a23f1c0e1c4af095601767e0801388623f22006c1c304e6004c0068ea100ba09148a3405d80824b447e392cb07de432c0488fc300aa0fc47c88fc1038a12bc1d8400d8386004c13992cb00ba07140068f9100aa08e489692cd1f8101761d681c3002609cc965805d0dee0bcc7d58245259a3f041d8912ca59b4b447e383f9092e3f14946c5751f911bde037806b00e2077c394870b0dfe002e089800b01610ec6035807107de01440128e3d078602542c892e280bb0eb40e1801304e64b2c1f783b100ba3f0c1f88fc1225a00941df43ad8386004c13992cb09120ec4006805d1f860fc47e0912d00a601447778e3d01e6025496e400d80de01ac006800f2519017600981c32596015c13983b1225a3f041f7809100324b447e3806f00ba1c241d6811480bb01c4393805c876301bc0388239048a3e447d581c505e6046496781de838709cc9688fc700de01ac03883ef1f9a43641fe8fc1073e070c24484af1d420ec437d80b10016003408a83c10e12164439381e087634b447e383fd1f8212bc7508489259601bc383811501e20eb60798eef072f139c09c41c3a1b23f341fe92d51f81004e13983ef00263f3486c840107fa3f147e0839f077e039c71e809525a23f1c1f784af25ba3a840798eef09ce47ba009c3971f820fe47e280e71c7a0254139806b25c2021c1cb8fc107f23f140738e3d0026003c139807100bb0ec40f04013812a0fc47e1827300d601c405886fb0dee1c9402e81e10386004c0e28f910b824b3202ec3f11f86019402e83ef0b220eb436d81c51f224ba62e085f4a5cf16f42fb439787de0e5c04a8e3d01ce3f141f98fc3073e0efc972d2d11f8e0f76253842f1f910e5e043827325a23f1c965806f00d60e5c24484af1d4202c437d870702320bac179834b1f550e5e1cb83ef078d0e5e139859125ca0fbc1df839f1f860e5c1f98e3d01ce3f121cbc3ef04e6164497283bf073e3f0c1cb8031010e02bc15a92d11f8e4b2c03580b901de4b9c0e28f910ade3f2c223851d0bf2130c2d983dd0ed2084c380829101854b9e139806b00e24b8a972c06b00e24b7400792e383c24b8639286fb01614b7e2b781b31f954b769688fc700de01ac24484af1d424a36058928d02294b461ff8fc507de4b4471e92db81ce118a968c4031f9a0fec7e083f51f860e7c1f783c10b463e1c2c883ff1f8a01c41f384630b66170407580ed1f2236ec7ce81c5052a4b4296cc0f502294b46139820925a2078296bc4ef07c94b2e9658fc707fe3f1404283ef08c54b4e17992d28b3f167c1e052d5873e0fbc1df52d380de01c40f192cf02314b4637a8720a59f1ca438552cd80ca017436d81c5042e3e42965c517258e4b262bd8fc4a58f0fbc1f983f91f8647bc7e052c59f820e7c1df52c3836638f2960c06b00e209d416052bf83663bba95ec59f095a0f0a95dc09d01c6031a328c6510cb21b4c95cd0a306a94ade11d81f8a23b447436352b5847a07da959c1c503c6082c2c885b30bed44b6022912ca563168c1e352af813a02da956c7a50d754aae2aa88f6a55346442ca52a781a603447cf52a581be035471b4ead807200f401d8eaca5470ffc6c252a18926045294fc6870d914a76350913f224e1efa94dc24f05314a663d2880ca52f07140ef529584fe07da5afc54b16bd4a4e31b86d8a523069471e528f8e8a0be2925c46724954a3637e8708a517108421c5289820a04e2943c2d7064d4a161249238a50704c4193528183ae0eac2d8527f8d32496a93ec6950cf149ee93b812ea4f3105c2fd5277870a454293ac2d7230949ce303835ca4e30e1c36a526f870e49ba84ec36b213949be31b86d6a4db1a6c8c2526b86f6093c855526984b20a2a933c259056149961da8598a4c707cc189526182622fa28d8c2df23620d8292fc1250c9949762118639089d2d7e0978b5f185e0e14352853f0a9e2fcc343925aa39f1a4c8e7525b8d8e444436a5259808601041854b5f825e2d7c8afc38522bd2d7e2a78c3f0cfa302429f8b5ea4af1a4c2d452558c06148a367c6890d9d48f61c4923ca4a719f4363525187e60f62927c6a50d3e30fa926c6352181492e09892498a06134a923c155026d491616f9134a48707cc2d546cf86de1b3a920c2df06c548fe1bb8bba8fe318e43f8523d84c20d8291dc24b06da1f4a91cc0c10c720a6291bc191032a3cba91ac7630e0e044a919c67d0d0e301a918c6f30ff148be32b87b0a45b0b6c19651678262459a915c61f051548a609886ab22cd489e21180c10c7211321abc2db06ad48960ac813aa4471a5409284baa4431a4490cc405078142e625d84b9169b1a441e04b3f88ee12ea56fd0fd0a4d193634a830e825f2dec85c8b7916f61a6409792190a9e23e447a864d08f214d429b8427084a058c5a686350da2202c3fd908d02e205dc0198b3f06fe43741b58a3115be1a5409282e103d20c4a326cb690a8a193290fc3912131487613290988c9b2de433e8b7b025e48642a790950c9a058c7f3818b0322048408e81371e9d486e16f830ea4332d6434385470d8e1fe48448b4d16f6159431a86d10d322de290bc57b242a3d2e7a581991d0948562bd8fe2a3cf119c8f3520b8e0a1baa5bac1f30c4616c25afd09522b504be9058b790ace2d7c5bd8b4d2242202c3fd880f0f8a))) (q (q (ReplayFast.packedGroup 6 0x326286bc61d0b16163c86b8216a70b1c2408a536181c64d829c1c043007e0a323a8d16b0d6e1d441a2538181ae4dfe04b80b0a56f16242c792b69f8716242c58c1f1f86305a9b5d36b16594df69be8c9305de322a9bec2f105e633fa646cd1305e232329bdc22b044a33da9bcc40107fa35b29bbc0d701be3172005c70500154dd625a83c4a6e7304c60b85d718294dc61819356a6df01340248c6ca6c302740624d298c824d8260ecc1d1a56088468d4c1d845e08946864c1b9b0619046944c138b12162c6098c1d0bbe306a9b6c5890b16301c601cbfd0ba2300a9b5c5d116614da65928b2b8ba62caa9abc5890b1e4d5a3b8c59319d11c463b88710a6cf16242c7823f03f14d96674849519dd4d8e2c4858d094e0f0a9b0c29505854d7e20683c0a6ab01049aa535d8cb60b029adc31505594d6637a86e2a6af08f40fc4d8b99be33541798c889af735ec6c584cb19754d5607f809f22454d4e2c4858b011a022c2fa535182ea05c4019534f8c521a6436952438d26490a878d0f10a19074e0e982e8a69b0c5499e934b8c4616a21cbc159072d4d260ac84e7268f102428e44f3873e0f0a276c4ed09e619e29a2c71b26871c140895341a5ba04f299fc237042d43de0aa90f6a67b072c0fa533b83f20c5411f85c6a43b0b9490e53398b9a47a42e253378b6208fc2d452f58cfe4bd2895c6772255099630f826504ce1f7a268c4690ab2134299ac6a50da54b8e97187eaa3631ab48d8527d8b161ab423b927ca66747ec36847dd8b061f72998c1b11c754cbe87e8528a65b1b1c87e90dea6571b1c8ee86b8a6530b5c35586f2a3cb18ac2c185d723c94c9e0ab813aa64b160c2eb86bb23c61f72991c77d0ff14c8640087a90c854c7e0428136a25714f4213912aa2bb1a8c8ae531d8dde462298dc62305154c662ef86b8a62f0bbc2cb50ad8a8642b298ac80d0f4a1ae2989c56721d14c4606c82c10162460439e530f8da618041aa448f8e8a1e948c282f9091e1af2986c6bb0f4a1f6a985c6ad0b894c2611f81fca60f10441e0530587a644842af880f0f1e1122981c6e710061b32940c7850e6a10cc9408278a603092c1aa52ff8b9e0ad432252fd8396084a0dcc38503714bee2b384f4a5f307cc3118286a5ef1ecc3ec52ada55a2032979c5df0b2e4bcc35d52f58bbe1652979c7b30fd94bc684486d2a5df0b8c08d830ea5db047c16752eb88f2153491152e58ba21652971d0890da14b7e344836b0d91490e3119242a3631b0c8d852dd8212041c33c52d584be0844969c63b05594b4695f86e2a59b12540798116a5970b941329134a593044c963c33f258b1d4c38552c383d64b0631185aaa57f1bd4103829101894ac601b80db0dc513962de84e507d14abe06b8037009603cc378528d80e201b4034879f0a19451e34985b0a1b3013c0258f4085871bb43a182c286870d0c39050cb8cbe19a425d4fc38ba230727c8c3f70ddd339e308861f050d1bfe1a383948def091493c43dd829a03cc26581328027128c2568678801b0fbc9688fc7001a3e7400980ed01d23f146dd83f307f23f0c7e0839f07ba0efa009c6f71f820fe40098fc48def00347ce92cb008a1bdc7e283f308023f0c7e6824321951bde022800d1f3a4b447e392cb07de1bdc121809100a238f402992df1ddd1bde86c800d1f3a0fbc02292cb00ae024411d8f87046a3e440e282411f560e7c9688fc7077e0f0424484af0b224b4c750400da5a23f1c0068fc307e64b22006c00d1b764b447e380131f8a4b1c26f84e725763bbc9618fca89530b8c1a544a185c20d2a1a1c6f50411017607192ae80274b442bd8fc6801b0fbc009800d1f9a43641fe92c4801b004c0068f8707de01749588fc080bb00347c3823f0026010c96583f107f23f0c7e290cb01ce38f41f88fc325a23f1c96583ef00ba14720e1c5a30785004e0068f8700864b2c1f780130042070c11f8091068638f40738fc507f24b947e0434387de00bc1a18fc307e23f041f5c5a307810d0e1f7805d06850eb60858678868700bc1f241c3802600347c3804325a23f1c96583ef1f9a436420083fd1f8a3f040e180270042039c062809123de43bc31d820f09ca171a009d2d11f8e0fbc0098fcd21b20ff47e0851323dd0c260798114838738f48f7805da5a23f1c26f84e7257e3f2a009d2d11f8e004c25684a900b9004e0068f87047e0fbc0098fc307e20ec47e04013a5a23f1c1f780130b7a13941f54013801a3e1c11f92cb0086432c24481c306120bac1a18fc107f23f140738e3d00260eb4148829504263e421d6c2eb03863a840378fb725820464383873e8687015c11f84891d42010c9688fc700de01ac6728ce70946168c1cf86790232073c38481f700661bf4134809301610c260068f87047e4b447e38ce519ce0c247e084a30b4619e40e781f886130fe47e292d11f8e10c49464013801a3e1c9688fc719ca339c0e786790942004a0e1d2d11f8e070c1d680af25a23f1c1a18fc107f23f142ba818c820308fc0168101061212ae2d081f886873edc0068f8725960fbc1a18fab0606049c01783be86870eb47ad809700d609d405886ff0e861bec3a7800d1f0e4b2c037807125820b1c14884ab068a0d0c17590f7024e3bbc016831f1f2208cc10944ab87de12aa1d6c00d1f0e0ad496580ff075a049c18183948957) (ReplayFast.packedGroup 6 0x125c9ee428f882e0a3c786810502b23da428e84e31f36065c81143d58ea60d12147cf9b0ad64eb2142c2850c260a3a080c1011f35070e2748778821300b41ee4101805e16fc75a81011e1a05240e1806d01e2009c0108019005a0f541ed901d082a02440ac901f092a0f7408486f087bb013c026901b27a640121edc3d5038604047868eb501be0f7480f8159082e0f6a1eec0df029201b40788027092a1bc402493ea87ab3ad40808f0d020a3da40a481c300da03c40178089010a03341ea901d07b6407c24a86f1009e065c80d92d720450f6e75a8149278a04047868d1f1a42070c0838eb5007201b401693490a3a406c26184e909c6013c96e93e920461b8c25590e1087e1ddc2d983da87ab03340a4806d01e2039c72980490de2125424b901f0aea40820e1c1011e1a00bc68f8d2107de0f7480d81c320320fec80f84e707c904060178d1f1a42040480d81c320320f541fd83f9203e40749e093a320450f56080901b07aa1c467cd864d881600bc0ce93bf20450f566908d1f0202406c0e190191d6a407c24a83d48953031472943d58282012c03680f10de2102c0668f9b01be12a20e1c40b004e008400c802d005e070c2d1914503f20b8c34a92e70cf1040675a802f07ba040480f83d50b7f40641f5c41107d515be06d901c87ab132c0a0804b007201b4013802d073212542b792cd05d607e42c883b70eda1ccc3bb83d50dd515be265804b00da009c38187090eee45ac1eac3d5019a02f49f54101820215bc80c44a988c640721eec3f507e2407c0809018821303449f54101882e00b401781c30b4607e417184a90fcd01b6016821d00e2042478693e7202208a41188fef204a16fc20584170822406c80f901902023ad403682eb066207e42c883dc82034f9c8088231204a08a47f78223200a08740168d1f1a4204022dfd3e7202208c481282291fde088c802821d005a347c690864d020304042df82168c9b4f9c8088223200a0874016864d042d0f7624a839907ba1c441db464da7ce40441148fef046240941119005005a087432685bf095604247868d1f1a423e6c9f88679021a4fba9f8c1091e1a042c9f7c1911ed14fb60c88f9a8c9b00bc9f3901104523fbc11890250c9a070c80c8eb5044640140848f0d05d60b8c87085c1203601b480f856f8aee3e6c810819d204610ac2b7901c8c9b4f9c9f682e30c994fb60108019005a009c8a293e7202208c481282291fde08740fc84ab0b464f1425e527d805a096410944a9882200bc690815f0ef24af49f284a9062649f42d185f6a74706747cd47198e320702036c4cb00e201b4966849527454d169a281c0a7cf04247868f9b03360e3c80b53e582be0d2a9dac3d9276a0eda9e9c5c1042d4f3e01393eca75b06748114779a78a1de29a1c1f5269607e23bcc15f082e147217fc40b07c9042610e82ff2022055c08442ff81fa3ad417f808d02b2407c9f28f9a85ff08c4812821d005a088c80282170b82406c01782291fde347c69085bf25ba4eb434a81c320320e6417585b301fa3ad4038806d01e20bfc80f8495022e1c0c3bb83d9098604ea17fc02f04523fbc11890251a3e348410e802d0446401410b85bf25ba4eb434a81c32032105c28e821d09860bfc808810982120d2a17fc0fd1d6a01c4036821d01e200b468f8d21044608a411890051fde409410b85c10b7e16cc80d92dd07324eb41ec82eb26861de2084c157279e042468f8d2127a6401410f8fef05fe1ab409d53d3820a3da410e802d04263e6c9f0819527a6394a9e7c21d005a4f3c812822527cd4f3e10e80271a3e34849e792dd0d2617dc0448f9b27db4f849f5c0c71ca54f3e07e81051ed2041c32f830f1f36055c0cb93cf09e2408a9f4c109005a4b7417f84aaa7cf085c80253e5829a00bc9ef80f1022a1c1438d806903814f8e72993e18332064c78681051ed14f7e244849527bb0efc80c53db873e10141df53d987e60f529ebc54d27ab11e429d53d3854e405a9e8d2bb1ca54f3e0c8813b1e194f3620483e4a78b4f142b89022a7971c6c0e053c981fa04e29e2c513278a3e6a9e3c3e520354f160cb819d1e1a4edc7b453c388f214da7c8c04f1f210c1600c802101210ba60e782e8802f005c00f809085ff0c1417f86788017460400552c5a58a04629e0c413277f137c1f253bd85fe07e2183c2450bed0c060938301060e19e2051c14925b1028605080a30c414eee01c81c10e361c7438286ef000e04520e1c41103854cf6119933c8de300e437853b9807205341ff86f0a76f056494453b58e661de29d9c3a307894ec607580a3016d4ebe07a82f30225469e20585c1234d0ec620883b0a75b168418a53ab8dda1d4c19f53a9809a0fdc2da86ed0e5e082a9d3c14d09264e9608a93a3a19e14329d0c10522014e7e114831d067d4e7610f81c503c54e6e122823d0b55000e3bd916b00060f528f7c40523dd4e661508215005203129cbc03d07f645aa3e0c4cb197d1ece2cb87b30f814e560529122a71f18749c74c8fa6fa33ec69782f5191d4e4e0688c7ea723422436a538f851a4adc145538d8c8233b29c5cc89271305346774bf98bae2fe29bdc18319814db62c5937b076a4db29bdc5df0ba60ed46004b278b12162c5918b270bae2c929bcd3791aea0fe46c25195a6f64654685529785ea4a5a9c3c1510292)) (q (ReplayFast.packedGroup 6 0x4d4429b8539090e4e8e2138032890b1214212853495bf10842a28adf24114e7e0f481d4a7330b7c8eb53978bbe1eec3d492f50856190a9c7c425084e4d44019811b03154d8e33b8534a6930c2c6738285266b05fc29d530d8d921f4e8b687d2a60b09741435301a55a4d3a354c5d30d514bf61b5868905b24674812d1fb0ff2180481252e78d92444493b52d78a9647d2346c68d0bbe4aba0ddc6370aca03040dd86d8a57b4c3432247b38ba21ecc95e52cd87064abc94c934e9ebb0dbc12482b7213e3d7439bc737100947ee8fd86d2a5931a2434c934f0bbe203c406880b0f761e943fd85970d760bbc364509da5be45b484e52bd8ba21aa21b4c2d906d24c02959c2c9156d2fe62ef8bf8a55f0cd434f86baa54f05249dd464d88ee1932952c22527510c060ad83008007013c00150d78c1a435a950c14b2591485e2b99216a16f1a9485b44e58d0e1392147c699051d129e2b184a68373158c0dc52978c6a4c12328c5fd0ca1492e355924a86b315741ac47398c5a1ce294ac62926691e0e0a587828ef310343bc528182964eba93ec21f252d495e072939896bf15445af52158ae648528e3c543238d3ad60ac8eb48deb103437a524d847a4ef2913c15527910ec611f83b0a44308e49e952118c1a4e3a3eec6310fb9483620392d6a3cb08ec94a51b581aa4a9a8d6c0e1254946262b2924c8f971a843e547bf8d421efa14fc235053d08ce11992fc89e710142795179881e4d8a5bac69316e943d60e590f4a1df101487750e38086438a85bc379216e4412847c583211e44fa870c199033a398a479c8f326691c461718710a1ab47ec99a50c1829a4e9283dc55b244d41d688788050d95409685d8354a03715642935019848245e2802c63b0b913fbe11d81f49d6b13a409c4e858d2216ba6e7c4130a39348635685ca979f07d492b81f684c7098c15491b48fcf039c8de47e181ea053495047df81ca47823c1c2f302311de602280eb01221d6e01283c08e831d0438f40ad81d602da055c0ad01561882389c1a11c211c4617080328deb16941e0464da19612ec25c922109f505e63ef8179006516fe2108545086516f6361920c8b3f475c86a856f82e605bc89144ef81ca1f82272c5472421137e20e84328957101c1f342b385662f3c2ad8c10856715842ab8bd485570acc30c82aa853318b414c44a783721c5c40990c0883f158c20f43c390021eec2cc43ad8b1a16241e141bb875a06ea20fd27703720eb638a8810861303041c38e70860b1a9c28191e4851f19f4999416d849e1f3209ace8520f6110483a411582820c22086d16b0f42143a084c10d075901b60368f9a820310fc9ec406d80da021c9e7406d80da03fc07e8f6927da3c32036c16d022a04048128135203e100c0848eb500da3e6c1479019092a4eea147c1051ed2100c03680f1051e1bc402781972036408c27791ee851f100c01c806d094e101480d804f263905b67cd80d101ae0a3a08ac101204a04d480f840302123ad403680f1005e3c34025816d2032125437881150986132c80d83e5080e0c1480e428fa7a2373a08ac1150e1a1dbc201850c82db3c340258101204a04d480f840302123ad401c806d083e3e6c255828f02d912ae20184a7009600e4036840d203a12a606f931c894f00bc9ef441f805e130c265901b080a0f921cec76b00e50a3e06f90f0826b3e6c09a901b081200bc1f284e709be4eb478641c3820a061a09acf9b026a05b680e802727c215d47294135821204048128eb5007201b47cd80df1f224622084c1c31d69040675a81c3026a04047f78eb500420064084901f082e3e6c0b6809101c64f8a0b6cf9b082e01b4078802d02b2057c786901105e6044c38187090e161bd43938753273e405c0b68213054e4f8a0b6d005235a4aca084ceb5021200bc0b680f100da0a3c80e93b9060b037c7cd428f820204d475a8109005e05b41828027016e03c408a87090e4e01b420a828f20324e5c1ee828704b20e721eec4150c4617ea1cec0271f360344254428f805e0f042c8859b051d0c1603680f1019a03ac9dc901c851f3fbc0368269050e078493e81c5200905b624483dc826b3ad40848dcf051e05b420f901f029a0c14078806d005e129c09a839d0de20fd49e3430580da03c41f784150ade1bc209acdcf051e3ad40b6841f203e199433184a7060a04d408791bd1ca64f847cd44a781e2053408a8709021201b401780cd272e167c80c441f805e105c95e9019083e3c340a0806d0e223e6c80d83f1255d107e20b810900da03c4010801902b2024406681c30de20fc480d93c52691070e0a48f9a82db3ad468f8d2102da05040a6814b1e1a407c80881c325b905b66e7816d019a0e760678e53004e031a0b6cdcf051e03c475a81150e121bf438187130e1e04240808fef007201b40138021003200b40178d1d1a3e348437883ef094e14049dc83fb07ea406480d83bf0782451425d859b0a7e12ac96e86791e1a042c7b493d3012e401405881c504de1b7c20f843325021e0c3ad839d08de11cc09987d302d9129e75a828f021203c403686f107de00bc80f84e520320efc253818e89cb0fbc0178d1f1a420fc480d84e525ba3e6c3268f0c8aeb039c06344ab8b7a0f9a147ceb5005e1224147901f07bb125480c83db88220efa147c4891d6a00bc20b828f2042) (ReplayFast.packedGroup 6 0x2daa6cc17728ce062c1b3802129b153960bb9467031a0d9c03a80b6a9c7041c09e54e18aa2492a83ad07506a952f61b690752475471e8e38798a8e3150c2fe52f183e651c22fed4bd0bfa4bc436347498e924faaa66c617055d4546a6685630f3645429a4d47126915166340833506d64b7c98687ff0c0a5162a2ec6810d8e48c440087ff0f761e94a2e52f78bbe4bdaa6fc5472989435631490d4a9bb1d1417b465186d61942a6dd2ef027950ce3409432a9b301dc09354d7810a0b4a918c58124624822947d28f0ffd535619a9458a9a71a04a5654c38592530a987c0af086d194619a837905b61a64987865128b142f61bc82db0a6a14ec2a88163217a1b52a68c74d0649533e2eb869f221a1e942dc831b0d7553362b1924a84a310743218251089149563ff87f9230a449492a54cb8d3e140c9f5831d09a544463639111224151a612f9468a9930dbc8fd54af8c6a52baa63c48b2309531631488f28f9f093c3e754c384b24be2a60c5fd0db1517634085df28b952fe125836d293a45b41aa436385ce0d8a85ed0a306b942ae3038603217a42aaa5ed1850ffe1b1aa5dc37705b605aca1754b98bae16daa5bc69922c942d685a915ca96b0e1c36954b386fe0da23e7c639083a1f3aa30c42328c152c63118314a95f1b4ca56c80b0ff64802a55c619051552a6340850b067a1af29d1c485274614d2a53c175084e14f2a52c6350aca1b42a51c62f0b7552861648394a04b0dfc1b582d9204a4b7aa4fc5d7289a4524322549d86da4a7aa4dc2d924624b7aa4cc18b031e027c0be5257846a495aa4bc37b21395256330858921c60c32a49c315055d524695d82aea2a320348a8548f8c3e1094213938300655236125930ca91745b48bb43dba7e60f6aa44c61f0a75521e02180410625521619783b50d021dd43ca92651012075c35b830b0222127aa41cf9d1e1e066472a548183fe4332a3fc555240551f6844934ea8f718a48fd52f1a5e21fe2987c759261d1976328865d230a443c987c80d261d19463028650a8f31574901547782ee4902a3ac48f0ffd51ce7398f3103323f229f0c0af05094ce69f09338a7e7011402185b087b74fcc1ed5471850a0614185546f865e4faaa19c467286549262339248a4db05dc1309244a383075c8e047478b0649b2358c7950d0e160440483b5230a1ac424c44ed8e8e2012087c057235e13b408750bf85b61a1c85f546d8806043232cc6050cb20d5285fc467217d51ae228857ca8d308449de5467807e01040c453d18a864f4226fc3b509bd4a0e3559282a8cb173c1d585a8a6870eac9a1429b809a012414d5449876a512224dc57d0316140424d5463883a1ec2a30c6390f61517e2a3845520ad42fe35590bea8bb1ae424692f4a8b7015402b85cca80b189ca024215811e0852881c55b2205516634f82d7091d515e0bb9398a8ab058c84854538fd6065c8ad45b98c4e175c34d85b8a6b3152ca2942dd864e0cac16e804d26b20822a29c1772625514601e80370875513e01c803d093951362eb869b0d7550360b5940ca86f160ca1b544b88aa137aa24c49d2516044405781868c7f0ed43458581084215043dd87850f62202431f84328937044424d4d3b892634ea945c5412515511e3498b75248607cc93191cf2736104414280b521cd1fa634087e8a7d71a049f554458c5650f2a21c3b525e9510634e86ba8fd31a743f44ddf9bbe10ac6ee543f811a022c2fd543d88aa190aa1dc62b0bbe0ed422a92f7a5ea4bdc32154398c0646129e0c5c727821732a1bc6a7230950d62e7924284b70b8412d54338a06126aa18c0ff024d50be3d587af230a443c302835c891f1a0424747eb8a821faaa16c0b303194e7e7f58e4b03663bf212dc25b273d50ae308861f05194fee2c4862316ea4feca105429a5760632a13c25f04220752a12c043007e0a128a3c17d01fe063a1a8c35123090f6e8a383db0b55508e0d08e54a4931a74924542196ea0f6c921541f805e05f2931c69324c5411e142817f06153786823842d1bc149d634f9274a83b107421c541b81d202daa0ccfa51eaa06a4774541782fe0c0c14254159dee06cc7224fbd9c763bb40d98fbc9cd7391c77c81b31fcd1c4e73587131e5139ae0ce81991cd5504e8708fb31dd606cc71c50e1a1c23c840d08e0ea8233a2c75481b31bf5369e6e28d950366369aa07c2d705f15036234855b084614aa8b0c62b22c1502e2ad915aa81306847065407a06e067478a54058bae1912895c26122950996132912b22693da681181971ed1500e28e857c8fd711a421085288e930c9c3a487eaa803177c97a93ffa5ee19129fec63b0b9947668ec8137023e0c3a9fdc3a10c414fe61d083c4a7ef18b432253f5831e03a48d553f383da00ca9f8c3a1077d4fbe2a59312a7db40ac75b849320514fae34e85030d794fa62e781d70b554f9e0ae8126a7c7177c9e953e180ae0f8c019477d8efa1f5a9efd1bd05554f760ac8138a7a7175c61b53d188d214a29e7cc3117c6154c61153c997c230bc2a98c20a78f1a6c31385d70b72478c35d53c58b56425c2d843058d020c12898d15d08da155489853c1881617ea9dfc37716b94ef631d82ad25fe171a9ddc5cf0c894ebe8e980cb014e44d29d6d3270276055418753a98c021b4a9d2c6990d4a2d6a29cc6850b2d14de2a58487890a)))) (q (q (q (ReplayFast.packedGroup 6 0xd341b388110e2a4284406874d101e1ea4314869f05b605b41ae860504aa094c8c2939708ca1a7c5848bef12ca2ad44b0930f210214d45f3855108e211bc0988bc10dc20c9c0df91610e860cdc06982c08eb319f426b8379298a14fc9a7880b0ff64b7c97890d5069a0d9c50a8a5110aa058c1a9818d262602bc5278a470abe2934529869306f24d3c40787a90f1e1e14314869f083a1d6422a908f0b9e112421a8a5507920eac89d85a90cd2184485e4a4d8cfa531450fd34f101e2206314939690ab294429f8379269e202c850880d0e9a203c3d4878f0c521a7c16d816d06ba281c3028607230a11949cb8a530d261d642e785d714aa21541e493db0b52184429a855129b2291a42ad005261607fc1968a4e8eb3190c22a8a468dff0ad48b0452188aa190c21a85cf2685135e33e8a5706f21a7c16d84d70a42153c1a687590d2a04940c5816302da1bfc12c82c925f22fa4a4c802f08fa472237fc54f024a063c05a803f1582220497585190a360e2c16786ff01211d662a7946906d619f41bc869f05b62c74461847923522bfc407880d101615943dd874d0ff61d6412c82c90d8e293408e8a1f10aa188c0f5828b291e4cd250fc2852576287a42acb25083a075c42a8599017210ac3c84a4d8a9e11e446088c30316063c95d8a1f10aa1a440f584bf07764d4250fc2592212339c157908103fe0cb458a4855964a075c18a8597219a2caa3accaff0c6a0de41a68a850716093c06090bd084e31da26bca570a9e51a41b592f10cfa0de434f82db143e52b40928a5f0316058c26b875914cd135e2a781250316058ca568a5f10aa216434f92eb149a4e3c280855f101a2044098841f0e9a1e6c3d28715064e06fc26b86b906720cdc06883f72639472625d84bf0a320f023acc46d0aaa1d64a179025a4e614aa63bc0cb18ee518a5f4c54908f24bac98785710a692f0e348812502424e6c1a54b0d878212fa52bca5706f21a7c16d85fc94af2fa41a683670d3e2fcc919946925e2152c1b58a57161a2f0c92181f316ea508440685cf0822472421287a50d7614ec85e832f049e4acc8234be986f21a7c16d8be90bfb19f4290c54524b61b1c2fe85210ff2422485d902497d34bc4a76867f0b020d341b383790d3e0b6c5f9897112da295ca3492fd0a962c345e1880f101a20443a691850e2a1194a788ab7261e42f429a908104aa094c1a9855117d2498420f846f08e21c6619381bf0db60ce4068871897870de43698635178553c612794eb29df106c85e54ed869a0d9c5fd52f186da51a23f2c7a50fc94bb692181f316ea173c20886bb065e0c2c97692f0a9d718dc12787b08fcb160433f87e529d54abe34192ae8e571dbc39554eba5ea4c641d58501096d4c6633f9318a9d3103c25f54e181220d2c05a81f3050947368e686d8a9a30eac25f54c18cfe165aa57c259050d52b62a794ac8fdf0f2c3f754ad88ee204e28992228ebb443c409875d0dce11b42aa86d90bfe14aaa42c4f90d5a43ba3acd10f10261d64236855529824612a34c69f28d1482e9058116a8d319f488253a98bae1f729c7d34f0da618d45264343838a0d0c0f151a9a69e1b4c31a8afea2a318d42af86d8a20b0de4364910523f54536356863b0b8d417e043808506950c0e181818ea04b4ea41ae4aad81fe4f9a328c11f069205821b3c3670ca2417c1bc869f0d02151c92d856517a119461b38aad204a194482fc68106f246a2328c3790ca251a2812c367155a0de482d868129be152c16d8379297e1a7c3408489131e264452f9025090a14dc12d81ff2842151c9008c150ffe5214a6850258aa252b48a64aad955a0de434f8681204a537c2a3925b0aca2bfa556c3790d3e1a04a6f82db06f252fc2b3854b262642040b19151261e0e2c82f8aad02db18dc0b6505f8aca151c82f530f8c22187c9c186170592339c7c481e9271d4546a578a4ca0b70e148a8436786ce416c1c2930ea9a71b1c3ff87a50d76452488e505b86ce416c987d4d31751126e24d818d08a24c3aa69c5430d021b1c3fc912528162e3282dc69f29a6416aa67c6b90c861404a355285856e4a1282dcba509a22e221b3c36720b51d2634f833505ae1d22a65d24b18314c6e12e931aa93f1ab427c5469a2a22c521b3c4890a960d9aa2fc627293d4e8e2eb87bea0b71a04244854b20b60dcc1c28bbb1262151c90088010ffe1eec3d487950f361e94a679443176e2ec49d18ba108ce50cc9f594cb02220cbc19a8551072a2bd4242942127e94e8e49a893106e6152c989847f0ace1ab40b893a3171a0e0431594691549416e2a5868120b60e3ca748bbb126224d42a3920110021ffc3dd87850f521e543cd87a528862ec4a2f8ba127d650cc19a811115ea0c2c0f694e1090d517e49a8933125e152c34f84892626159c840817102ea2e342428611083618ac22a916107b6190c21b8af50bd617a406c833529524c747d851a9a95a4d3a82dc54b29d22eec2a38fc90a8e46a45d085030262416c9128f30a353151c2b39081171a417ca2f81a1235239caa74d4e929a7534c9a754e98d3e1a0490087f921121b4c31a8b88a50f0cd494343db8d260f6aa38c46928e144163fc86012176441213dc249056e09ea985c63b2615539e34f85030aae459aa6cc4550891519e2a3925a86cf05dca33836729b2063400f80752732) (ReplayFast.packedGroup 6 0x1bc245dc4210f610d0e10f8342916f19d4a4a48a78d464542451c68b24c9227e35094a291371a1c90048098d162022427c41720b9073e0e7924c909701349684749868e1d22416c2c9295d20a604385fa8fdf0524378475f8a8e42fa05ec41d08aa18ac2268449017a02fc3f74759881e14723a4c23f061512362a3848c8e3304c43a446ff811a20a232bc193253513562eb85d31649123624686570d02059434f82db069a1b1c3ff84d508ce3084a2e94bd28b230645318b192986490c55e838b0b9e18b4a6944d58f4a1e6c3ca854b0d021a7c16d9231230a513c67886ff0a0650cc9f587e90932361c0a4833707fa15ec6c080df263a013c02584d48dff152c32b868102ca0d3460c8377297a51646b28a630e322c6232bc3770cae1b042a590810c22106c30f86170ace43a40b1875902e2121423f94a70d02059416d875f297e45bc1b58b03119e232c511943b24024d4459488010dfe1f92414c08508c51f960f58ce68ebf185c30f86110cae1b04244816505b652fc3f285470d02059434f82db28ba1b1c3af87f921761eda3f2d3fb10ce0f6a3afcac9261e29ba3acc6810912059416d83772402151ca5f9459100229d459987bb0f0a4fec3af8c388dff1ea437f47438c4e190a32bc547091b059432b848d0b02309c4de89b90d021a7c36387ff0ff21e9485d87432476516453592ed16411d0e34086c70ff242ec0b28581184e0d341bb923b28b235945358b210e33530c1c5448d8a8e0b6c340869f02ca195c61786c70ffe46143d288010f0a51746138719091a512c5ea471982ca1a7c35e86b9066a173c590924314d62f54125862b28c51b8611793108dbb0b6c8cd46578a8611a4340869f05b61b1c3ff87f9230a4494301816b27a117f612783548937058c24d45a9880643c22d0c1ff229914861cf83c089af42848979024877f1a449a543bd8c52190a1d1c40d077d0cb62328657065a1ec21cdc63528c50cb630394ee84ab049492181f316ea0c2c208834706920b3ca70420983c20bea0b6c54f215d059616d837902ca1a7c2fe416586f2135c9a7880b0ff6059433e90d5298a4b7c104832d02da0d4c311854f02c6062c5e1811d024a063405980af0d224fcc1bc934f101e1ea43148255116a0e6c21486430b9e16a42d583bb23e50e6e3488379269e203c3d487850c520d9c22a8afa86cf190ca32843484ab153c0c5811d0242049431187a90e760d3423c853b026e106c30f86170f6209541b38287072a07ac1c58f89291d0956148838b072a32ac69882b5063e0a5a0b6c165065a135c1048379269e202c3fd92df0cfa4284406869f05b605b41ae82470c0a181c12a8253230a18a49a7880f0f52215434886230f0a0e6c54082c9050e0a2c0f581f1015e148457d43a18d2212fc25d83bd226d0e6e314934f101e1ea442a86910c464fcc4088715101a1d343c2869f06ce0a1c14581eb03e202bc290889f1136228429b85510ace2be4238841f026211bc38c4367856a0b248b08a7c865b135c0b28379269e202c3fd92df0cfa43542a7880f0d3e0cb40b1835303160494090811d149a058c2a7862906f22c6c23c93c3262642f457e81370aa22c4c20d946308aa04c43c8819319410cb626b816504120de49a7880b0ff64b7c978867d0a9e428440687a50d3e0b6c0b6835d0c0a181c12a8253230a11941968695024a488c0c5818f2392140428c851b007e02d401286bd059e024419781ef208d0cb634f8a4d269e203c3d4878f0c5222dc45d8a8315fa11548b085650c8611243c885cf0bd6175c1e4839b01a60b04591930b0e7e0cb4589420986f24d3c40587fb25be4bc433e90d50a9e203c314820906ce058c1a9818d03160494090811d143211e4989853b142604dc50b93b128c611540988cb086cf1a442a78379269e202c850880d0f4a1a7c16d816d06ba1814303825504a646142328367024a488c0c5818f097e140401f809f07761af405b832f00ea1c441874367a69e203c3d4878f0c5220a44168a03142611548b085650c8611243c885cf0bd6175c1e4839b01a60b0450e930b0e7e285c196c4710db908261bc934f10161fec96f92f10cfa153c406874d101e1eec34f82db06ce1a54a5681250fca29740c5884b109e0cb40b18379269e202c850880d0f4a1a7c16d816d06ba181412a8253230a1194911850108e211bc35e86b90dc20cdc2eb872f04110d9e5268a1a82cb0d341b3837909ae4d3c40587fb0cfa531496f853f0eb21d0c2d08163031a062c05780b50cfa0de486a83530b22531429f934f101e1ea4314869f02ca490c5ba9421023e173c01283a1074644b432190bd0bde10a48478bf082cb19f41bc90d506a6058ca62853f269e202c3fd92df101e1ea43c286290d3e2c1c45188a726262c140b28af68b430de49a7880b2142203c3d4878f0f0a18a416d816d06ba091c30385a110ab490c97f92f88b43188c3148a7f05920a1c1458af703d607c4057856508aa148432184490cbe16842eb83c923f22c2a3a1c67d09ae0de4a62853f069a0d9c9a7880f0c521d0c0b1818d015e4e5c33e837921aa0d4c0b194c50a7e4d3c40787a90f0a18a434f8bef12ca25849898be7178205962af946308aa10742c285870c861e4421a85e901360edc3b681650db51d0e3ac867d09ae0de4a62853f269e202c3fd92df25e2)) (q (ReplayFast.packedGroup 6 0x10e426f81d701b60ea421985010aee126424f8ecf08d605249a24433838e30842b389d709be11442a5857c8753071c34986950cc613cc9fc83c5078e0ea44bc8c2084af477484641c78cf602f434c853d13ae0ed42a3889b0ffe1e543d2825710021eec45188090bce17943c28b5b08e615443cb86630aca071c01d84390866036c4a4917c84af142c35e814b093d071e20d916281331e143dd8581076a1074a318809114610e40e384a70bce02640ef872504ad2f065a481651705139628184e48f2f11cc2ae84730f2e2f04239856515522ed429e4bc1a47a11cc5e0856517052f0623980bd02ca1e5e2b28b4889cb0ed444d879709c92d6ea218b4fa322226a55bc383298914f62398695156e11cc2a880bd0d2a15945a281650a7a2dfa59bc5df28792ade2ae8565177d2a9e2bd8fde9103151c59c4473910202f434c867b28ce11ca440c473170e02f434c88810da218d431b8385166e48f45464a558a9605dca44924492f3198c32f92fa910302f40b289d71102177c0974881817a11cc1bf869913ae20249c887b48ed3053c0e09169067d11ce33d80bd0d3211cc0b2837f24b61b5440780bd13ae1a544408b5888e702f44eb84730d2a2e5ca5b86290bbe203c40587bb0f521fec97a864308564822354c2bf057a4eaa239c979017a275c34c8695247a11cc90383730daa203c3548881156d1aa62398665049a02f434c8473240e0dcc36a880f0c6e02f44eb86950a8a4e5c5f94473a47a02f44eb834d0d32160434a82eb0cf62a9c503926f070e18dc407880b23f61f148978a290d522d3c52883710ec61da4523878f28c211cc1238a5488e7108c060907b0a564974236847324a12d3e41e883f25ad2a9e3328aa722aa14fca724aa78a8a1a5491e89d70b022acc9378249101e0e6c5df4979817a1a644eb86950cf6482492d87f9070e4224a52923d154d248634c94b725324c621a9c55b06a518fe8108e69052a402a303ca9306f22a8a253c607124111c636b86d50c0245c2237c24f28c10d4e845854323950cb6407926e84a711a41da8541093902f631f8bc10d2a2d3c6038bf50c5231dc05e93a50d2a2e644eb897712f61b4c40587fb241214fc8fa40bd98ee2f0434a8b4f180e18a44eb863f17ea25e44ba85810cf6198c5ad93a5298a4a5486a82db0a7e203c406836d230a1e3c3d494f10e9a29641968ab904a60d4c9878bc52102159422a8beb0c8604c4253847108de178c193814f017931de5e08695169e0dfc1c38bfb15712d3e6558bc10cf631dc5a7837f070e2e2c91e8aae969f151c31488f3169d34c615d845f0c8d32ae5e08565178231dc4eb8cab0e57151c1da872b113533c61c392849963132c0df4cab8c522e1c36886a5169d31de5ef889b0ff242245e0918916f1300e351947e8c7f2f0434a863f22662f1231fc54313ae2f04175867b215a2f7c31492090ff242248ae863e980318a436b429984920adc14c4bf988d22fe25fdd23d17312fe62a1932c97e3092c1b6930c97df155c8c9472ba23e512a31fc7ff0f2a20043c287bb0a8611a41da863f11462024945849d0932071c2f185e104de05340ef872b0a1d2f064eb8c3f0d2a302c2a383b5113620043c28bc097d305ac3f54bc1a8962f8a3a1c5d10e852e56234944893af275c3498b710d26275c5ca8baf18761a9434a8bfd06f2226c3fc90890da618d45ed4b958d26275c61d89d70d2648f45638695176a2ff25c9c6a528f12ad6352910493af1a544eb869317fe2d5c5ca8ab52286203c39d816517260e0c3328bc10aca2fec9428a53049a445c5f74b958d2a1a4c4eb8b570d26275c34a8bff02ca48f45c94aab858e1cf4396837093af275c34c889b0ff242245558b158c6e52d2555c89b0ff2422458a89d70d321a4c5558373172a2a7ca3b9479157d2aae34c86d30c6a2aaa5cac37f13ad2c5691e8693162a275c3498be90ff242245ca4be98cf648025cacb95269d2f9e205823f0bf5275e3498aff13ae058c3f58177184d2f7611981ef2781275e349889b15fe2dcc4eb89d30ffe1e6c5ee8c2704ca15442b394ca97bb1fe4892940b17b91fae3f58bc3a1fa226a5dbd48b29392ed65c39142976700e401e849e8a7b19943318177226a187c29e4baba3ba226a5d1cb8729492e561bf838516792e1e4058b6f8ff6226a592c69b0bae4caa58acbad091a2dba2dcc5b926461b1a589c6350ab21b42585c37f070a2d02584c699255a52da57fcb73091a2ec257ec62b0c5a2ac2577cbfb180e174c6004a3f97f2300a490c26f0871004e0098b9511361fe48448b87176e529434c8bb4923f18a42b186a30da105f6052817c80272edc5da8bb315fa52dc00991171745004e5db8bb3176a2bf4a5b880b0ff6248448f86290cfa1b1c29f801315de427c51f8b87101e1ea43c78785083a11548b093970c8611341178bab018202fc98886910c460d9a009c4790d8252b497581250d2a05b428c8571097e05d424286af21b61c440094afd976e15945c34af98aca454a57bc4c30ad12af6118931c95071a8c8b24a7f88f2152429a4a7d8d321b42533c6910b55298e207804500a2039480c4a5f829a03d49054a5d824a1a541894a57a9ba1ffa52ac1632489293e2ab91b6949b049434a921a943b11b42a990de943714e48c89208942b0eac08884be92cb462c9c0496181e6) (ReplayFast.packedGroup 6 0x30f45be820515a143f606b931ca19b433467550e9a1d2100c2008d7ea1d34a8c6c650df87ee0fd46c650dd8b1216349af50cd99b216d467a43c38d0a0f0c90450bf87fa100c6b750bd9a024e7468b50b38b16163c99f50a78b1616341f34d878b12162c6c38bfea14724144f482051115423e9b28c888ee31dc467a4d818c3a19d46c0508b95c60dac5a15081980a08145ae50798b1616242f8444394ee29142218a5a977316242c78bb8a0bb31642178d6ca04b463c1b7836d15e9167e30a861b0cea183457a88cf0b3e288a80dc5890b1a0f1280cc887111615ba805ccbf0322334a7fecc4919ba09cc66a486790ce218c2b7425784ae1aea7c4c29519b13b3e059828c9d070eac25e48a38846228a163c22d01ba0b1a734c58b0b1a139c1f44be7895e2f9a722c36f232d361e60285d3181536062b791348ee31dc466a4d659a160bbc6ae4cb78cea0c4430e85890c1a163c330830d25de1f7489180b3051530b62c4858b185932ae33a8661061d31de114931c980f163c2c68c06987f18b43138aca985b2ca42e88b2e983f03743b44bdf8b162f7a60dcd851b2611146434c07a6a242ca5f3c40f07592f7e5ef85df0ba230f25efc5890b164f4c61d4bb9847607da5d1cc1b1b212de667a938d19b92d3e33985890b1a198420784bb078925966748c59199e035c0a48964966f0a2c598d2ef0166448a592c10527292b362a88ade94fb0bc41798ffc94e70b5c192489fa1fe449c44f4a5588da4aaa4f8c67d0bae4c8436349ef946e159452249eda0fe3a1c220907893d724d4486892900ea01ec23184550ae2014402985651d023d1c0cc8aa693af19f45924979883a4a5a1e8c63514f9059e1e8935902cd13fe029805709fd229e4a589470065204e16b8335091d059e1e881670edf158c2b28bca82cf15444fc89f502cd1bf62a493c287a32eec2b28b8883770e1c0dd435d863e082a1acc0fd248d0d5e82f839482d30e141c38a9282cf05dc132410d82ae4a2200acb7906ae30b461f855d13de27ac1c286a517be4624211880d10161d343cd912f06b2301c0868c1f08da04c48b38a1d0a56136429f816302ce05a41e890af16620b5c34484d907ea0c9c3f191750b0e14443b7801486b330fc5ef86350d4a0e141ab8c2d0aba4732086cc07295a301c289847709860d645dc8c3f17be462440587fb225e203c3c78357185a108c31a855d13de27ac598835d0dfa1b3c0b18a7323ae153c1b2866505ce2b3425d818d018241ec92392bb1d06113c72380df07e638740a3928d02190d761ab854518590d6661f8bdf2312202c89786350d4a0e141ab8c2d02d60b6ca06835906ba301c60f94ad06d62cc236ac36d04960df4365c6370749196612082d28c03151436343578a9630fc3008567183e1a8c5ef86350daa2ee4349880b21420dfc365835714e645dc453816302da2cc21abc6010daa2ee4365847906ae0dac598857124450d5e61f86010ace307c3518bdf0c6a1b545dc8693101642844068745101e0dfc36584790cb20d5c0b1853b02da062c20d8b31022253ac16c8acd0d120bf416481d719cd0d5e1ab8b788dab27c44f691f48d97301c2a38c3f0c02159c5ef86cb177227c44f692d68d97307c6038467246618d4351837f0d262034405874d0d960dac59880bd16f20b6c09887e3064e32dc19794da8d971fec91986ca8c0325e40b18c3f13e227b40bb853717720dfc36a8c1f08fe2f7c2b28601101642843fd90a711360dac603881316611b5661f837f0ac61a8c36a880d10161d3485087fb214e43741b58a731662096c0ff875d16f125e661f93132786307c6038bdf12ab1a8c5d1475d86ee48b236cc1931ce918068a98bde86bb1554236875d09ae0d7440586010db1252689f91270f95229e1b490a3114d228e2ad8526900f16043d6919c8eab034498e435b8eaa0d6a3f8c58b0b1217da369d1690381193e44d919111450e9640383a50c9e4ae21d2c6d30c92201a1bcc37925290bfe2e685c7074a0bfa3eec23f03ed1e5e7338fb703323c92392c3bb097d17fe89290890a4e14942ff86530db11bf6211901a8d63157488b92708d2b027c019469386fe159436c4311817a010c02083108bcf02f416f9487236114f62e68be70b8d142e8b685fc89e7188ca2344e59c8a06c477b43b3876617942ca44998ba61f72137c46d02d614aa0e3d16d233903ee2c087cf0fae09b205ec9d70d2a071c13780bd181203ec29f920910021ea45e3826d8c562cda07dc695038e09bc05e8c0913ae03ec2c0867b0cc62f1c20e862b166e1f6c3ec87d70eea1e943fd87d129821b1c846826d03ae151452d8bf714aa2e6c3e78abb261e0b24840934917da0cbca204443891a0db451a43a98b021fc2137c9d701f62d3c40442538ffe226a07dc0bd13ae177c0e3867b05d61a5460480fb185e0ea45f040fb8a8a179c2f2858108d20ed444d87eb10021ffc3fc87bb0f0a1e5489288a30d6216fc94582530932513c8ad80fb01b6025c0a684e502261c2437e89550162110c137946289cb0ed4234854111361fac40087ff0f761e143ca86b10b7e4a2c129849901f6036c0a691b289bf12345b644a7891a2d4224fcb7b091a2eea239c69d23cd11ae2a590808867030422543a98a8e10744eb83b5017a0bac33d92092876139440087ff0f761e143ca88091146))) (q (q (ReplayFast.packedGroup 6 0xfbc85f83f70e0f39a46b546338cea198418792b68b3f03cc8d9434f9aca34fa18ec0d101ba31ba156c61d0c1a3b3a10dc5d30ba2005208bc1170c660c7410d83730c3a18341bb8381154a0ab41a782c9050d0d3e08b821b063a18cc1bb8af50b3e0cd45de431d822e0dcc30e867521310ab630a861d0b16431495b82ac84371cfc2c5858f0436045c319834f06360c7465280530e0e2b2c3ee8d128e0f18cc1c08116869f1ecc0eb861d022e0dcc1b0858b0b1e1cfc10d834f0c66343c8a8870713a22ee2383c73f0b12162c30e811706e60d84319858f04360d3c687915115922b2c433914d0e0d219e2c5873f0b1e086c1a78d0f214632da3d9c34f0cea1984186473f822e0dcc1a786150c3a19d42c586610e7e0ab4862830c8e7f045c1b9834f05921cfa3b4c64522361b222cfca450b122ec41a7858f03f6167c57a473f8c2a187433a8661116e0c345dc82ac8e0f34fc18d8d1a8c672dec38385e50b162ddc39f8a950c6616245b982b5069e19d433085d10c8a1f6c3ec87750ff614e48ce81d7061a422a39fc707069e19d433082c9146a2ee42f2830d211616245b9834f0cea198418687b28e0f162c5bb858916e62df42e987070ed234ac08b83730c2a18741568d1b05262a52383d0c50e0d045e2c481170b162df42f8873e8ed31da4383c58916e60d3c30e86750c1a198438347b3a32e2b8a3b4c905069e32dc9b3473f8b16045c5bb858916e6174c4808905069e35a469f83911aba34ac67a822d01ba36045a1836b0ed11c1e143830d146a391457145fd8b16163c11a82168bab0c4446543318082163c2c680a501fe00ca0e3c58b0b1e08e410b4117838e1ecc4338d43069e34bc2fe8117066243ec6c04331869e0cc469785fd11963602198c6751a5e162c330830d061e43144f24117869e19d433089d51952045c1ac830e822f0e4468f811701a6036463a92bb18a9045e1a78d2f0662275465483911a3e08b42c48b290d0a2bd408b873f291a0b0208bc34f1a5e0e4468f822d06b2324c0a588cd119216243a787070baa1bbc1a28d5d07de12343f88117011603c409b45d591922ca42ea86ee93ab0cc41a78d2f0cea16242c5858f0cc2012c18f81451a26085c10d82a72186431410e823918ea347c1868d5d01a623245948c2d0baa4742198c34f1a5e17f42c5858f06622754689821704360a9c86190c5011631d468f8cff191e477c65481a519964d5462a8273012a4c424eac34f1a5e0bac2c4858f063e32a44ea8137011605540fc937c93ab0bac1a78d2f0b12162c2c7858d01fa4df49b381f91aba023c2da83e71a9517f602980550bf9219e4ea81c70c2a1874306858b14e248444ff82c910ce0a1a4ffc61d0cea2a241b589ff154929c630e8675204a2a444ffd019226927563d981c7069e19d4330830d13aa1f762c785890cc20d3c33a830d14e207dc04787dd17722cc42c58661069e19d418690c5061e0c4430a861d0b1a36049778aa522460abc052835907ce27fc59b819121992cde6528cbf0b6a32ba598c34f0cc219d41868a7103ae0c3c2c4836d14de04943278a5a94e319841a78675061a075c30e860d13a2279c14549ff998a327c18f8cc693cf19d41888661166127462c4858b056a0b245648acf224e30fc4e849d58b16431430a861d0b12163c03c8051111607dc16482ae93a34ffc29c47b38b16071c565834f0cea19843d98d2f13a2275418788b713cb0d642fe49d58b1629c42c48c370b1e07ec8cb8b2e93a3162c30a861d0c1a0b24143828b10cf4314a4847b38b1619d4548801313ca27a41a7861d0c1a19841b6836b14e22cbc1648b368b3f077467d41c7838e162c2c78291043616244e882051a2a0e442cf8bb113aa1a140eb87b31775167e6898d0d0c3a19d489a859f13ce313413a886693cf344c1a78d0f0cea16242c7866113ce05fc18781fb144609c467b459f8cea187489a834f1a1e183413493830516279c33a861d226a0d3c330859f02fe486a4f3c17f191927460e3858b13d227946c080128bfb32a418f8d128bcb187433a921e838f071c1a6858b0b1e0a4410d820513a1071e2f282db0b16163c148821b0b1230dc84e8b2f13fe279c0e385fc93cf162c4f39081091a30f24ffc58b13d20d3c68d8d15072232da4f3c34f0b160dac69149d5869e187433a860d0cc2344c143830d204927461c58d148bcb162c2c7829104360d3c2c48bdf1b0e343c68a82310722343466c8d1301ba053c2f289d113f630ec4ff85d5223d27462e985dd13a2275488f45e597be16242c589e313ce30dc61e85e5223f0db48414d8785220d3c2c58205223e12346c3909d1a472cbc0928caa869f42cc1c7915522760d3c1ba8d231a290d3e1a7861507261874859838f055a449a8a6c5d315a144ee1a786750c3a0e3c84c85890b162ec400985d31779348e8aa86750c3a0e3c84c8615072642cc156858b229a45446a1838f0b1618541c9861d21660ab433a9099229a45548a88d23052a31e4102913b0c1a0db45389361051545561a785890b162dcc5bb85d316f945461ba913aa29b0d3c30a83930c3a42cc1c782ad0b12162c5658ac90ba6447a89dc013040a2a921a7c6750c3a0e3c84c8615072642cc15690791a3635746958d6905262a9454a834f0646334c89bd1db197d449e2c4858b15962b3c2e88ac8a23f) (ReplayFast.packedGroup 6 0x297a005c03904d2100430e860d18920a2c06d800b0f6617d466c470f848a439a07bc58b26d62c9a008c00701ee0042383c22104ea0a5498847038b12163434ac40f078117de6c284411af903de2c590ef19d6110407b4011800e162c00890ef19d512d6525836d17090046003801101ed0f0e24483c4842f05044b041338b12162c88540f78b1216349af8cec8023001c80d8007079217dc2c4858b0b1e16341e0808f002203dc5eb4011800e04cc67984b5191212248bc85f719ea33bc06a8049002103de10b90cc8023053401c83f30d0a48241e187ff04564ee4039801101f203dc3b583d7286e4f622fbc5890b1a4c1a2bfcd89099632e224ec46709390ece1b58a3682670f2400383b30265133e572836d14250fa633985890b1a19841e283c1081e12ea099ccc1026610bc6244133808a163c2c683e926a2151409943e98b12162c03d807900aa25142fb90cc8267338c1628ca3127e15bc5c1836d06d606c45248afb026633921d9c53f0ce616342c483c50cc20f0420784bb19c614fc339861b02c614ec30e8675226a15145c1812506d62bea19fc58b21dd0cc66c78d79099e32e2183cd7b060e131c2648cae860f35dc2678cb4858b014c0828694800f33a40038307199d001e1628ce9000e32540078c7b034215cc6b942c5858a35c40038c950662333c0bf905c866333a4183c73d02c60634162c007192a33a40c08ccf032e15b46b942938cce19cc029805709f5071e07e912282670e3c4f3400f80a20cc2003c007052634d4088822d045234943198d00800f0b146b682931a6a052c0038cad01e615fc0898709001e1c9c383400f81e6012c6b682931a6a052c01c858b0b1a1c0c384870f22d60fbc9bc83f31ad60fa42618133063e071c68b4007858a35b41498d35029600e40298307067e1c2439f800718f6012437587230766340417992810226333c078800f03be1a544b28c588d2b163c2c6803f0d290ece1628d6d0e7e0c1c149800718f6044433a8661061e0a4c08886331a4a012469a814b007216242c7831526ce07ec68b8d7504d234a2003c33f0e12014c1498d350296001c6808043164a333c07a83b30225001e19f87090ea634941628d6d0e7e0c1c02982931a6a052c01c82f32502044c6678007001e2c94375803f0e46316413981de8ea7014c1498d35029604443198d0105e64a040898ccf01e22c9403f81368e7f037c674433f858a35b4393833f0e0f038406a87dd1a4a31ec68b86f3846a17d61509138867f0b146b68307052634d40a5803922d6013c02680491ad6345c63d833f011e102420591391ade35d415086b71a4a190400a433f80720b146b68307052634d40a5916b009e429c6b5430787de0ffc1f987071add0b161498307058a333c07a82931a6a0cfc0a580390b1a15fc089870919d217d469280dd032e06440c98d73195a31ec90680e7018e35ac013804f026e44048b5935321bd17d614981110c660b1466780f51a6a052c2bf81130e161d4c3848727067e162c1a290790bfa35d485e80b18bbe2caa04bc09701b202c22bfc293076634d2162cce9058a03444e843b385e2351a19fc5890b1608741188d75082a17d2162c2931a6a052c16281c0860f044465542c5852634d42bf871d058a340418382eb067d0c1e1498d35022218cc692822d029600e42c4858b0b1e16349b381f91aea023c7c88306867f0a4c69a81110afe0b1468086331a4a08b438e874f0e361c140a58039022604641a2833f000e03cc07c80f70d3e1a043778cad0fc6142439f87ed0d710b1638e874f0e361c8c382814b007208a4179878302260d1419f8007001e03e407b869f0d021bbc0f186f30f6a0eca149c2c5052633a41c78d5f033e27424eac095016127463f38c7a92cb09dc6a3486785464782149cce9199e05246a380f505261c1408982eb05ea4d5c680473da576064c63d42c585261c8c01c90b31a2e01343ee873d1a4a0884674814913a20a4414a8c7b26c227548598d170e7a3494110804d058a00e462c886712c9275639e8d252166345c01c804d05261c8c3ee822119d205244e8829518f60a448e949d19ada29c416291d090cf16242c7826904e64ad4680473d85261c8c8598d170fba460439e8c7b13a2316404a80b104d22ee44338d0093a3163c2c491e51a0242cc68b82930e461c146a382f524fa09a4a0d809f199e03d44ea81128e7b0a4c39190b31a2e1f744e8873c93cb0bd408949d180a2090414991810b12163c021935703ee4794175826918b2002c9bf8141199e2c94656473d85261c8c8598d171a021cf462c88679a8e09dc93e473d80ba1cf46a347dd9ada16242c780e101aa036c6928c7b18b2479402e8d471a021cf6134927c858b0fbc1624293a1660a4a183c3e71ad50a4e68b8293195a05044e8804d00720c1c04480cd0dd60b140738866858b16242c582c4860f0a4c3ee8cac85270a4c6af8307071a3492183c9e51a2e088468b804d007216242c589d50dd60fbc39f83071ae90b1618393788527345c1498d170e7a0e4c692822113fe35b407082c514e316242c586410be235d24ffcd1707263494110804d0072162c8638d750e7e275437589e581ba33a24eac14919d10a4e14983931a49274611290791ae91f763ee886798f6066467447dd99d206448de8cce8f67013411286ea8e7f)) (q (ReplayFast.packedGroup 6 0x3cea10ac0051b66436405480590c46012470f90d90a423cec10a92db1e8d0856002842d1b650016002804926c2387a0efc23908164ba2054c407080a3d1c02dc42d1e750016794804d1e12012470f82a11e2e00140248e1f04d209d402e8db2800b012470f804d1e120a8478b8291000a016c98892bb1b65029e202852080b3012470f804d1e12436465e8cbb00b2039c7a380a7054a0a9c1548f330c42469c7a98009025e0e144fb40a78092387c02c80e71e8e038c6d980e51e2e021c0268f0921b2084c10c823303a2170478082891ea609cc004885880b3012470f804d1e12436465e8059014d002600486411e2d029e062802b0052029c05490e5042a0f9a02cc0491c3e01347848cbd1976098c0634009809a3c240248e1f197632f486c82a3009a3c240248e1f054208d407282d300120e4c7904009850636cc0248e1f04d2001402c805b25c2013478490d9001232f465d82a304d20a047948f0105de077a151c2a124ae170c277429fa59e4a020e3c295058104ce2a790ca8227177c314869922ca203c1478b090f764c5a064c16515cd01a62158cec80cf10241f3400f81ae03440339377188601a462287e7001d01a606b806702264ddc0998c6101a2310c3798c4d0e06316c2da80c900a22c9403440c9800e16242c580431382164c625406981ae019c623806701ae044c0688c4326ee01a40ca8c5680d30a8c06440678226037c066829f0df6014404e86f31a9e3464033806919a20c740ca8d6280d3163c2c491e51a0a4d5464b927d04d202da033c0df053e163c089858923ca341437d86f31a320714028803f013a448c078806700d2033439087270e12071c65992bf058a0c7c6b1838d1a6d071e6a7803f038e279464b42c580d2033419192be853f163c08980d10b164aec209829f18f21cf4162819518c91cf663c819b18c5104e06892bb08261c0c63e8007022604cc643858f0b124794634859318da16d41c98c81190e16242c58c710d6e30d2209c413019a118a381c58b0b1a12aa18ec2a3018904ce20a81328227044c95d831c801703740e04007800e1c0c00546f198fe0664659469587e645aa2fbc1190e0a4f2a2bfc5890b1e30748f2919487d3039443343c581e204e2005c0070016153c80d43c3845e089c1168d0b26e234fa1d9c24522590d3e9138cb2867f16242c585df0bae270a0e3c053038d002e00385890b1a4c1c00542ad83821d04160400b800e4374005411381ba035c62740f782a2050c65a400f8322311a005c00b000e43a41a78113001e1bec1f480f7190231a419f83c281ef002c003834f02260ab402286730b12163407b8151028635fc6838cb500a6301c86d8405078a35dc91184411aa6360425a87b503ba0eca07bc3e90016001c1a78113001e1bec07b90e90ea615fc115822f072633e22bfc007069e044c2bf8049263a002a2bfc03b0d2a1ecc0bf8cc287d3002c00780f7190e1d4c6698199226d0f0e0a8803b0f810ab602285890b1a0f141e083e900f604741569122875b15fc6bc400f800e16242c683c500a2001c02286730cc212ec08e800f075a448a07bc007069e044c1e180f6869f023c86d41138ce616242c7858d022607e207bc00b0df617dc874800701ee321c6388c69046200ec98e833f809e0cfc63e40f78e7a002c2fb875301ee1bc41a78cc305de332a1a7d0e9001617dc37d873d0ea61bc407b804902fe0d3c3d98abc8de334dc69e8cc702fe10bc62845f782a215be0a78d3881ef012439e800b0df643a400380450c3a1624306858d0ea61cfc0bf828d01ee0f0403d8405180e15bc3d986f10f6a17dc3e0c22b26391ed62678afb0a8a355a378cd051a061bc467f47b3807600dc62547538326002a39fc19906b2327a39ec3e9000d1bee06f93928de311042674695807200ec64543c3800e436c5a780070b1216341e183c48beb36343e08d7c8787003c028858d0b1e001c022811d00660eb604e818c8227488c1e240f78ce619d42c4858f0cc2488c18683ad011e07da058cfc31826175c2e98c148023162c59380b101ed002e003801118ce16242c6930721ba33b40058051008a0f0c6798113224610bc04e8c48878716242c69374822716242c6811d0789002e67a8ced080232240898c4901b617d4005814b029a337c5318cee8017002c66a86f319b207140268cf5045600ec02285890b1a1bac382869519820f0c96c46958de633640728051014a2c94651884b0646219c67245f599da044c62480db191233d4200800b19aa08ac01d8051008a18743068b791ffa0a2442c85f5164a328c2c4858d0786085a2fac85918923224660937f0df6062437791792711044e64485890b1a044c0a6869519dd044e028858d0b1e011404e803301e232246768cf50016335411585f501c233743798cd9038a1bc408987090e4e077c134805c8de30e4c6c545f58bea01442c6858f008a027401980f1191233d46768401001633541158589078a122437845f58b121634027921919d5002e39e83e90e7a002c66f8cf521ba16242c78be7001e33bc35b85f523ca063239eccf50016337c86e85890b1a45e467786b70bea4dd431945f596f20052005ccf521ba33b420085890b1e163411e935726e207dc1758c8900721c0c677814d07d2002c8f283c507823374244840526f603841178ceb009e) (ReplayFast.packedGroup 6 0x261a00dd12111a9006600c801d097a19f410c801b013223640b28911247a229484f836f03ba0cd416b8a568133006c10c80190132120c468824b293a20042c0839b11a9120e04c801b043248f444781dd0c9d026600d85810432006425e869902ca0c6c04c889506ca05dc2414099a47a12f400c81651212006425e86990432006c2c0831b02ca00741488635233e226c04c8800890722c4268889c8637427c1b7833505ae51d200dc219003212f433e8699003a01fc022808109de1ffc3d285090696006c4b188e911720cd41b785c10d79006e28484ef0ff242ec10c8019097a006c0b294b3111d006e28484ef0ff242243ff87a50e9a0c6c00c84bd0cfa00740218045003616bc2d6865f0cc6199430584830b4a13bc3ff87a5003212f433e86990b8e1af419a85c28b8f08641b7808100fe14241a584ef0ffe006425e867d0d3201142e085c3952223422e0c745066a0b5c24782f9092a34ca241c69911b225a4452896f0b8e0cd416b94b703fe1af42a883290a0204a426484f912b1006e28484ef0ffe1e9400c84bd0cfa1a6400e85cf0d72006c28188d9255e229200dc4ef0ffe1e9425e867d00321a642e786b90a021aec3fc908910021ea418d807f0036170419a88d111de237413083890d5a23d431494b7277a154491084828b8313bc25e80190a121fe484485a5911e23041c2934e8a1313bc3ff87a510021ea410c8019097a19f434c801d0086011417580bd247a16942d785cf0d761ae428489250c52190c22a89088a13054c01a816511b2205c47a85090c521aa432245a592c623a4246891c89df086425e867d003a1b1c364836d0baa12f433e82190d8e427c00e85c1114a0d942a1817711610c6e10c8019097a19f434c801d0082010c2c1831b101e203440587c50f4a1fec84f86c70d920db42d284ef0f961aec35c832f0616223c4528317298d0c6e10c8019097a19f400e913f06361b1c364836d0b86175691e919e8b87006410c909f070a223a2d2c8b9247a247218dc019097a086434c801d0ffe0c6c2eb84ef138d0c6e00c84bd0d32529418d44ef8b06010c02285cf0bae16bc05e88f512de23041b7881286371ffc3d288010f8a006425e913f0cfa1a6435d87cb0636235210cc01d09de086441e44ef89de086400c84bd0d320d940bb9479108913be25e8019043220dc0b28830897b12f410c885c897b00744bb8687003212f447d86a5220a24b42778ae1136113be47d801d12ee006435284d1129d12f61b7836d118a48f44964289808200fc0c7401d8a9e13bc144867b017a007425e85c10ff2422434881df0b49170684f86c906da22522d2c01904d2169431a841d2242245c4c3824b1056201a2d2c0191212059446a44bd851219945484311856243e415542898b821024277801d0cfa1694144909f211a22c41b6923d12350a262e084090032007434c8041008a1ffc3d286b90d76140419784bd0cee0c4414445a5803219f434c8041008a18043ff87a50b4a1ae22e0c5b10812007402180450b9e3a1420980192266151452a89388b63010402284770a2612f2150c54908f200fc021942b054214d2277c0190086011427786910b62188c2048845226620ea277c019003a1a642e0821910ae211442685df0a9213bc41d81df224221022e0c5c30b82086442645c3803244cc4a345c18082011400c801d0b221696280854f0971164633f869926320aa63f687fb0c0100762a78019008201140ef8995003a273434884bf002a11e43148263136100762c881df132a0aa400c801d0102020c00a85fb129e0f9420e8455252e47e44ef42638842151489840a98152098a17bc33505ae0bda296c04b238913be33f8041008a203440587a50ff61ae490485010a7e12e2209c9a90bbe267a12bc67d05ea0bcc12b4019803201040228413119602f427787c3137113be209801913ea27f433e85210c021ffc3d284ef0d3e2402277c8cb017a010402286b90d76140419784bd0cee1752209c01913ea27f433e8521082626e430087ff0f4a13ba290c07f00fa010c02280810106173c2ef8e8522f513be29089fc882700644fe867d0086011420986c70ffe1e942778e850b9e1486957890089df27f433e89f508261b1c40087a913a609b44a9441388f227d44fe807d008200fc0228081010614fc25f869113a617ec4a984630bbe115483384311be9102e2c091868813010402287c2880f06b40d28efa864739240d48e08858b3e0c17a8fa88583010402280bd062219dc25f42a980820114152c65f0cd212fa151cf5b25223bba150c041007e14b40bb818685071a1c5fc401980320a0a144c8e311620cd44d8401993fa25fc03f8041008602040418901247a0d2c46583350032266428e85031fea3b0417a903c8033010401f818f003215b4144401980fe006409b4289952219ac33b857709f10a0e480897f13fa12344984281a2f6157c4a042639306157c49e423597561fa210cc2c9284908562a781df8082011428984b8815315742ab899880b70dfc1b591fa80b3158c2b2893a801315742b2893e800b012470f90d9000a3d1c07384e0800b00147a9800903bd001605480051b6601642cd805a83bf02a410a80051b66016442c842d1e76169478082771e5102a610a80051b66013478490d921c6077c7808f53001227242c980a90a42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f631c8943007a00dca6189bf10ae1ef43c3841d086a11544ec463993ba276443e894313c618f434c84551286217440787bb10ae26fc3d483870aca030431c87910c86106c2e791132486004ca4b88bc90bb15948944859806e00f4a0e4857807600f43428598909b20841b680131097153441b427b806e00ec13d484584420c7c17892a0803300646c04255803209521d0c0190741210600c933884cb0064132410f8032043a29bc0190a6d20f600c93f4890f0064243483b80324b5a388c0190e2105e600c8178906f00648fa483180324d42415c0192409209e00c91ae903f00648d542cf80320b3a40bc0192289204e00c90d08067006401940918032024210ac813042a40cc2169030842b10c410a48139bae37542158dd2900f10b46d847e384ea09c46e546078c0e0e0c1be8b408fbb19cca6880068fab19cc334866f0cc64d023e9c0e506ad1a560278694861b068418643538d0e0d4a03ec45500f90bfe30b82fe8d2718d434947cb8aae48a22dcc67d0b711f0e16f8040863b039418e47c18c522bf23dac0bd243516f605e85bc8f6702f49774313817a0c4a187c0bd061d001602580048f1b02f48ec47538d0e51c239fc68325991cf605e93ac8e4f1a0c93a47218cfe4bca384c69926011bee9b680068d2b037c34a46f38ff64b7a36ec1770fa91b2e0c98e1c8d531ab4a2d465ba96e468497a45d580ae01440298e0908823bca2e1c19f03623bd20e3c2210cb6071a277cdc31fba10b47e84449870a0dfc545441382a2053c35e44098d324c54a5243a9885e36721bccdad085e3cda186c05700a60664171cf4108823d1a160c19f0336387a155c05700a23f7c72484411fad0aa6082931f23c10a8627192248513001c62b842d1ac5025e13a80968503051c87842518112021c2fc40a98b6e1e3422440838cfa1a1c5fa408187f21004830407f8c561ea43c7845504a101f620e862b089101161648043a4ce0aac87a9108808302f4186403f817a0b8c1894035871e483a00dd0571bd210b482a4019815202f400c82d5290d006602086850032006c01a804510d2093c1d480450036010c1b6803f1061011600d807d06da011203ec07d003612340218289007e153c41e407d806a006c02180410d0a006444188fb049e0dd483a836d007e2172022c01b008246743fc90bb0dba104a00dc281003624c2021d259015101061408041125a0a0400c804110da0114054891d16ea20dc0218925056e18b405e85af0b9e234433e869f223a4af429f919f065e0b02020c0a9003601fc03e80450102020c0208b7522f5010605480bd0082010c02282a1109a16bc41885cf10ba19f434f848d107a0c2c19784090d760aa442242a186da0de427787d9054223d436e910f100a148625e86c8854302a405e801b00fe01f404080830c5a0adc150917a89df42843fd86dd0d9219f447d437981520064022887b16ea209c1bc836d003221a43e9836d0032423444144bd8cfa0052140c4bd0151077e72582951f2d00fe01f804307260a12054c01b13ea254c27780a910021ffc3c787a503be25fc140801b09de27d44a980a910021ea429089fd003600644438043008a173c2ef89d30b5a188c8b082b710c5148600d86890032221c31685c32239077e00d86890032221c0ef85491372115483d41df8036010402281df097227f44cc85010a421a7435c40a989de010401f80a90b8f1a2436345c3856a0adca1288628b630dd484e45a5833e06c47744591870204c478783931e3513be00d88ca8827006c00c88868503150c14089b887530dec83a43798032093c12588268543010c02293bb0b5d0856217902e803b0dac150401b87520e1c00e84bd06f21a2410a82810035085610a85452266531446a401b8036085431488e312ba151c47943a98036085400c887111361fe484483a91802159443743a980320e14434401d803600641d4887111361fe4844801c8753006c10a83a91222467c4688687156d0ea61be801b075223640b289768753085431486871136151c3fc88f321124d3c47d43798036085444788a50d0e537a150c37d0b49007600c821510da0de4434401b8036007433d86c7006b14fc144401d803608543148041007e102400e8263006a1b1c054c53f031d00d633e89b0803b10242d889830c0219f44ca401b842a1fe4844801d0cf6192434485b10812445401a837d0036245c25e88aa8037450c00d4035842a18a400c887504c621da00ec7f92112010402280a90d220ea401a85490972077c280801d132a44844a7401d8ff242243ff87a5042a01fc03e808101061a64a5b9319003900d63ff87a510021ea424482150c52006401a88771362207c15084130d32130c32286430d721aec15c82bb08ba054c87843a981521a442a782150c52098c02080450972077c28089950b22261a054c7f92112085431485b108120a8413180a913290a863fc9089042a26c4054c0a9296d0856277896f054208544c742a1803221fc31b84ef12de098c4d484090d22251c4e382a1083a448442b83a9101d170634c86bc8b4b093c36543a586da0e92277c4ef003221a447d85098d322e1c58a44ef80322ed443f44d1817a42c225ec0bd2331102e16b840a89072f0c8ad439b8c520e144794281808200fc10cc54b031d085e31486448133012c10b401d8502) (ReplayFast.packedGroup 6 0x3f12086c5f702320494244854f295a12e446a864102da0bac08691ef071e249447d8ef51fa643ac7ed80f309964302492cea31d92066c74748d58a9e04940c785f7124a153c911847d08f6049425c94ad02320bac244816d013e24448f7810d11aa0e3c47d88ec92230154488492581ba03847f048ed9d5623b474a491d8092385a434c27310d1246e06980d91b2917de2a785f6922f06840cc8f5292231c4401981cb062524260d081991d2524060cc8db2829b05340a08ef691d3050c0a88e9091b306640cf8e8c91ab434c7f28fd907ea23523d9c19b1c411de60cc819f1e691d4612d80b3102d17de2bd8125031e062c04f9223097219dc23d840d015a0f5693183c08233153c1ea812511d2190408c8ebf05d612247d691b911dd0f56092818f024a02f492f830b031619dc04f9223097e02b428d81ef24861de208cc54f11d217dc92f867707aa488c24482eb045e23640a581250616190415a94ad02da0e542bd914f1dea046418f80d31f26390c15382328bef0f5447486410bed1c2e20187508bef497c33b81250a9e3a8c2bd922287ab0374474822f024a497c18585f700961eca08cc11901321c2c2f483d491c7066c6ff47b38cd6053c175854f0da6238c2eb85e9263a09f42e290f50b9517de0a780dd05d612242fb925f0cee1ecc4748641024a153ca5692230a3604e42bd8e8e91d30494175848911d23ed476288fb81ba23be0a485f691d30494175848911d223bc0a2822d11f6236408a831f0e0a3e5c38d800a91f708b47598eab063e307a477c16d11de23d609288f38a9e063a477c2eb11de052c24481190e0a1c6c92f86770306488c9d0800b1df9238e02b88e291df1ecc0928e95295a04f2476c19b1d9523a692f8055024a0c2c87a866b218a17142a788e3824a063c0c58677024a02f40c1809f097e0e7c38848dd8f6604da46cc14b258e046246aceab01323bf2468cbc117a5169e24493da8967169c25983c6919709fca0d48c5918a232c11782212011232e4629003044a4052462c223046208b480348c19f8e39c40cc8f2e917b1ab427d48b9980252dc0b44205866a081442c433986720c9c0a386bc916338ec7ac81a51dd922ae76c8f5b033238aa452c8a5035606540d38e08914b0a8c0c981911c25101e19184070322065c70f4323914a101c19148a59c463b440d98f66913b06cc7ca465981d2196244ac36d049642941aa452588da155c292488f84b218862c486230c410e9612583a4910f092c1b690b689e72dd492191cf09e610441a482ce839b07340fa4883825e0cd400a44078326101a43fc08b29ad21f67128f5503323b4a43dc129234606440cc8e3290ef3f3c2188dc090eb0b6416d8ae290e30ffc28840e581ca02422d1c5a3261121be02a823901211b4e118814f0da60d12436c27710d3164c0f048678112023c1694863870a0e1c53c437b87020dec1c38b4290bb2a941c28a8a90b31a9419248539dca066471a485196860b5c57a454d870e2812213c38714f51096344836b1569087e2128427006507865378a2f10a2087c52981e114ca153441b8a3d02ca29b210fca6f145e1a944288a6d02ca28f441d947914c907865379133149507160e2821f03c24b3c08a484d845a4c72410c22f21e11e0633c84b70756001a2dbc69d221a1e943a385b7098a1ae237fcda90332365a33fc67f0eea1e942cb86bb03ae0cbc02046e3866a1a7c35e46cd94320db45754693a9d212ea31eca4d071e0d82081d3d50a76040c0934639806e03648b5448780aa072c24345bb8072052406e86e286fb0df4949449d884218042a2932e84a70adc9fb4207806e00f46f88ddd0d6e37b2032c40d01d6118a031c40d08c5018637f857c80bf107422a8434800703a4169400184fa12744fd89930d4200044ba86390f024224a52894c8003094c343862f0d42000402f806100ca018c2a386c722822ecc40087f90a1e1e143e290890f461e8442c872f000616ec58a8385040d127613e863d12ea1a1c4a689fb224220343ca849c84a71e54129463d929a1a9c31e8781224a1b3450e89af0a92422441186928d9b4224411853f0a8a26bc349c83712561a4c4fd463d883a00dc01e843508aa005231cc639135e159c01b803d0a92144c53f841b28d610d231cc037007a10e621085450871127601e80390a8e12721a9c2df006a473a13ec9430d9a1fe48448353134618e413e86491626278a31cc63910a60db41b78867002509f636688010e6a18e44298037007609f4125801310ba1b3401d87ff0e8a00e431e88bc86a71b34400873506a6259c31c8853104200dc01d854d109a09f4125883700251b361a989670c72214c36689a3109a218c36446cd8c72214c434801306da151436648698c72214c84f886790ba22f2431c67d13b921761a98967295a262c52682df024a250c01c923d06924ebc43e88ed027603040988df886a718e442988210d0e0d4c1b6801310ba1b1c29f8543106e268a42ec63910a60d4c1b68013128620843fc9125281620ec4d1435390ba22f431c8853128600dc01d929f10021cd413e824b0492004c43e926d06a6268a42ec6870c72214c01d803906de427c3ff87450c7b0bf416b88ec8c7318e431e801310af48f43dec38906ca01143c3c7d3237918f601d80390c7a22f4344836b05b20bf43a287ff25bd)) (q (ReplayFast.packedGroup 6 0x1d24067438d871a502478b4447888e39fa471c8e32831277e7d38f19033239724eec42f085636f24b0c7110625246e6d781991b3d1d6625787588427489c05041d183a2084a43dcf8918cd1d2606e891a819b03343a4411990f625840c9811892c338c40c88e18926338fc49881930322385243ec87d12c2064c0c88e0c92c338dc0d28ee890f73bd472181a51ec11b2e4b0887b0d96468a4eccf7d03223d3a4ccc19b033e3842422c0f31089258e77c81b11c8d19c633886411331245e48b896293a7027c05b49d1a0463e6c0ce8f0c9347268c7df49cd8e220c3a4e3d07f033a3d1248ec04b1239270e20793f0938301ec03b851c937f0224042851c937323143ad86ee91b300f401b88d892c321ec77148a592c222944714925890a00aa471c925033a06447b848b99172238c7f6822b202926c612180e4851b183430e828c935311e42428b0c93473e6c3208fb8933f184491549999b8e3f842178fe8932b182ca554725902e1c924c9cced085a3122392c6910e4a00ca4c7c6912581262e1b58a2489ab13542ef8b22930f0dbc4c1c36b148525fe7ef8e43088e3f4a4bbc36b06de28da4bac1a3034239ba4b2c6890d910fc682f91bc81af035c4b240818bb2020483983f120cd25be7a28daf08623cda4b4c19b033239ba48ec04f123925064b489409173238c45c49698286053c78586411e45236646c8dd292cf162c2f88b7881af037406b496581ae038406c8dc0805700aca0f49639d120674710496192c206440cb8f5292c33b9c0ce8f7e914b190445247718ee23ff40f0495d800e0a146278d1f1a5621b467c49539c96254c77e495982fe0282047c08f0695254e0d88fcc81030fcc04045d98bc217a42ec8c3485473a2c75081b11bf5028605082a2929f11f423c94989283050c0a78f1c858b05fc162493d834e3d62452c8a50322065c7a3475180961d42498ce2d03323b6a496c1a11c0d170e70c85c31e5924ae06f8401263922967bd819d1dbd1d6e025875a819b037406642a38546229471181b11da11d2647680cc858b0b143a449259da6065c78b48f58322066c0ce8f78855b037415646719dea19c472148ed81c22492471c22f044e08b44558ff891b337c43208dea9173213c455c21d269a2312427c22904623fca3eecf990c823ed23b4c22905e624aa3adc04f009a3c123a8c04d0092382a162c2c505e20bcc7c247499d3e3a741778e988e173c8c0cc8e648dff397c0cd8e0e8def130c8f746bf9f3e3db40c88f10807f153c01f466f84621c2a2f1cee103363dda2edc6ff1b7112fe1fc83b683ef17ac2f185db1869039602880e481c7088c7c740a1914a22ac0cf819b1c0d00fe092803f0142490c07186bf031d04361bb8a9481c715ec09280a1061600fc921810d017a0bac244818f031602d425f94ad0a36146494480e30122033401291c9078219dc92f866f03ed0c2e0f78347061512fe092827f097d1afe0598125244612e423d847d12220f0403d8750897f02f4189830b0cee057c251c4bf0d261d6c04840db847609041854017802e02da06bc0db01ae037c6ea40db9b72036c7cf40cf894638dc0678db881ab1afc06a86f68b23164472140d581b603546ca46f79b82033c72146bf81ae037c0688d9e814302840438125103d028609280a1031d19c60d98fde8b23170c7e2438d8332067472d41f79d7a3aec2158eb881c701440718090819b46d48d68e56814304940c5809f03ee028408682eb091252b428c851b25120e3404880cd01d2038c1c785910cdf23bc71b8ee9036243220fbc125017a0c2c92f867705c212fc0fb83bb1282207a32cc8d911c637e22cec34724bd166e71b8ee903663e922c8ce9b11b237f2251c0d701a2365a050d2230cee049425c818f03160c4c04f838d0142022440f438d824a24c2050c47b102e07b41e0403f8b9e0434092803f125a19bc28086f7109e0cbc5ba926303e60954251866b1272516c30c86170c4a44241c680a10a6a1544a56805310aa1f5c84488b9120a222c2c8899a814321543ed87a5014219f435f40a192a2280489989b4807f19bc0508125031e196401f40ab8cfa1da2050c92d082e049405e87490bf617e405584bf0cee0c4c2ce81ed014102ae4968417024a1d242fc863b0bf602f43ee83b10b360c4c49e8671015623d2337c125017a497c185867711d9028633986690cde18ec49c8817014202ae0558188929b467434292a8928f3a8c74781991c01250e18f93aa928301d4388493d8cd619c42fd85f9077618ec49c80a10e2124e631d945a91eb19ac208945b0e220e7c1dd91ed0b99043608688f4829b05240a6492b82964b141a2410d821a24ac15a854f007d24960698e42807f049449686f7109e00fc49281f303da05b404f8817126301d440f403f824a02f4189803f0cd619dc17084bf0776062c04f803300ea516c884881e925b049491184b90cee0ec4189492b821a049492f830b0cee153c492c125017a23b61d884be91ab0fcc83b45f780ae1014048411983323b7a086c54f215e04642fb810d11da249432094ad0ae22a9c4958ef5036a2352495c119021a057c9444925a7423bf42b88feb036a0e3c7e648ed823217dc175848911da190449288fb024a3a3c092819b071e3b22492d1db023123b608c82eb0912476c47d8119024a0e3c47648d5871e) (ReplayFast.packedGroup 6 0xb0c98e82ad009a343243dcc4516562fe4003803d10f64dbc98e4be799c6332c0c98c74963f001c01e800f26392bbe2c4858b15dd21ee43d82c396562f9c5fc858912ce2c7c1618cdc860f0c1c4c4486d800e16246c98c5f10da3422628cc51000d2ad655a8231044a343a55acd3f0446346a434cce518f2064c66647e38cea1624020895d21ee21a43f1864114910a3614680070b122ad2434c0070b12315467f88691ab93146248849719312f3e00383ab0c1a163c11e8bce988b003c67680e119b92626003858912b60ed44c44a55800e00f498e8992828f001c6a7842d18a903de07b81468adf29542b78cee97f3001c1fc83fb1afd2cae9c3938a963f001c1d5908e956b33546718c4910da33d252ac15302a2337a0a3ccef028e328a3f8c04d00963292071c22d01c516ae03d80790fe113c62d583c089d713c427585bc927b00dc3374461829e11823c9c81709751c2e2c8864112a511860a281531ded069652a84611c72069477544618326064470743f38e163ed21ebc3f307ae1e4c230423984722ad449e8eec92631b2c498842b02311de673b87791f99023e046808e95d73b5c0cc8e28956b066c0ca8ed684733edc79281911ee9074611c81d0882342e420884b891ab10041ff88d4951b2cc45958ab51f5d137e26f8ba893c729a415b8ac291db23b4552487b90f63372331ca8d152d18c6318814f13c518c67d8814b1d4d13e623b84fa829b18c40a644478cbe198c27c4445888a111a51ecaeb163d111621f84451cf525fe51e897e829b05345fc81471d15310e6228c4320fa0ff48314207840e0002622c3ff1889313e7ed86b71fc1312e7d086b71f4d2cc60a88b30894f129c5c64c479c6e19047254c4587f210048344c4387f6100c8334c3f87fe43c2287c3ff0a1d071e06981c692e311e425d496da6d20052161c97112da0b0a575cb0715d6123456d46e38d061b8a42ec85d14b529b62368a6c979730fc2ac8555179530fe5e8855f1819307e3518c1e986f059c92d4c1f8d4a307a1abc67d186d0b461688356986f1a2459a44df89be30c25facbf502ca2d5261ad1e328992a2e12f8a8a985b19f435c4c1f8d322d825a2c6990d462e7a558c6870cfa2e62253cbe3094e2f1a557c16516892a365588aaf02ca2a32108c63b0422173260ed4c31875305622a897881530f4c05447818cce1e023dfc67d0c521b2499988010ffe1f143d285d70f7e131c35c4c138d12526a5dac6ab05b64612107c20f25a5213e4278a371ff2089c80a4b27964e2ed47e54c0797823d6c0da8ed08e0f02543834bf98c6205347524be78cc219cc7418006946f08bc51b47818cc219d4339878087d70e7c1f541f5847a07d22f1c5e31ec63f1c0d38ef6939b1ed401589cc911f223c12c935a8df3036411682750df2025a0e6d33d03992c9e5da8b2697bf12e420690b89597104443744e5959613925eec8db0262256a36ccbdd032a1b625eecf79033e38d25dacbb511ea3b940d18ed8978737047dc82751f3d2ade01b8ab704f92f060d481af1ddd2ee6465827f00523fba5dac19503223cca5d9c193032238422f1d2370bc52eae4848e04920337144808da296f339d479981991f952d3e361838905922a441ca8285133e265444781ce94a708b4156496394a6258ca394b378f3e21c24a0c94126392cc60a381531dd52cae0a781431e3d2c9e7b381a71df52c961388b239c9e3c040cc8f8a956f36dc55b8dc68fdf03cc3f74b0d8cd212da24fc49f00290abe1578b0c905302244144b13946a0ddc5224b0da47e04ba157c385025d07360e682ae95fb0fdc8364acb8336067c70d485d856e2aea086c10d10b92b265b1848d18452ade2da8dbe8cdf054c3374ab5828a3bda0f3c1e700812a2e10882ae8a9b02d4077442786fe109c1b7854c94e319f493f46138c260aba537c69925c61aea536c629216a14aa532d49319cd225685087fb1129298e72481b11df5127e24f8c0894bf05942468c0894af001c218842b18b9285684d8a1505f9295676a8e2703323d5a529ca53033606647394a539e62067c70e4a4b9e8e066c82c4a49a01633d251ec445087e3902512ce6b144a3d3c0cc8e86925b06b471e485390a6390477981a51ebd214e4298e2f03323b72429c1930322385a191c4070646214c0ce892c946f08ac11888c5062a3fb2476c2b714891c4e3898fbc880f058c203485190ea2142427c22d109d23a606e88ec8c630524474428180960a020f9c1f317b9043e016810e838f01340e340a98c6202a202dc68900b5044e341811293e3189c4f848418d5a21022d2d4830b4a38340cd8e36945f0e1c2244a25833a068470e47b392a61de43d94a1da05a508c7ce4a139f32052c74d48b9809e012473d48ab915622e24fac4010bd9181e4fa907f1bee10b483543758c0e284c5de837516f9284e3038ad093ff4f3c4ff85590aaa2f324ffcbd30abe303a4fed1152232085a4fdc14f02863c82277c87709dd27de6ef842f0862410a4fac9f51bde10ac6f949f5885e10c483249dd9fd63e943208fde90ef277443b47dd8fba3eb2068c0df01a23a024f3c0dd01a2396a4f2cec71d860bbc75749e382923b0a10fc21f27a927664f189d9032e067477149e39eca3be40d48fe6922f039c8f047499b4a0a546e64447888e41ba2cdc917273d0e361c6859a819f))) (q (q (ReplayFast.packedGroup 6 0x11343c7832c8ce719f434c947a8cdb020c2be4667831a062c9b083590d95194e344909f06de4a3a319c67d265518761b684428c3708dc9ef437b8fd6302a140cbcb279104361bd810c81ef2c9c14080f685670acc275c55d09d515562ae915e875f0e1c2aa42478c1a2b42041c2470a96153c1d7808317e615e644d87f92112005434c94a517a1020e1d782470a96153c29f80830d8e1fe4844839b16d61a64a528b48875f091c2a5854f17ee137c123854f0a962fdc44d87ff0f4a20043d487850d0e30bc4dd89b70a7e15e46188b5b184e2db434f83d717aa1074a259161288a10dc1d782b501b217ac057931b14d616ac5e142478c3a091c2a7853f0ca6163c5cd86c702d618ca123c54f0b1e14fc30d86c70ff24494a058be10fd6058c1b287c10fd6120c0d781a90d8e1fe489294532816058c40087ff0e9a091c5818be316a2198634f9286848f4904922838f048e1ed445d83591941186e29f861a8c3b157430e465397d2120c2ad8b8c8c671fe489288a3178d1876034911724f5186e604897d1816163c36388010ff21e3c8928bef17da10fc60286ad178e156c22a807f20f618ec55d461597ea2e421ccc3990029183655d8aa5091a2a522b7d47d0fad02a635380a88ac71a1c3428bfc8513158c14444eb8aca15ba003c00709d5043e003810e8b7b001c2de4109800e0422180c007060117f600392dc89b7001c26d45f5800e19e22f2c7d90c8d16e62ad82828b57104c98e45238a4600522c7c67d0d0e302a2c6c0df187d14461ff8511219e04522c5c385252916260cf8f1a8aff1aec41086bc8adf158c5e44555870a2a3a291cc2f16d205945d2443f8cfa1b1c3ff87a510021ea44eb85b913e25014a26804d0442117c21f44ff88421b1c24e922f100113262ae8068896b04c48a78efa892330d434d8382887f054c61f44278aba1e9a1ebc45517a90f0e84a88a284b7244412d43ad975650421cccb5914be2e5a1c1c62729710d3e1a794150342067470d434f9e963f8a19fc59b071a1c2c320897514950ce62ef8a1a866311545f1430788aa046207bcb2701ee301c47a8ed88587446ca2242b188aa2e2a149c5650ac62d1a146c45517190a262b28bcc8503068c6034205840a0a040d781a3036e388a140c2050db23d9c0d58e48840b0814140892d1eb50a060cb81a11c55081636c8fca83f70dfc5c041f78aa225fa0a3c55514d9004616b8010822f538c39e40f7832e2f02058c5cf146d025e31d8a8a80d3151488b91650c92108432990950a45019e3458b9480bb1a7c19c401989920a02008c3830409003e0a78a52800f003c003857b0031001e00780070032014c028801108561bc46764011801e014402b80530022199c33985711b1e0cc422284ff12750066008866d0f020062007c05d0af6003c0038069001e004402e86730b12163433080670a2647240038a5708564d546688191069d019e0079079012d003e008805d0b161634679800f20f215c403380111b1e186c33985351af200446c1843f1b22001c28085890b1602c45d180f7147e0ed45ed89d717ad03de00885890a26146c28c89ff0bca0b3c2ef84b51aad02c600383990b1200541eb85d317b1017607b870301ee15cc02e80110b1616242f8866d0f02001c0588d8d0922051a07bc01100ba162c2c485f10cda1e0404bc0970163151c158405d80ba15cc38180111b1e162c2c485f11b223624333867309ea35e426380b080bb00442c585890be236443368781022e33cc6c48151000e0fec02e857d0df615441ac8cb901ee012c1e48b1f03ee089444f8c3281ef00442c585890be23644333867309f60eb49b9405d8b1616242f8866d00221e0402e8c51056203dc2b98703028f364c30d8673002214d46c6866d0f02199c27a8d7d098e15145f240f78b1616242f8866d00221e0402e8c510562025e003842b1b0901762c585890be219b40088781000e36246c88c9b092a0ac200cc05300ae16ac14989890bea162402e80188023004402b80530cce19cc2a7856d09fe2704183405d867e1bec4e74019852616ac02b80530b12162c4c889cb13b6086c2fa40118af215dc003805d051200441c9899320f2003c2b78bf906b217f455a87f114a900461448019030201742a7858920f20a340088c4919c633044b38cdd0df2337a008c56f0c3a18341458c4517f2070438d9181028e004445b88c514aa01346268d0d012e3312008c56f0c1a18741458c4517f2001c1d585890b1e198487b81fb1156292407b8a5500221f8c1b58838851b183483c861d0516001c1d5858926e225743b883c30ada0d6462288a501ef2fe42c480f71492295437d89c8851301742a58675051241e41c9830f0c66323c908828d0ada0e440a3801110da068c6b4428996562fe4003803d0756187433a85890c1a163c3308c45051641e4144830f03f622ac2b68147191e1dc498e886d022e157445942898c1a41e430e828b179e0a340a3856d071e21b40d18288856316242c58a3f15dd017600386750b12162c2c7818500ba17c48f283130726323c0088d8d19ea3274007849511dd01760c281830ada006433a85890b1e41e408b82c300ba2f9c158830f03f6323c0088c1b099d0ac65f386150c3a19d41c78bcf056221a41898426858731140c28b2b17f2001c01e826921ae15fc43d93610522) (ReplayFast.packedGroup 6 0x34402b805313d2266c23b88bc81a344cc02b805301a2159c23b88bd1349034601f862b0aa2265c4568985051e0dac48c817701a1072600480590aa207244cd899712b6098e5c383d08393002402c81350aa2159c09681c913c22694131896a8393015c02a807900f6348435485cf0bf6186431d81c884c71a64901412d825a26f20e4c0090ace1544023805100a6072440c897b12be21cc34c84230cfa03041c3832d13fa2c2470484590f4d072631581c907a2203c406880b0f521e94897915b10f2239c12992af1092215445a41c9a15a26d209ac57100ae014c4c889db002a159c45e89f9135a11dc34c947912e50166004857104c615b4261813513f2005489086a30a06203440589730e9a1fec0e4885b0506230c89992df135a24a412e817700b21b72141c02500f6049484983d50971072684f88c325d615a209ac13514022554500912110161fec40787a9104618ac004857104c601dc02b805500a2014c03c897b007e0724134834b16620a0c79e8e191e0e191c1e581c68507116c59b85d483930a2484f885e826b18ac004857104c6154409a850313020724890828f107e203c1b7836d0e7622a448a923d19e221ca131c05700a2014c7a18e1b08823cfa0e4c4c3130225ac890880f0f52072433588db02ca245412685688393015c02a85cb0b9e511209ac00915ee00fc31580090ae215b42a8805500a604d44678815051e4484407878f0f520724134845500fa11348b08f431e0e0f2c28381c6839301dc03a807900f620bc44c801782ee005c0c64135826a014402984551e4e04641b58177126904d601280090ae215b423c807b21721a0c2a8805500a64484407880b0f1e1ea43fd80d102fe1b2422a844d22c23c1c3838dae81a30144029830680b3015412690910cd60dcc17f928711e1002600482630846015c02a805100a6016409a8675104214042bb84450a86260440c897b0ab219f434c83d105c60aac406880b01a2050c0c887a5225e1af435c852b0b9e11d4690819b12d617742da852d201904d6899899a80b30024131805100ae01642a78545088901662a98059025b0a0c4c040598ab2108c0288053224211b4405912f080e14aa004c00900b220844c0895f12f64d6448a816511b50166131800910a6015c02a805100a6153c02c89bd103a261489086a30abe2034171812d026215f4155850101a206644da8c851ca239f433e8409099a4a940e4918480b3015c13180510a9e11149e1817706a227ac02c87ff0ff21e94844850100ae011c0288053061a266c500869d0ac204d433e86bd185a0b8c1558453085e115c11881990fde368c0bf8ecc80b3153c9e1817706a227ac280826300ae011c028805300b21fb4405830d104a266c500869d0ac204d433e86bd185a0b8c155845308ae051455e430d86fe2be202cc54f278605dc1a889eb04c6015c02880591336158409a92df0556115c36288ce80b3153c9e1817706a227ac8dd841b02c6015c028844500b20c3415586f301a222b4362c8ef024a3b321a8c54f0af90c36890880d0d46014402b805305c618d44f582ab06fe1d5c0cc86c5190a39f43e884cd06a104d6028805700a60b8c7409071061a132c553813490a7015c02880531302256c2af8bdd05c500261318853137a014402b805300120b8c155819b170e454a429c05700a2152c2a3844484c7008400f8023004a255c131893f114e214c49d86a30a9618a44348937007e4f0c450817700b62432434c8530a9601dc03d84892805214e2a5805100a619d428989370a8e2892131c05712ae01544a58263127619d44a885010a261a6449b85430c66275c2e78d211289098e31482628b6b015402885b51ca2110480748218a2619d23f8c05700a2014c42944f5a1962cfc27a84b8888b11144f647e5831a2ab40c747e38d324c549a745d18ba2004a3e0c0bd0e2217d2226c62b083a1154226432d8aca18d4060832c8427084c0c5479186da283a304cbef0a8a4c0a144cb350512182227ec3650ccd0a2659a88c70f8214dc2a584fd106e0054579862905122c5c235841b0c3e185c580837f0aca454c22a83a5101e28843c787a9089a458405c80c1056a2a1c14387e529250a26463854b106e2bcc00a87c10fc61a8c26188c70a6e29fc58082890836247c1bf8455101e25e43c887a9165a02e40609161150e0ad404b47e3961e226c3fc9089123d1f0659a8b010ace2c5c890880b0ff6226c587841d101e1ea43c787850c6a15c42a8854b118e212c00a8af308aa191c321807d06fe25e422685cf045e0f241d28b2d018202fc543931123f210d41d5873c888f13dc2238477290a47aa3d3c14f0b87037442645918b2225a42e14781845a08c4322410d945e04322fecf9d1caa064c7b544e98bfa13a4912450b8a161b223b8d17309f50c0607e81391d6a0c0239ec65f16191cde1fa93a68a5b088c18f852c8ddb0ffc0a986ec8e170a9c0e591e8894b12942fa44f589ea1c0e34880a689bb0a144ca899f111d0c0626e8300882b105443746fb8bd60cec95e46f9892623ba378c54516350b8e1718e1e85cf0b9c0b791d68db3124c28646b583322272269c3270d6a134a366c1310cc11a9e510803f14b117f62fe91008ba3175c2e88bae8bbb0f342ee929c8cf31b341b7836b147509e6364873704f119d60298ef0865b)) (q (ReplayFast.packedGroup 6 0x31c2dd8c7301361b6a087cc91004e08742c18581021e356c11f841519fa3444179834305220a540628c72821f324401384c31992103462085850b06100c1cb87c70f921ddc382872307b21f840f18d491aaa33f4259810e80c7453c664405180a203b403140e58452078c9678782813b01bc36c813e80a3014404e84c319c235346a883ff01be0d646a88ce100de3244072813f81063552072c79f0db10276670809d18e604f40828193199102760728c5319c2027418e8d41027a04140ca8cc881cb489c072813c81fb47bc6a440e5815e070a028cce1072634b46a6806f0b0e16140ac840f01ca356c12189b100a231cc074804918a600dc04a80fd0272489c0788c91080e122428e40fd89c604fa072c15901be01bc2c385850462100414f8cfd0476008407280e918e6314c02480372562025407e83c50db50a7e118803b01fa4edc9138cc919220a7c0f1439d87f60c020f1c5870b020bcc0f143978b06160435b8231080617b2180c5850b0212541db413f8342356207ec4e71a92013c03780fd07ee0e7207ec5850b06130c2738d4907ee0f62037cce10286329c0a48c9101fa053c69681511aa201bc09f8c410b0a160c2c0922706020e5c2618489095e35249da8d4488373c941c88f0c88130b24a4042c7858e1d0400543838d36175c1c1877d28890b0e161889a8437086c61e40f981f203d429444078dbe4e12137c55704dd0f560c590f707a9099e133817322950f6e23f94a700110f56a1486ca87a75264084818a86cf1a2433e8289007e0052131d227244a04f409d87d5097612e4017808d1699044e28c8020817f02fc1e98a99007e2a8205fca97017e2a6455283d515362a8c2af8262817f2a94550862914f60f5454d8aa3152e157c1e88113051e203c54f836f0f0a1e3c3d48691140a188c20e8455089a4584a228367017e1b821eacaa515420f542648a9c87ab0f4c54c851308ee159c37e8549088e13d40aa908687a72a94551869911361fe484494a5152d0f3e2a7913c879b150c26043b386b2061a1d0c4d505110d468a3818c863f0dfc1d243198a7e015a186c36d049609e2183c30717ee0c34559831916a90c365fb923d07121b0c186431997e62efc06085652312203c3c7844c861b2efc5aa8b070d121594973836f14a20b2402292bb09b90c1e30a8bf6860b443c40292de85ff1a0c34c94c885c70ffc2019072859f0eec011400980121f02155c00910950a0e004879284cb00244e6421f8012087a12ac00912c1093600487248393002427941c780120eca0bcc0090e1d04d600485e6825b002412a40d180120e82048c00904c901ee00483da80f3002429b4077801220ea03ac0090e210166004817880af002441b4055801220c2029c00910550146004912c808f0024413403380120b3a012c009102d008e004803280430024048401f833a38f2004c00900ea01ec231401d84ea071a00bc36b051100260048017003a007c0108023182a2542011c55121fe20343d2880f0f8a18bc350867d275251342eb87bf00aa16dc17688a08043002400e801f0aa201a403c80170b66002400e807b003e17e42a890ff101a1e9440787a90f8a1a842b8804700a2014c02c867d274651342eb940508c21ae41de82b511d200841fa85671276206c220884d188d00860238051103a24fc1e6884d0882392a00fc0570042007c0118025114d015e0048017003a44cc2b8805680b326d42b3899680af154487f880d0f3618bc3508015135a159c4c883d308e61fc44b9817725d624a402d88c2803b01e400b85b3001201ec2fc855100ee27e450085d700ae266c2b38957025a00fc467834b0039015e00b8a0113f201644c0803f00ad0166182895680af002400b8a010cfa27e42eb869b0c4e209403c85b300f617e42b8804700a2014c467801d065e0e3c1c993c709224af47a68953019a08841e785072639007600e833512090076028805307e5005e00e894512ae254434c80090ada005c02ac5511296459401f880b16de24da00bc55100ae01544a588a10c524594147880d06d61e9448688d7255e173c69080170b950076004855100b200744f489e113b60f44407880d0f1e1e94068898d026a25ac01f88bf11e201f426586e2826b016400e800913d227842a8826281a3159c89989a4803b002400e8a010c6a154402b8055002a23f435286d1101e1ea4a2285cf1a4204c44cb401d8ada015c02a80d10b9e348480285cb026a241443581c9002e234c00e86d51122490c4194135826a05942b680170262246209ac56d002e04d449a41c98cbe15c42b68551120a237c47c88eb10d60f4400b85811242196c40788d308de140c1d588e723fa236a068c5510ae215b402b805301a2159c45e86a908ca11dc312812d0d320724473920311b5072633e869f0da2203402a805114de0c6418f918518d6066466b40d18aa2015c02a81c90b9a24e417f86190c4a093434f828301a2059424689f91116260401f85b1119d0a0e36e8568849b241447c8c1f0da2203c3d494448393154434b80170392241446f88f911a618d4368880d051e1e941b587e9112200fc46d41c98d2e04d406840178cd601dc03a807900f615a41268016826b0594098899a81a324d449489190c6a1b4433e880d16121e9419a87e9113200fc48a40598012016409a81c90ae2) (ReplayFast.packedGroup 6 0x6dc0d18e3683cf396c0cf8fa483c71bfc0cc8588835b06b47138f7303423d5a0d6c1ad1c72065c73141ad832606b47d9402786b2009c1314141807205049ae41e1870a0dfc59c41cf955e2dfa0e5c0c11711071e17081e683872dcc0e18b6522662d2a0e1c1c302c601dc59e837f169615940978c010eae202c1b587fb15ba00fc44d8b56838701dc59e854b26260a4c5a58635038606340c592bb06b2084c365838b0a8e09641648b5702da4f5c30b8a64838707841b6828f16e1055e0a0815680a7014c911418786920d1c010415d8bbe4af20abc04b0072167a0aad3df225504fe1ac8b3e8247182c30940ff810e186a077c2590516183c26e40b194fa3fdc17a903e814f3af475882951c0501ce2ae85fe808f0a1403980b102ae1ed412e80470cd644d407f8359247a474c145931b069a04fc334899f22c60d641c680cf01060d6414281ef05d619a432f8995045a061c05386ad02aa057409184b70af61464077802082bb1d440ae866d07ba166c1a7893d120105760ae9279268e17220c3c08306b21abc0c3815d0af614542a68020830f17c43a881870b35055635682b2827f0bac1348015025e0cdc8e980cf071a2aac38940ff82ae01cc12e80470cd644d491e87b506b2474ca09407384ba011c335913521320dcc3348157050a0a2c4cf931b152205e41ac80830a6a05cc0399431010a4784041810f144901ce33480830a6a0c5403988c506b2075c07f803103f2021c8f08751019e504c09f859b144a05542a2818183022c820aac697222a203c40687bb0f4a15141b3815505122dac61289af066617842cc931d0862369a0aac5df0d6e2c6c3718b64827f1a5c4418b33163a1ac454240ff8242020c07f802303ca05548e9813e83032db419a8c3082f7271c0ce94070c823d420aac57b0dea1cf2084c167050101ce11f83b1287e49e4a1881810e79011e023805981060632023c17906b20b9c98d8285132a011c18a853d0be201640ab86c3072a2d3c1af818500e5011e02c817902ae265498d828527320b7c0f485bd247a0d640f985f124be05cc0238073137e47842cd40738cda245c2cd4059932a4c6c14286c30b9e016429e85c5062a072c05e93990b7a04241d38072816348f4119405982f2055c4cf931b050a1b0c0588155017a4e6416f81e90b7a042402c925f023e06040b993b30046011c1d3923d218a05ec2bd82b30c0d05ee944875b0b9e19b410389172826033c337834e80b305ec02c852f090902c6142931b02ae05e4175808301620c5436182e700ee0d641ca8b4f031a0d7c0c2866d122e033c3a881871106504a0c3ca8d0bb2504c512834f0a8a151c35b89af22fd06169f384b1094905e6041818e82af097498d8285039e0e3c84c40a78762029c2e44155874225b209fc54d022619b209dd411121237e40ce83ac826f137c183410f8a8a151c1834107a46a0dc2080c7df031903f67958e6d03323f0207ac59101e310bc075cd9b1b5606646dd40e5a19612ec25c87030b89028e36083da813b1a0c17b409387ea0b8a033c54100cd022e34f831a80e705cc011406f80de0dbc4c5406f8f222b4a031ca8906de2832028c38707022df2027c513088d00f60ae8758805f013c1fa87a6804f11dc27a400b80a2002c6538ce1033a35640178d55004e15ac6a8402f807a00bc629403da5763384005806f194d00be2178d4c804f33846a683ff00e632440058ca701e600e4013803d218212240178d450016329c3b5806327b63522039cd4d0016329c0c88cc9030235540bf842f18a500f60178d45001600f465340638b0a160c26583d8807b130c26580fc805f00bc01e8d51073a32440288062807b3384039803d1a9901ce67085850b0200bc2168c5300e6324425f84971aaa002c653818303223322039c57b00c501c63bf873080c73534216842b18a606146aa405199c200f60058ca70322066466487e718e500be01e800b194e1dcc3b6872f19c200bc1f7807107f60fe41fe8d511a9a356c0318c9100a2039c037c19918e5018e0058ca70096161c2c280f30db60664049857518e501460058ca70b0e160c0ae817910de34b41ae8d10805f33843b3803d004f002c653804b00de06440cc819b199231cc6a083e91a3a03740398221045e089c6888d5b0e1633f2005cce1001635449d082a11992065c6ac400b86b232440058d4500de0fec24a83010e661d9c3ce870d0a1a028c26180628017014468e806f19c2009c38f800a804f009c6a685850ef600bc91282a10986139c6ac81011a9100be3bd83591922338401c80271a9a014468e806f0b0a160c6a883ff005e352407883d91a5a130c993402f804e35346a883ff005e0d6437b8d511922332407a85a7218100be1ac8c910072014468e80271a9a038403791db2742453c6708d2d1aa2130c11683ff013a1e8c3d087290eca1a548b581e3072e35240268cfd1ab634440e59220804f009c6a88c41220213a401784ad0745009e20680511a3a01bc67080dd004e022c1ac8c9101d6055c696822d01e235249ed848901ca4a9c67e840307d6356a078c0dd009e0fd442640eb86b2008484380eb030d022e01c80371922314c0aa80eb0041009e10e808b010e338420680511a3a161c2c29087026e04ec1ac8cc9004e03c40838c91021e00e469681c71026356c6888403009a)))) (q (q (q (ReplayFast.packedGroup 6 0x5c65e68c2300ee44cc607416782ce29820b6c3b50c9e10ec0eb93e082cf005401f8beb179a1cac1619435182d024e46a82f3012641f20a4c5fd032a3d542fe8195035638da051cfa31e2a066c8154027804e111a032c5df263218cc9cb87f28067020c5dd801502f62e940b381491712203c40588110c6a10743dd878f0f8a1fec38a816d15e247fc84f8a410066159c2b98571173a01941c882c90fea067c05f8a2f02c6072c1848cb1089d01965ce8a4115e22e2400a8923124e01949ea80a302fe265414281710d2207ac8fe83bb00a905c60eb80150cfa2eb418a84990b32004c1d5873d0a79028e23c867d12e212e434883ab175a165424c85990b9e004c0eb910901c90196298899f0316067c95d9227071e069443e8119151a0cec22990828067020c53f86fd00f2184430f80650af6146428d803305164aec05140658afa1144032817f065a267c16480be82db11e405e92eb02da04942b8817102ea249412a824d239105ee89984c9171105260b383d1171100665de8bbb00322d0a07ccf45100e3ce2069c1490072163200fc1b3003d00765c68b43003a2e6c00cc03f00322bd200ecba100c216e45d440198a9e1a2406980f90ffe18045d48b8d00c2062400e801881f30cd417582d705ee1a243a287a505f64abc34681d70b9e263c5d840d38d3e0cd406985010dc61fb43fd896505ea1c845d8817b0b9e06245c640d38d1203e436484ed01a503e6088869f066a1a2417a872117621a444b884bb1752119424e81630315034e08884b90756122434f868912661b2404e88010ffe1fe412b822b0f0a1e9489285df0dc62ec43488971175210842a285bf01f2117c9dc40198312173c2ef8bb102f620043d491610c561e3c20e828d0896034c03e87ff0f4a1b8c3a685e90bd624bc1398547003206dc33042738312173c2ef8bb102f620043d49161083a0a343ff87a50dc614043c285e90bd60cd416b82eb125e24cca258437075602541398b9b077e12e408882f684e71b8c34f833505ae52a424a865301b105ee34482eb12ca171c812853f0c4605ea0c4c62b255e1fcc3d4828d0c8500761e48bbd0cfa0cd45d0869d0636004c17585cf0bbe2ec4139801d12ca171c812853f02f7226c3008b9b1752299c8e181eb077601540c4818a803b19f419a869d0636004c1e482730bbe2ec42e783cb05ae24bc40087ff0ff21e143c787a90e9a1e949f586e31736141c26384cb098a1a448e1832926520a340bd83ab0c064584226801d086909ce2ef8bb10b9e18ac175867d0c16188c2e485c5204a2914146933d0cbe1b2420e85af10021ffc1d587850f521d1421a864704e6027218dc62b26490c668d291bd27ad069e24481a717790c161f188bc860300a4016825a81b303648c6421f82ea087a17bca450ca62bd2179c40108062bf2117c22f044a3c0a102c20525760ecc07b4237846e4f92171c17f064509562428479017a095434981ed13510b16162905b00ee2b148e394e6858b1a1c5688c0307360c6456141a781920b641b584670d1e0b1434e82e306b6069c182835485c7181460941a7858a032496f87ff0f36069c0d7924885c32df46018b6a858b032416c836b08ce1a3c1628b7d0d462c2c32e42c581920dac1bb875e81930a24162828905c2032456b42e185120b8456982e320b62ba2171c2890d320b8a170c2890d320b84171d47900c228f2170c289058a059456c828902ca255456a42c595ea2b8c2468b10816302c44f2427d983e4452019c51b0a3200ca000c00104fa174c2eb89c4851f0b145158a3514621a8c31482f30da2202c3fd82f7146228d41798a330c520a3c170853f007e01bc02b82e285ef226c51442f3858a28ac2af8a2685c7151451642e1858a28ac1708a352222289a170c67d14650b1651a8061145a44cc51342a1883a0cb2149c293054237441388dc8854309dc13a8ff085273fec80b82731bc50a1e6d78db50c8236a213fc17323ad09be0258145128507de5648ba083c7119c3458bb483bb07743ba8745142906c60f18eeb1c7206c47d541e58222503a0e6c6290ade190a0e3c9f71bc241120c4c11d043d061e9449227031105ee3d28745255e4fa404e411391c6474c1c640d18842126c3f54065897201940c7400384fe000a03dc02501a2048408e8691004600941dd84b7266e044a030c54b00c2152c2b393590036013c09782af0732127c00a924f0d02297c2a38c368037159c13793ef0a964d642358079009e0a4c2be85150a2e270c30b861f0c2212140ba801b28621f9495d807b019a028c4e9808720be0e541c58097039a09441f385ad1d5a213c040891d12820b144ee89a303ee133a051c2870a9a0794010407b8066506a00dc9c30c2212140ba8171014601ec35685f1054205fc0c384ef02f60b341c891bf021a166c51f8547003505ee2f881c70c0e05ec0ce83791b6a10b47a441c78be228fc303854702f5061e0108187038d0a862f88075031e095418792bb11960e3c19f42938ace09bc2a584850af60a4a14fcbc718160e0c60242938ace11fca4f84f7095619b2137c54b00c1090e0e78bc480c3159c98993a100c2421a11fcc4f1f5908c62e785df2486070a109c2db06ee084a113c6f30e961982109c46d215609bc23694ba83e718b4698419fa852084a0cac19f032a38920f3ca1d03ce) (ReplayFast.packedGroup 6 0x72442a924316ea19ac30c81d127b61732081c0b31816226c3fc815515a22ef43e78be281cb05545689497177902ce00a8155177a00fc14480b3292e2b42059cb7d02aa2ef400a803f05124b7c40087a90f760dac16c83670106077453b82c903e20394059809725aa0dcc8b781632851039661d8015187a17c410d817a8167077453b8155177a005401f828925be20043d480b3288a2f8a059c2c90106005401f836702aa2ef414482d906d64b7c40087bb0ffe1d140f88223050a02cc01280b5015e44246738c3b04b21fe485d87850b9e0394088812102fe040c17e8c310b2610e2072c18b01ca058c28d851923aa00841b9820e844730ec14481d705fa166429c81110756086c152863b267507c616482590c4620b414581eb03e201ea0eec155177a0d9c5f8407b8a9e02d4059807a82ab088c0418057002a30c411d816302de05cc12a8389247a2a4490e866505aa19ac33b815506f60a2453b909f0ffe0dbc1ab81dd187609341ac8a4f22ae059a0aac255152219941c4921d247a088c0418015047605cc0b1805718620b245a782d106f605541ca817f046e0a0a12ac2230106005411d816300ae30c456880a70c5a0dec2a283670d8e293c40081670f52441c1e7423b83160d9403680a714ee42441ac839111c5088e2b680150446062c0c6836506b24aec05380a1072221f2111c56d00ae30c45f185b918160d9c0b185450785088630f94cc841753ac407837c83cf15c455341e391622ecc57541d9984215845f041cb88060fec4a641bb8c460b9c2a791c30776008c0b9942c83674e643e1941709a106962a781250a3623cc91180b3034903462a8868708d203420d2c12508f611f412d8024833f104c495419ba04a059403741898b02078a074c69b0bae189c341934f129227f40e687090fc603a4406822101c20cf417685b7187d03a62eb8683269e450438487e3101a122c176874681631bcc405836b08e245b485440a7814e14fc02b80d3056a03a4144805101622b0c5b58c3105720aec94a880f101a1eec3a281890a7e015c5b582d70d1226cc4d78285008e4c6c0c781d7184a044417d85970b320ccc2f083ab263a15cc43b4189831205cc06980a70a7e015c0588b6b00a230c494a880f0f7603a414482b5021e1a2456182e702fe067c0cd862303d64c120cdc2890d12066a0cfc53f049a066e612819b05422f4a0cdc641085616520c4c0d3014e14fc02b80b116d601446189295101e1eec07482890d12435408782e704ba4b2c8a5818d031602cc9b0835900460c8c1c78573034a046449882ef0c820eec29c8c2481631514053c0e905121a2402880a71526531456840a781a6014415a80e90512171c400878f0ff2422403b91250f521e14173862d05720aec080816301060624261819b008e02d49b0817f144a476c8808631016219b4119845109c218fc053864328a222e4178946d2091066e2a88c0117c60cc483d8c308313059c13e852518610406041866681d3034c903837306a60ad40748551031218a408086d70386202c01f94570d0a1fec0cac10f0d8d040615a80d301d215440c4920706e60d4c036929510161fec0808ac728ae48242a28ac281d34e64023817f01d21ed2080d20706e64e640b183530aa204040c49295101644bc3fd9457210a48246124189807e515c605848318610406080803f0a8e302a080c55105760ae490383732732058c16f82eb069a4a54352880d10221d3438a82e728ae1e340c481010e361c74396874f06e20e3c2b985710f6a2a340bf8345207610bc6ec41898d4a06ec2a28bd282030704095814f037e03b614a832a81d30b7c01a40db852a387a069c06d01a6278c2648a7681a701b450580771486525c3538687051200fc2f9862d051e4c34221838b07361f3429f816300c2067a036c06d056e2b443148a93110e02fc134807713c601b415b8ad115261a94a3c858b1572202c01f87fb031101c61ba8ad116fa2ef41b6909d05b60a24285803f0b1d01b6041805100da01c4069839301b64d8408040db81c609a443f88dd0142258c07482d30476036c0a4827702fe03aa074c0ed01d203d20b4c22304dd05267c38eff03323932069c07100da01441ca80d326c20a4c1b78303051101c61c8838b00da0e3c03883590f6a038e1b7828880e30e3c1c5806d00e23e6477481130ae615c47cf8fa107fe038c9b0887d06de05fc3da828881c7051402580d71b7200dc13b8f8104663e3c07190f280e3044c1c7838b0ae615c454680710d7e3c440cc91d31cad01c62b880711e2606440cc8f6f23a63962038c0df03821c748c1806d00a2143c438807102623c2c0e0871d0e9e0dbc16286d3068a080439c407180ae0b82036c05104d205a40ca85730ae20e3c1c8901d203e40440368f9b01be054c0e0871d0e9e460c28784c3027a3c340988b7d152601c41a040d383ce16940a48f9d1caa15cc2b88359229e0124813902927da3adc261928d01a505a680b887f0fea3edc73387970326421c7ba405182d20144568419587223e6c4e890231ed20aa40d08e5280e3092431682b7213e1a247ae880104f251ec39d87a903b2076c350829704a6191c4fa80710415062684f828882e30d9c55c416782ce308c0b88b9f063e308c31a8bcc82cf308c0b88b9f02ce0a242128b6082f74b943a1842b20a5)) (q (ReplayFast.packedGroup 6 0x202c3fd86c70a7e015c0ca889b0c0220343d2874d101e1ea408492c90ce60e4409e92af11c223940e180e90c4606ec111931b16ce17bc172807a827b173c2f485eb03762afc4d081c3133a07cc16b805d0d9a43c437140c584ce0b9c90e8023241e19dc335866502e24d3c40587fb0d8e14fc02b8195027e04f427582d1018a15a45bc4109851201dc0e6837304ce089c0848044844f218c5718381151107360b881cd032a1fe48929089269e2c84588940b1605073624481cd11922c842a28601149e10fc4008b19165e1e3c3568b030ab6115403f907b0c762a220e6c34d04d21a649a7867310160dc43fd87610c021b1c45788b3143e1bc456d81bb03e2173c54087090fc627f40e682bb066e1bb20ddc691258606ea111d20f0722475c13f82e70c464c6c982817f03d6093210dc5910b4a190407f420f8582298a0fcc0bd09d104161ac818b020a52620f2d2bb12b107463cb814f933207420a5c35905c505160a7814502963bec1ac8ea883bb01845f641d99cc60bc47024123a4d20a14a58812283a34cc477641b7932a0a1431081f88347007c0d181b71c11072e07984cb0e6d06fe48d896f033239e42188e7e836b1ea4323873b05361cd4124827b0f7201b4100819f19b610a43d8410b8c520e9414781650215069634f862d10021ffc39d87a90f4a1ee432286470402067c2a38fa28337091c06988ed10ba0adc246828e832f0c5411040258506009408e82cf096d05c633e8689051105460a8830714b6151421341518fd629ac2848a08825f01b453487eb14b1049ea188363024d03e607c828e825b04b43fc9089000604bc0a8817115761574a5b4171825a1fe48448003025e05440b88163025a1fe4892915b0aa208120b8c12d0ff24224001812f0fd605465628699294a2aa2097cac31572042ca2a87ea825b1b1c260925302e1049684f8a80821701b4505410981961ba4077d2bb01dd03fe3d9877881db064c0cb8e5a80e30d340cd4053848203fa00fc1b5003d00be2408304802b05442d440118a8a13fa001c109021603b40298c090006147c2a78011295a0a04017401180e2005425e80530a421ffc3d28745000603b45998125187204bc008888308160b5c37182f90c1211d40e590c0824b01c407680531812153c25e85210ffe1d1400186910c12308423b8513097604bc44181e482171514001410980e2014c001852117761fe40b591250a8a228c5f0407180e20db41b5834d00a603b46048b3314ea0246092830b025a02f42a781a5031e253c05a84a280e3000c2a28053177603b460480710006153c0488c21005e2ccc34491b6805f000c0298c2108da045c017409180a603b4604854f177601c400194ad16661a2421086010ff24494293816309f901c602980030ab62f82029c12f0aaa000a019c0530c79004600a8699249e2dea001c0330a4600cc617834d134e26ac0088c0d012204bc00a869f0cfa0424098838524ee29c440688110a7e1d343d2871504c61b3458e82df149a0494857923d14ba1674197818f02c608cc00186bb0d7a107c0df822f0a0e14143aa403381220aac019812f021604c4008809100e20abc00a857103a2059493b880d0e9a19849758af083a304bc0858131012200545dd822725d62cca019c12f021604c400880910a9201c415780150cfa1bf41318f3307223c5c0198bbb096a0e3c5f88f2113f60b1a019c091002a04bc0b2803282170054008812f173a0594610409181da0e640768091060d004603081d101da0c1c0088ac107120d94548921d021605cc332866b004611dc09fc513010604fc3b8401180c230bc31b8061025e0e040ec8b1d01da0c1c23b80111852450c407880d0f1e1d342898bd10aca030420e844f079222f4094866100290046030812f03b22c748a1880d0e9a004400a41d980c203b4a56830683a3018429141a78ec60dc2076c12f034e076407640b186fe02c20d3c1a701da07446068543050211a447b801483a3024409780ed034e07445ce81d9a0b600520e8c12f091a0052076c1d1185e069c1408482805f27cc91e8acf0cce04bc1c081630d5604c42928f311df21eac3d783910e9a1e6c38b8f150f9613640df802f01d907460488489093d072695d81e2834f07440e484690a8604bc2448083034e440c3d586e7100620448c48b330d9e29d41ea812f002a127c3938857159e474c0608c8283a307242348543025e1a1c244924f28f2127c91e80830cce058c24e41c980c215e461741a797262f820c4c17b0191040e9b0818c81c7038c081417b8e2605b6a0982f10275024602b817716be0242088c3710e5a4f2a081c983051103e61c28381141903968e9820481b7019c07c40d794720dac50b40b381b63c22038c76f03b1019e1bc8431085636ba00dc0d70fce033a007c0e514ee02cc605889b0ffe01c40aa8bbd16fa003c0b1837b186201840b381a703123072007c155177a0b6c0728a770166302c44d87ff0f2a20043c280710b1e0054041818b0222003c1b58289298630ec03381891862006c0b3400f94ee0b2444d87ff0e8a20043c287bb0a8e0a447dd9021001e0be414494c318762024320816c81cb02cc605889b100200540aa8bbd04960db45f1862b0016518a038c01502aa01c453b80b31816226c40087a901ca0a240818ad10c5a16042c18c3b187a) (ReplayFast.packedGroup 6 0x1cc01782890fee1adc07f407580d2003400180810066219c3ef817700a6058c36180bd05be00fc09a84db0fee01cc1c980ff025e01ae35b81b080d302040bb856900a50036029807505960b2491e8a9123ee0b34001855101060204003834d15c215cc2b88393011a2a3404b817f014602a4034806b001a3eac8208ddb01be09dc088406b82fe3724800842f1ffd003611480ad00d6003408882771bce0ffc6f24069916601a446640ad807602b47e290fd1bc902b601d84a91f9210bc6dd40a9951a3edc82790511e4a378c81c8ffb01be0ffc025803718ed028e8de80a18292074417781b0812f0b24166881e811b023403a405381060204029801f210e0d64042801b103d014e040805323a50206041808101420d94081408186b2062a03ccc471c8501460fa8fef0729001e003807906e60814028866d122e007c00d803280a301441b98007003e01e4072405186e6001c9d08204800f006c2b88003010601e41b980f9000e089c1b7805100af062c1ac823880a3006c03c837300a200cc0a7400786e6001c9204033a3b6421c43f8394800f000c041857100a20dcc02b8033021e258c003811680a3058c03c805100ae006c1b991e105521f7c3e9803302a2043c09682b7014501e657080a9012e2a4433b866b0ae201e427d856880f302a42b8923d010601e41b28081012e0b2c54886770cca0b341b991bd12c602b4090810e815b049c2fb84b68103020403c40a9812e01e41b28373237e007a04bc079011b0d64040c2c9010620f203cc37300eb48741b2923d04c20e541f8802c80a70d9491e8786805b00b41ca40358d061bea016c053062100a62e780010ace15440418029005a015c007823503ed00b62e78bc717da511422a841d01521f6c3ec87d7180a1d34372844d0172030455d8b5d005a015c5cd88950eba102452d402da77e2b845cd40298b9e00042b38551005200b493b8a8316a500b6041880f0f52511402b82428053000404185cf0ace154444d82c30ff242246008a8300ae07ea004d3f9276614ea000c061000201e4014808d01960c8c00f8177071500062a5800100f200a406380e70afa121404483e5010e1ba495d808d023e00b45708003137e00fc8dd86110012199433581d305d21284108875b04a24f1427888d90102085401a84ee8013152c00080790052031c073857d137e000c01f808725760234004927904a207c4a1385a3008313bc303819d01b500262a5800100f200a406380e70afa26fc001803f090a02241f292bb005a1b043e98003007e0a9c80288f30d5e0612000c08d023e01e4016854b0d820c8c00f8177000200241c880970082074c10680ad0a66000c03a86af069617d4a0986910e26339c2f8806f01c6166c19a84d480eb023408f832302ee000403a40ad864605dc08f8a7f00eb50c400f838f0311010612f81d504424d8a004c001011a0c8c0bb801f023e152c2438391044229fca188009047a0622004c08d023e0004191854b090e007c1c8822114fe50c40bb8009008207f405a8021011e0622020c0790052152c0f580ad13a626fc2be4009864650c410c4001811a152c24280cf279a247403c802900ea007c191811f0d820e441c680970d5e002423c8dcf0a3a0334001838f07de105ca09830f0082166c116817f03da00044a08670819f152c2428079005201d4175808d0646007c2be834f07220e3c04b804128260c3c1f681ed02fe24742f8935f019e166c103866e823f01e40148085018e007c08f815b02aa152c2428079005201d40af830e82b701e40148085018e047c1918177003e055428d815f031105561c78160823f0c8c0bb801f024205fc08f815b0e26504c1c880c90246261c19a806e811b01e4016813927ba02142a5808d08c615f20a3c55702d611b434e82db042604c41bb84d70e961e64269413f95a242745de40358f4e071a00fc01f006904f633e856282131a6434f8b42820305c436340e9851a0dac581401f8346007a062d0cb097213e41cf864c80e7139446040478cb20a8a00fc01f1c2606847774035841e2de200dc073000648f412e8361072206cc0f781e905be0b9c3c6939902e6515c1a982eb069a00d4132811f02fe265402385710ae6006c8e98a8d004608cc134854d004203142b488c507de1d44011884107be03a401b8ab70002176c3a482ac81d323144a089b9034e268a062c5f1014f00bc2b4407380e6000a03dc38f03b101ce03b8171021201cc0aa807b0302029c363819501d21fcc5ea87a90c564e5c062944481d32db4957868d018b173c0dd8c26814f2db416b869f10021ffc3c7874d0f4a4abca2685cf18561ef456283810c5a1b341928c1103fe34845ea83d707921074219407b80f6058c0b8810900e605543008545149e1fac3ff87f907861e9489290850aa2009c5b18bed255e1a342e781bb1831009e5e385130a9e009a03dc3650a8a0402039c10902e218a403d807306e61e248488163070a2dac2ae915880e70b9c039920f0f12424490e82670cca0b54335867702c6008c053810f027e059c13e8c1f101a03a43a68b6b2506452406240e988da50e40a340a7a98a109c5b540738712029c041807700e6031603b854516d6162c40787a922c22f4a039c5c7298a199c3fc8b6b02c601ca03dc7bd00f60dcc3c484c9075d01ee0628171269e))) (q (q (ReplayFast.packedGroup 6 0x218424488010ffe1ea43a687a50d9a29cc95786e300ba08042f481f321e10096012836f14b60a3c535869f05ae0f342a184690ffe1fe439392550e9a4494301866103524f42012c62d07221b2440087ff01061e940128b5d14b6217434f92af036a4082012c00b29aa0a3c5b682b70a864082008c01102e22d0c0868af5017e009436487ff0e9a1b3400e402580a24092008c171069a21d4086802500562a24285801100e100ae1a6810d292e0dac96f86f3048e2a543ff87ed09122fc40184025827e0a22008c67d0c5a525c127801116420004030854b0aa22c0c00280c1005611343c586e50ff61f5c44d94451622173c0124051971a19f4060801d0986293c2b0800501062ea4226878b0dca1fec3eb889b288a09b45cd85cf004a2ec2008c16b0021013e0048288804b263c0f58024809707c40e1404782ca0a3a022c9dd0fba15c462540419f8e1adc7d540398bd60aec32085ab1f8a15cc7e540318d1a1a0c020402b88aa0a8407d8b2880432aa45c1909d15f5007e01b81290012007c360807b000200840908573005607c401692bb0632022441480870592267c12c8291001214fc134834b151a0e5415381b7118a00c41e084ef055a0852016c2c900a205fc9eb819719cd00ae29f838b021a01a40f291d301e9008600f80010ae6007c030803700f614fc25c91ef08f212ec348867b11e64aec05a818b02ea04a40a68133000215442448009000600e401883b9008a0964164802d019a0e3c0b08021043a011c4a3845d005617c456593fc808f045404c870527963f52022c129029a0e2c086804703a201cc2c885110396115421480e90d32287c6b0866304162e1201cc037003e01ec00180610a7e12e48f7847909761a4433d88f32576062c0ba8129029a04cc2448009082242e4049808f00560e2c0228bb9043500ae05a8163009604a41348291059201d48fc80cd06e6013c1f989df045a0ab40a08eaa803f00dc094853f007200ac00f894f00aa15a4001800517be19b202ac5130189007e01c80370252002408e817f02fa01441c5810d003e03ac21785730b21013e04083a0808b0e2c086936100e6021403580fe807300dc01c853f0252063400180092576013c0f1857302321154074854511a100e629f818b031a4aec2b4814a806f151c087800900c200042a88033006e04c40ee80b1160900de5ae80b115ad00ce5c78131110100260198009021d00ce00d80908013000c0308117011a01ec014809700661944004403380c214fc0469243022e063c0c68033078e02248de8039006e0114a0b87dc806f00e429f808d2486018408b818f00660f1c202818d011246f448e83ef00f609a41978461008a01e48768055006e025421780d91f3d01566e385db0c823702022c061022e515c1c882c90b22043407840398a7e02340c6924300c2045c0c78033078e02248de80d500f60bac0228391072600e407f80550361011629f808d2486018408b818f00660f1c202818d011246f448e80d507de01ec1758269282e2a340e0871b2302019c0228d99085e3982033c19913aa0a1a022c1c10e3a1d3c38f804513be396402ac6b70da501161168639068a368435b8da4806714fc0c6807b188621dc033804b028600cc8df941711b208542e181c68067019c0cc853f037e10ac1d440098a7e025c030808d0052490c08b92bb006605fc004893080674aec05a80af00c201ec29f808d012e00a492180010aa2515c019818b06160154010804508320eac04e800f094e151c315845525ee2ffa04ecc1f0c521b44407880b0f0a1fec02f809c808b0f241f0809f00fa0dcc0228a2e813f003c253829f27c60b0a03ecc01101e202c3c787fb00fa027644d8242812f15cc000408d80f64baa02cc893007e243a012c69112e2009408e821e80830b5c19a869f0e8a1d3404e82f9064e0714192403d86d206ac909403980e646fc2f1402392ee133a002c571011a0e3c03d82b3244a0e4428080590106485c002818f007a0102002c0cd28260e343898323013e05fc132817b0276001401c88fb0912032400d8022807311740f34005807208b400287a702ae3bea02cd2bb00b24aec8e980a5005e020c1a8408da44a01ec00680f7003e029495d857706a102160a481b10ed2011a040d1f10ba101ee2b88000808301040ac818680eb528405b4069831a062c1ac81e480a718b415b88950bc901461648122806700c4180402f87120032011c00d071205e49b080231d5204ec0178e04804700341c7817900660e249b0839100460e347d280ed13ce3dc40c193a1206e1be481a40238046020c0c54023801a0e3c0bc838926c200cc0288145000e0d340bb802300a603740888271164608cc0348199108a3942034c0b31e122a040318a79062e0c843a988fa80a73bec724884501e61ad4083933d1649008e011817880a306b47d990e103064e8406e904d0df2412a019c00d07124d840b6807b00660bc401181ac806700341c4936102da3aa4017c1931d2e008e843808513a500360408163000e020c029800d04ce05dc0b78003243a008c01783950ae615c48ed801b00664d848f087d3007e0c0c097829302a100ce2c885a50c8203fc053824512c6164484b842b01f900be00d8081001a1f7c90e826702de008c029800710ce00cc034807500a20e4c2b881b10142) (ReplayFast.packedGroup 6 0x1b2436380190016001c05f810b017e0dac0058007001e202c3fd8009002e0a22003c0070891006600d807709920654504803f0249005e0058629017e0c7c0b2836b002e280c01f889b140d005e0048a78802b002c3148387001e203c406880b0e761ea43d287fb0d921b1c00b8699002a006400d8009099200741de86470542009c01a80310aa20004010401d80160e1c007880f0f52202c3fd86c90d8e005c01c8629002a006400d873b08aa009c01a801c807318a43c085eb0e1100d60268049053a093c48540278016002400d890706d60594446401d80160e1c007880b0ff61b1c00a801908ba203c3d481f300361b2400b8699101a1e942d580270c820072013c00b070e0e2c7ce40258e12054c3f1401580160e1c007880b0ff61b2436380170d3220343d2880f0f521cec39a8629213e09ec15b87b90532094c14d8647044a02ec2f4819f1f3a0e3c00a8f99275605a450983591dd100660058387001e202c3fd86c90d8e005c40687a5101e1ea400c802505d6525c4f78839106a009c2e7873f00dd009e1c3802705720bac34c8031077a1c243f1833d05de0ffc2548f8d267a10bc0ef93611b8d00c62f4838b007100ae11f8573242a1adc7d940278d3218a44fe8647006a173c228819f1f3a0e3c02240258032002c1c3800f10161fec36486c7002e203c3d4873b004a009c015803f11364584523402b9422093c91c8022804f002c1c3800f10161fec3648641004e0a840114027807e002c1c3800f10161fec44d82a1148d00961c3801d8e120cbc1c583948033002c1c3800f10161fec36486c7002e20343d2874d0e8a01dc1478019003a132415c82bb0d320e1c423884314321cfc36686610dc61a3419a82d70bd204ac42c857f0dd6080c24987230411007603b803f032900660058387001e202c3fd86c90d8e005c407828f00ee00343618699101a1e943d4873b0c5227f414d8647071e173c2f584c91086067c7cc8335189628642b881f90225005e0058387001e202c850880f0e7618a403680170022034c00c8077099229a200cc38b14863e7432b87b68023006c0048010802f0a3c00d8009002e2d02008c00b0512525c5c582b10541003e0058af918024d3c2a8855d00022f4a005c00b007e163c007802f001a006c03b83910022296c55d885d060e18b41248083021e1b1c2108d270f590046008800f001a0e4400580770036001c017803f0b1e30c45628a6b16da26ec4db82b70106069444d400f801e002c01f8bbd16862e6c44d87ff0f3600645d480118106004200cc0010aa2492c00e401191361fe489287ff0f2a20043c2854701a2456a007c00b007e0d340078b7d16ba004400c94c316b62bfa00cc00b007e003c5ae8b7d069a163c30e828f0d92092c40087ff01061cd43d2801906e6015c0b1835b05aa00940c791c10625009608d835903a205f405280610dd22d8ca3783948033009c5db4011801e240c47f8b7d069a002c01f858f0c1a04341c5862d0022066c30e828f061a142c0558fb7112a014c11586550fda067a008c00f16fa0d34005803f0c1a18b41c5810d16ba163c05e80090462494c88e88010ffe0ad43d487a5072a517c3f4808316ee07dc3338d6700c21ab4a0b83d2801f003c16d800b007e163c5f88377069a1a7c2468a5b0012494c3fc90bb002218343fe926b02c604dc2a586668023002c00492530ffe1e941a6803f0b1e0b24a618bff0bbe19fc19c86bb0cee075c19780832692411c082813713b205ac566400b82e2002c017800f00220cbc00c8af501922b8c0158bf10d3e288c0f88b290bbe1aec3f987ed272e1fec08040198022002c00c82c9071e03bc0214019801600bc0078171204a1b2440087ff0ff21e3c3d290bb004a00ec5a180190dc62e6c281801c804b1e940188a448023002c017800f02e20044a5090250d9220043ff87f90f1e1e9485d8025007a00ec018cb13051e1234018403d801600bc00894a102e2409436487f9217600943ff87a50e8a21440078b430032042419a86e31736020c17c8d3b091d00ee1b4923b242600f40d7844d16a1009657a8ae32476288a008c373001600bc007801116862bd400c8b9b0e320072008c08300220dcc0b8802506d647c4013c163031a062c1ac81c8804b002c017800f02e20324571848917e21a7c0158a2303e22ca403280251642051c0b5854516322b7c1e18551004d009657188c9119a020c00080610ae62c0c1318b1908aa04c42828ef50f4e3c72008c391001600bc00781710106004401280c915c62fc434f8a2303e22ca42ef802b02ba5004032911d075610ac2808545003e12e40c08359000215cc788402b8c562c0a012c39101060dcc1b591f11f36058c0c8818b06b2106a008cb4315ea006419a8b9b0a8e404a005c00f02e2004403b800b164200943ff8600804b002c00880771642006c511800d15122b8c00388cd11920e440b887a5002a20043004015856e020c34f862d0e761ea43dc82530c8e08040da819f1f45002e0088077001a0e4400d800702e200944428889152a018c5068ac5066a1b24005808b0ffe0e3c39387a520223ea423692af0dc60af415f8014804b0e4431680250056092415b909f06de0e3c13c80ab1f3620043ff90110076076c39d87a90f4a1acc14d819f0c8d00ae1478a6b0c020b5c19a869f10ca)) (q (ReplayFast.packedGroup 5 0x3400a8ba717320004030807b007e07c42a88b8b0562059c5a286d1083a4a5c40780130f1e18ec226807f017200b4099400d80120014006800b06fe003c40587fb0de6013c36340098016001c002800d005e18a434c801106fe059402d800f10161fec3638009143e012c0644011805e0044363801703e20024314801f0036203c40693970e9a2bb40e183850cc1005e36380091136065401b800115ce1544a5b880d0e9a22040f08660802300bc3fc9089003500160058007005e004400b80190036003440587fb007e06540058007052200bc0068011002e006400d880f10161fec363801d0042018400280010aa21ea41c28039101a1e943c7803f05d61a6431480290a8e01f402c8913039e2e3c1e591ff08aa51142d5802a804300042a880610036203c3d483850072202c3fd86c7101a1e943a6878f007e0bac34c8629065e1c242e0944d0bd2151c02c81cf171e00cc8ff850705b9007601f88808037162ca5b85510aba000459d40198022002c314831f008d005e0058011001a001c00c880b0ff61b24038800d0016001c008801910161fec364880d0e9a203c3d48699005e18a403783850036173c2eb80130042007400b86468043284419a86cd14e6168406b401d8022006c2ef800b000e00bc006801910161fec364880f00de0e14363853f0f0a18a417f827501922bb434884c90cf2018423c8ae5000a12dc1d5805e8037002c00680070022006440787a9005e202c3fd86c9101a1e94037838500721b1c29f88110e2a1a6414886290c864abc10b94cf185a009444b8a1111260324070855107fe1bbc254826b091243c438081b90262058c0de818b01360d640618ca1087a1f4200cc699005e4d3ca5b94a506fe15442ae8001170500460068007005e002c3148011063e006407186c90ff242242c58b408033002c3148011063e001c01f8bfb002b001c017800b0c52132444d8ba70ff2000403090890aa22d143684011800e00bc0058a4306fe003c40587fb0de6226c353400d800e00bc005862906ce1a1c33e813d02e22ac4a61831f14b1001e0058629000e192432583670d0e19f40368ab914b22c5400d880f1562093ca318bc4800f002c3148007070e005400782b50722203c406880b001a1cec3d487a50ff60a6c32382170d921b1c00c800900221a6401c84c908aa00840138061033e001486480408033001c00a83910032002c1c3800f10161fec31482b5101e1ea432386c710fe00fc29f883d085e065408d80610fea04e40f280ea8033002c0038387001e202c3fd86c90c52005415a880f0f52191c1c8800d002f115401140078016001c007880b0ff6) (ReplayFast.packedGroup 0 0xc0058629000e00bc00284c90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29298 : (runProg 6 (evenMask 217) (s29298,get4 s29298 0) p29298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h62 h64 h78 h91 h94 h96 h102 h103 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s29298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7535,(R u1 Z6 1)⟩,⟨Z922,(R (R Z4728 u124 124) u127 127),Z922,Z922⟩,⟨(R u4 Z1837 4),(R Z5779 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6895,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4240 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,Z5200,Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z7024,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4366 u91 91) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R Z5370 u103 103) u124 124),Z1317,Z1317⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z685 78),(R Z4588 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1570 15),(R Z5533 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6657,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3671,(R Z7399 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3954,(R Z7648 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5085 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5813 u120 120) u127 127),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2752 117),Z6915,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4272 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z5231 u120 120),Z1161,Z1161⟩,⟨Z2163,(R Z6173 u80 80),Z2163,Z2163⟩,⟨(R u57 Z3010 57),(R Z7073 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4404,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1350,(R Z5396 u127 127),Z1350,Z1350⟩,⟨Z2308,(R Z6456 u94 94),Z2308,Z2308⟩,⟨Z3488,Z7245,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z714 15),Z4627,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1692 65),(R Z5558 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6726,Z2601,Z2601⟩,⟨Z3729,(R Z7429 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4154,Z7699,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5111 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z5914 u94 94),Z1984,Z1984⟩,⟨Z2878,(R Z6939 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z301 15),(R Z4298 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1203 u32 32),(R Z5288 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2188,(R Z6234 u80 80),Z2188,Z2188⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7123,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4530 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1417 u32 32),(R (R Z5428 u91 91) u124 124),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u38 Z2353 38),(R Z6533 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3548,Z7275,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4674,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1761 u102 102),(R Z5711 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2649,(R Z6787 u80 80),Z2649,Z2649⟩,⟨Z3786,(R Z7453 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4185 u127 127),Z7801,(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R Z5162 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2055 u48 48),Z6022,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2932 121),Z6986,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4337 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5324 u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R (R Z6309 u80 80) u94 94),Z2221,Z2221⟩,⟨Z3325,Z7183,Z3325,Z3325⟩⟩,⟨⟨(R Z595 u80 80),Z4565,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1495 u94 94),(R (R Z5478 u91 91) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2419 15),Z6573,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3599,(R Z7301 u80 80),Z3599,Z3599⟩⟩,⟨⟨Z887,(R Z4700 u124 124),Z887,Z887⟩,⟨Z1794,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1794,Z1794⟩,⟨Z2678,Z6835,Z2678,Z2678⟩,⟨Z3833,(R Z7477 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,Z7586,(R u1 Z10 1)⟩,⟨Z940,Z5065,Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z5785 u120 120) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),(R Z6902 u80 80),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4251 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R Z5207 u127 127),Z1125,Z1125⟩,⟨Z2136,(R Z6110 u80 80),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7034,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4378 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,Z5376,Z1334,Z1334⟩,⟨Z2256,Z6390,Z2256,Z2256⟩,⟨Z3417,Z7224,Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4600,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1581 96),(R (R Z5538 u103 103) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6674,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3680,(R Z7407 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4125,Z7655,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5092 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u38 Z1926 38),(R Z5828 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u53 Z2808 53),(R Z6922 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4276,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,(R Z5260 u103 103),Z1174,Z1174⟩,⟨Z2174,(R Z6194 u94 94),Z2174,Z2174⟩,⟨(R u57 Z3014 57),(R Z7079 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,(R Z4408 u120 120),Z493,Z493⟩,⟨Z1365,(R Z5407 u127 127),Z1365,Z1365⟩,⟨(R Z2320 u61 61),Z6478,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3495,(R Z7254 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z718 15),(R Z4634 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1706,(R Z5565 u127 127),Z1706,Z1706⟩,⟨Z2607,Z6752,Z2607,Z2607⟩,⟨Z3735,(R (R Z7434 u80 80) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4160,Z7723,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5140 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,(R Z5970 u80 80),Z1998,Z1998⟩,⟨(R u57 Z2914 57),(R Z6943 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4309 u127 127),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),(R Z5302 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2196,(R Z6253 u94 94),Z2196,Z2196⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z7139,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4539 u103 103) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),(R (R Z5456 u91 91) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2375 112),(R Z6541 u94 94),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3572,Z7281,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z825 1),(R Z4679 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨Z2662,Z6797,Z2662,Z2662⟩,⟨Z3794,(R Z7457 u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4194 u91 91),Z7810,(R u4 Z153 4)⟩,⟨Z1076,(R Z5169 u124 124),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6046,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z6997 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5331,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,(R Z6318 u80 80),Z2225,Z2225⟩,⟨Z3341,(R Z7190 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z614 15),Z4570,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1505,(R (R Z5484 u91 91) u120 120),Z1505,Z1505⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6594,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3620,(R Z7333 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z895,(R Z4708 u127 127),Z895,Z895⟩,⟨Z1815,(R Z5757 u120 120),Z1815,Z1815⟩,⟨Z2683,Z6852,Z2683,Z2683⟩,⟨Z3854,(R Z7484 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7633 u94 94),(R u1 Z16 1)⟩,⟨Z956,Z5074,Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z5795 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6907 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4256 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5218 u91 91) u120 120),Z1129,Z1129⟩,⟨Z2147,(R Z6129 u94 94),Z2147,Z2147⟩,⟨(R u121 Z2980 121),Z7048,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨Z1338,(R Z5381 u127 127),Z1338,Z1338⟩,⟨(R Z2268 u48 48),(R Z6409 u94 94),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z706 15),(R Z4608 u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5543,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,Z6694,Z2560,Z2560⟩,⟨Z3686,(R Z7414 u80 80),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u91 91),Z7663,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5098 u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u38 Z1942 38),(R (R Z5836 u124 124) u127 127),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2818 53),Z6926,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4282,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,(R (R Z5267 u103 103) u127 127),Z1179,Z1179⟩,⟨Z2178,Z6209,Z2178,Z2178⟩,⟨Z3060,Z7103,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z512 15),(R Z4418 u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1396,(R (R Z5412 u120 120) u124 124),Z1396,Z1396⟩,⟨Z2336,Z6497,Z2336,Z2336⟩,⟨Z3506,Z7261,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z722 15),(R Z4638 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u38 Z1724 38),(R Z5576 u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2611,Z6760,Z2611,Z2611⟩,⟨Z3756,(R Z7440 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4168,(R Z7736 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),Z5149,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6968,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4314 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z5311 u124 124) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2210,Z6270,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7173 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4544 u103 103) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1452,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1452,Z1452⟩,⟨Z2401,(R Z6549 u94 94),Z2401,Z2401⟩,⟨Z3585,Z7288,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z849 65),(R Z4689 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,(R (R Z5728 u103 103) u120 120),Z1776,Z1776⟩,⟨Z2667,Z6820,Z2667,Z2667⟩,⟨Z3803,(R Z7464 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4214,Z7820,(R u4 Z157 4)⟩,⟨Z1087,(R Z5186 u127 127),Z1087,Z1087⟩,⟨(R u57 Z2099 57),Z6058,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2941 121),Z7004,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R Z4352 u91 91),Z387,Z387⟩,⟨Z1300,(R Z5336 u120 120),Z1300,Z1300⟩,⟨Z2234,(R Z6333 u80 80),Z2234,Z2234⟩,⟨Z3355,(R Z7194 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z632 78),(R Z4575 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5496 u91 91) u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6614,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3637,Z7340,Z3637,Z3637⟩⟩,⟨⟨Z903,(R (R Z4712 u120 120) u124 124),Z903,Z903⟩,⟨(R u4 Z1822 4),Z5763,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6861,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3861,Z7503,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R Z7644 u94 94),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),Z5080,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1865,(R Z5806 u127 127),Z1865,Z1865⟩,⟨(R u117 Z2745 117),Z6911,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4260,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1153,Z5225,Z1153,Z1153⟩,⟨Z2157,Z6150,Z2157,Z2157⟩,⟨(R u57 Z3000 57),(R Z7068 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4388,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1344,(R Z5389 u127 127),Z1344,Z1344⟩,⟨(R u112 Z2279 112),Z6426,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3469,Z7236,Z3469,Z3469⟩⟩,⟨⟨(R u15 Z710 15),(R Z4618 u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),(R Z5548 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6720,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3718,(R Z7423 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4135,(R Z7688 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5106,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u38 Z1949 38) u54 54),(R (R Z5859 u120 120) u127 127),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u53 Z2822 53),(R Z6935 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,Z4290,Z281,Z281⟩,⟨Z1189,(R Z5274 u124 124),Z1189,Z1189⟩,⟨Z2184,Z6218,Z2184,Z2184⟩,⟨(R Z3073 u64 64),Z7110,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4518 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1404,(R Z5421 u91 91),Z1404,Z1404⟩,⟨Z2345,Z6514,Z2345,Z2345⟩,⟨Z3536,Z7268,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z728 15),(R Z4646 u127 127),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1740,(R (R Z5581 u120 120) u124 124),Z1740,Z1740⟩,⟨Z2635,(R Z6781 u80 80),Z2635,Z2635⟩,⟨Z3778,(R (R Z7447 u80 80) u94 94),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4175 u120 120),Z7784,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z5154 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2036,Z5998,Z2036,Z2036⟩,⟨(R u57 Z2927 57),Z6977,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4330 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5318 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,(R Z6298 u80 80),Z2215,Z2215⟩,⟨(R Z3237 u61 61),Z7179,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u68 Z581 68),Z4554,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u61 61),(R (R Z5469 u91 91) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2415,(R Z6557 u94 94),Z2415,Z2415⟩,⟨Z3593,(R (R Z7297 u80 80) u94 94),Z3593,Z3593⟩⟩,⟨⟨Z869,(R Z4693 u120 120),Z869,Z869⟩,⟨Z1789,(R (R Z5739 u103 103) u120 120),Z1789,Z1789⟩,⟨Z2672,(R Z6829 u94 94),Z2672,Z2672⟩,⟨Z3827,(R Z7472 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4224,Z7827,(R u68 Z162 68)⟩,⟨(R Z1098 u54 54),(R Z5193 u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2115 121),Z6066,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2945 121),Z7010,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4356 u91 91) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1311,(R Z5364 u103 103),Z1311,Z1311⟩,⟨Z2238,Z6354,Z2238,Z2238⟩,⟨Z3373,(R Z7198 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z644,(R Z4579 u124 124),Z644,Z644⟩,⟨Z1566,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1566,Z1566⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6638,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3644,Z7367,Z3644,Z3644⟩⟩,⟨⟨Z914,(R (R Z4720 u120 120) u127 127),Z914,Z914⟩,⟨(R u4 Z1831 4),Z5774,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6884,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3873,Z7520,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,Z7567,(R u1 Z7 1)⟩,⟨Z928,Z5057,Z928,Z928⟩,⟨(R u4 Z1838 4),(R Z5780 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6897,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4242 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,Z5202,Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z6085,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z7027,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4367 u91 91) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z5372 u103 103) u127 127),Z1328,Z1328⟩,⟨Z2245,Z6374,Z2245,Z2245⟩,⟨Z3412,Z7215,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z687 78),Z4590,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1571,(R Z5534 u103 103),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6658,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3674,(R Z7400 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3962 u124 124),(R Z7649 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z5087 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R (R Z5815 u124 124) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z6917 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4273,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R Z5232 u124 124),Z1163,Z1163⟩,⟨Z2164,(R Z6174 u80 80),Z2164,Z2164⟩,⟨(R u57 Z3011 57),(R Z7076 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z482,(R Z4405 u120 120),Z482,Z482⟩,⟨Z1358,Z5403,Z1358,Z1358⟩,⟨(R Z2316 u61 61),Z6458,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3489,Z7246,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z715 15),Z4629,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6728,Z2602,Z2602⟩,⟨Z3730,(R Z7430 u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4157,Z7706,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5112 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1985,Z5954,Z1985,Z1985⟩,⟨(R (R Z2880 u54 54) u64 64),(R Z6940 u80 80),(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨Z304,(R Z4300 u120 120),Z304,Z304⟩,⟨Z1205,(R Z5289 u124 124),Z1205,Z1205⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7124,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4533 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1419 u32 32),(R (R Z5430 u91 91) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u62 Z2354 62),(R Z6534 u94 94),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨Z1762,(R (R Z5713 u103 103) u120 120),Z1762,Z1762⟩,⟨Z2658,(R Z6789 u80 80),Z2658,Z2658⟩,⟨Z3787,(R Z7454 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4186 u127 127),Z7803,(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R Z5164 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6034,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2933 121),Z6989,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4338 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z5326 u91 91) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R Z6310 u80 80) u94 94),Z2222,Z2222⟩,⟨Z3327,Z7184,Z3327,Z3327⟩⟩,⟨⟨Z599,Z4566,Z599,Z599⟩,⟨(R Z1496 u94 94),(R (R Z5480 u91 91) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2420 15),Z6578,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3601,(R Z7302 u80 80),Z3601,Z3601⟩⟩,⟨⟨Z888,(R Z4705 u127 127),Z888,Z888⟩,⟨Z1805,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1805,Z1805⟩,⟨Z2679,(R Z6839 u94 94),Z2679,Z2679⟩,⟨Z3835,(R Z7480 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7593 u94 94),(R u1 Z12 1)⟩,⟨Z941,(R Z5070 u124 124),Z941,Z941⟩,⟨(R u68 Z1854 68),(R (R Z5787 u124 124) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6904,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4252 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1126 u94 94),(R Z5208 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2137,Z6114,Z2137,Z2137⟩,⟨(R u57 Z2954 57),(R Z7038 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4379 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),Z5377,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2258,Z6394,Z2258,Z2258⟩,⟨Z3418,Z7227,Z3418,Z3418⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4601,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5539 u103 103) u124 124),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6678,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3682,(R Z7408 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4126,Z7656,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5093 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u38 Z1935 38),(R Z5831 u127 127),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2809 53),Z6923,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4278,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5262 u103 103),Z1176,Z1176⟩,⟨Z2175,Z6197,Z2175,Z2175⟩,⟨(R u57 Z3015 57),(R Z7080 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4409 u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1366,(R Z5408 u120 120),Z1366,Z1366⟩,⟨(R Z2321 u61 61),Z6486,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3496,Z7257,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z719 15),(R Z4635 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨Z2608,Z6755,Z2608,Z2608⟩,⟨Z3737,(R Z7435 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4165,Z7724,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5142 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2000,Z5974,Z2000,Z2000⟩,⟨(R u57 Z2916 57),(R Z6944 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4310 u127 127),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),(R Z5306 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,(R Z6254 u94 94),Z2198,Z2198⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7143,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4540 u103 103) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5458 u91 91) u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6542 u94 94),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3574,Z7284,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z4680 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5721 u103 103) u120 120),Z1770,Z1770⟩,⟨Z2663,Z6800,Z2663,Z2663⟩,⟨Z3799,(R Z7458 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4196 u91 91),Z7812,(R u4 Z154 4)⟩,⟨Z1078,(R Z5171 u127 127),Z1078,Z1078⟩,⟨(R u57 Z2093 57),Z6049,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2938 121),(R Z6998 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4348 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5332,Z1288,Z1288⟩,⟨Z2228,(R Z6322 u80 80),Z2228,Z2228⟩,⟨Z3351,(R Z7191 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z615 15),Z4572,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u62 Z1507 62),(R (R Z5485 u91 91) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u112 Z2481 112),Z6602,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3625,Z7334,Z3625,Z3625⟩⟩,⟨⟨Z897,(R (R Z4709 u120 120) u124 124),Z897,Z897⟩,⟨(R Z1816 u103 103),(R Z5758 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,Z6857,Z2684,Z2684⟩,⟨Z3858,(R Z7486 u80 80),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7639,(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R Z5077 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z5802,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6908,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z4257,Z175,Z175⟩,⟨Z1134,(R (R Z5219 u91 91) u124 124),Z1134,Z1134⟩,⟨Z2149,(R Z6130 u94 94),Z2149,Z2149⟩,⟨(R u121 Z2981 121),Z7050,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4383,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1339 u94 94),Z5384,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2269 112),(R Z6410 u94 94),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3441,Z7233,Z3441,Z3441⟩⟩,⟨⟨(R u15 Z707 15),(R Z4609 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5545,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2576,Z6702,Z2576,Z2576⟩,⟨Z3691,(R Z7417 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u91 91),Z7674,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5099 u91 91) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z5853 u120 120),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u53 Z2819 53),Z6928,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4283,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1180,Z5269,Z1180,Z1180⟩,⟨Z2179,Z6210,Z2179,Z2179⟩,⟨Z3061,Z7105,Z3061,Z3061⟩⟩,⟨⟨Z517,(R Z4419 u127 127),Z517,Z517⟩,⟨Z1397,(R (R Z5414 u120 120) u127 127),Z1397,Z1397⟩,⟨Z2339,Z6501,Z2339,Z2339⟩,⟨Z3521,Z7262,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z723 15),(R Z4639 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1726,(R Z5577 u120 120),Z1726,Z1726⟩,⟨Z2613,Z6761,Z2613,Z2613⟩,⟨Z3763,(R Z7441 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4169,(R Z7764 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z5151,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u38 Z2031 38),(R Z5989 u94 94),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u57 Z2921 57),(R Z6972 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4316 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R Z5313 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),Z7176,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4550 u103 103) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1455,(R Z5464 u91 91),Z1455,Z1455⟩,⟨Z2412,(R Z6550 u94 94),Z2412,Z2412⟩,⟨Z3586,Z7290,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),(R Z4690 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R (R Z5729 u103 103) u124 124),Z1782,Z1782⟩,⟨Z2668,Z6821,Z2668,Z2668⟩,⟨Z3806,(R Z7468 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4216,Z7821,(R u4 Z158 4)⟩,⟨Z1088,(R (R Z5187 u120 120) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z6061 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z7005,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4353 u91 91) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z5337 u124 124),Z1302,Z1302⟩,⟨Z2235,(R Z6334 u80 80),Z2235,Z2235⟩,⟨Z3357,(R Z7195 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z633 78),(R Z4576 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,(R (R Z5498 u91 91) u127 127),Z1553,Z1553⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6618,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3639,Z7350,Z3639,Z3639⟩⟩,⟨⟨Z908,(R (R Z4717 u120 120) u127 127),Z908,Z908⟩,⟨(R u4 Z1825 4),(R Z5764 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6871,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3862,Z7510,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R Z7645 u94 94),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z5082,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z5807 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6912,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4269 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1154,Z5226,Z1154,Z1154⟩,⟨Z2159,Z6154,Z2159,Z2159⟩,⟨(R u57 Z3001 57),(R Z7070 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4390,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1346,Z5391,Z1346,Z1346⟩,⟨(R u112 Z2281 112),Z6442,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3470,Z7239,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z711 15),(R Z4620 u127 127),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1674 1),(R Z5550 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2598,Z6722,Z2598,Z2598⟩,⟨Z3719,(R (R Z7424 u80 80) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4146 u103 103),(R Z7691 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5107,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z5861 u124 124) u127 127),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u117 Z2845 117),(R (R Z6936 u80 80) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4291,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1192,(R Z5276 u127 127),Z1192,Z1192⟩,⟨Z2185,Z6222,Z2185,Z2185⟩,⟨(R Z3074 u64 64),Z7112,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4520 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1409,(R Z5423 u91 91),Z1409,Z1409⟩,⟨Z2346,Z6517,Z2346,Z2346⟩,⟨Z3540,Z7269,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z729 15),(R Z4647 u127 127),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1746,(R (R Z5583 u120 120) u127 127),Z1746,Z1746⟩,⟨Z2639,(R Z6784 u80 80),Z2639,Z2639⟩,⟨Z3780,(R (R Z7449 u80 80) u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4176 u120 120),Z7787,(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z5156 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2040,Z6002,Z2040,Z2040⟩,⟨(R u57 Z2928 57),Z6979,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4332 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z5319 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R Z6301 u80 80),Z2216,Z2216⟩,⟨Z3317,Z7180,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z586 68),Z4556,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u61 61),(R (R Z5470 u91 91) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u15 Z2416 15),(R Z6561 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3594,(R Z7298 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z875,(R Z4696 u120 120),Z875,Z875⟩,⟨Z1790,(R (R Z5740 u103 103) u124 124),Z1790,Z1790⟩,⟨Z2673,Z6830,Z2673,Z2673⟩,⟨Z3828,(R Z7474 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4230,Z7834,(R u68 Z163 68)⟩,⟨(R Z1099 u54 54),Z5194,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2946,Z7018,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4358 u91 91) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1312,(R Z5365 u103 103),Z1312,Z1312⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨Z3375,(R Z7199 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z645,(R Z4580 u124 124),Z645,Z645⟩,⟨(R u15 Z1567 15),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6642,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3645,Z7385,Z3645,Z3645⟩⟩,⟨⟨Z915,(R (R Z4725 u124 124) u127 127),Z915,Z915⟩,⟨(R u4 Z1833 4),(R Z5775 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6886 u80 80),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3874,(R Z7522 u94 94),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R Z7568 u94 94),(R u1 Z8 1)⟩,⟨Z935,Z5059,Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5782 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6898,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4249 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1123 u94 94),(R Z5204 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6089,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7028,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4368 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,Z5373,Z1329,Z1329⟩,⟨Z2250,Z6378,Z2250,Z2250⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),Z4592,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1572 15),(R Z5536 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6666,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3675,(R (R Z7401 u80 80) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3970 u127 127),(R Z7650 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5088 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R Z5825 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z6920,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),Z4274,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,(R Z5234 u127 127),Z1167,Z1167⟩,⟨Z2166,Z6182,Z2166,Z2166⟩,⟨(R u57 Z3012 57),(R Z7077 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4406 u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1363,(R Z5404 u120 120),Z1363,Z1363⟩,⟨(R Z2318 u61 61),Z6462,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3491,(R Z7248 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z716 15),Z4632,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),(R Z5562 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6729,Z2605,Z2605⟩,⟨Z3732,(R Z7431 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4158,Z7708,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5114 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨(R (R Z2881 u54 54) u64 64),(R Z6941 u80 80),(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4302 u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z5291 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2191,Z6242,Z2191,Z2191⟩,⟨(R u62 Z3177 62),Z7126,(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4536 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R (R Z5454 u91 91) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6537 u94 94),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3566,Z7279,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4677 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),(R (R Z5714 u103 103) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2660,(R Z6790 u80 80),Z2660,Z2660⟩,⟨Z3789,(R Z7455 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4187 u127 127),Z7805,(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),Z5166,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z6990,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4339 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5329 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z6314 u80 80),Z2223,Z2223⟩,⟨Z3331,Z7185,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z611 15),Z4567,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1497 u94 94),(R Z5482 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2421 15),Z6585,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3603,(R Z7303 u80 80),Z3603,Z3603⟩⟩,⟨⟨Z891,(R Z4706 u127 127),Z891,Z891⟩,⟨(R Z1813 u103 103),Z5753,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2680,Z6850,Z2680,Z2680⟩,⟨Z3837,(R Z7481 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,Z7615,(R u1 Z13 1)⟩,⟨Z944,(R Z5072 u127 127),Z944,Z944⟩,⟨(R u68 Z1857 68),(R Z5792 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6905,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4253 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1127 u94 94),(R (R Z5211 u91 91) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨(R u57 Z2955 57),Z7044,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4380 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R Z5378 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2264 u48 48),Z6402,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3420,(R Z7228 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4604,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 Z1637 96),(R (R Z5541 u103 103) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3683,(R Z7409 u80 80),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4127,Z7657,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5094 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u38 Z1937 38),(R (R Z5832 u120 120) u124 124),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2810 53),Z6924,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4280,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R Z5264 u103 103) u120 120),Z1177,Z1177⟩,⟨Z2176,Z6202,Z2176,Z2176⟩,⟨(R u121 Z3039 121),Z7087,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4410 u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1367,(R Z5409 u124 124),Z1367,Z1367⟩,⟨Z2325,(R Z6493 u94 94),Z2325,Z2325⟩,⟨Z3498,Z7259,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z720 15),(R Z4636 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1715,(R Z5573 u120 120),Z1715,Z1715⟩,⟨Z2609,Z6756,Z2609,Z2609⟩,⟨Z3739,(R Z7438 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4166,Z7727,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5144 u103 103) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z6950,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4311 u127 127),Z334,Z334⟩,⟨(R u96 Z1216 96),(R (R Z5307 u120 120) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2204,Z6258,Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z7155,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4541 u103 103) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1447,Z1447⟩,⟨(R u78 Z2381 78),(R Z6545 u94 94),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4682 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5722 u103 103) u124 124),Z1771,Z1771⟩,⟨Z2665,Z6816,Z2665,Z2665⟩,⟨Z3800,(R Z7459 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4198,Z7818,(R u4 Z155 4)⟩,⟨Z1081,(R Z5180 u124 124),Z1081,Z1081⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z7001,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4349 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1289,Z5334,Z1289,Z1289⟩,⟨Z2230,(R Z6326 u80 80),Z2230,Z2230⟩,⟨Z3352,(R (R Z7192 u80 80) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z624 u14 14),(R Z4573 u120 120),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u62 Z1509 62),(R (R Z5487 u91 91) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6606,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩,⟨⟨Z899,(R (R Z4710 u120 120) u124 124),Z899,Z899⟩,⟨(R Z1817 u103 103),(R Z5760 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,Z6858,Z2690,Z2690⟩,⟨Z3859,Z7501,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3910,Z7641,(R u1 Z18 1)⟩,⟨Z966,Z5078,Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z5803 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6909,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4258,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5221 u91 91) u127 127),Z1135,Z1135⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨(R u121 Z2982 121),Z7051,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4384,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1340 u94 94),(R Z5386 u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2273 112),Z6414,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3465,Z7234,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z708 15),(R Z4610 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5546,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R Z2581 u54 54),(R Z6716 u80 80),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3710,(R Z7420 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4133,Z7679,Z35⟩,⟨(R u68 Z1002 68),(R (R Z5101 u91 91) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u38 Z1947 38) u54 54),(R Z5854 u124 124),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u53 Z2820 53),Z6929,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4284,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨Z3068,(R Z7108 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z523,(R Z4420 u127 127),Z523,Z523⟩,⟨Z1398,(R (R Z5416 u124 124) u127 127),Z1398,Z1398⟩,⟨Z2342,Z6502,Z2342,Z2342⟩,⟨Z3531,Z7263,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z724 15),(R Z4640 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u38 Z1729 38),(R Z5578 u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2623,Z6762,Z2623,Z2623⟩,⟨Z3775,(R Z7442 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4173 u120 120),Z7772,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),Z5152,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u38 Z2033 38),(R Z5990 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u57 Z2922 57),Z6973,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4326 u91 91) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5316 u91 91) u103 103),Z1235,Z1235⟩,⟨Z2213,(R Z6294 u80 80),Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),Z7177,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4551 u103 103) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u61 61),(R Z5465 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2413,(R Z6553 u94 94),Z2413,Z2413⟩,⟨Z3589,(R Z7295 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z859,(R Z4691 u127 127),Z859,Z859⟩,⟨Z1787,(R (R Z5731 u103 103) u127 127),Z1787,Z1787⟩,⟨Z2669,Z6823,Z2669,Z2669⟩,⟨Z3823,(R Z7469 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4218,Z7824,(R u68 Z160 68)⟩,⟨Z1090,(R (R Z5189 u120 120) u127 127),Z1090,Z1090⟩,⟨(R u57 Z2102 57),(R Z6062 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),Z7006,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4354 u91 91) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5339 u127 127),Z1305,Z1305⟩,⟨Z2236,(R Z6342 u80 80),Z2236,Z2236⟩,⟨Z3359,(R Z7196 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z634 78),(R Z4577 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1564,(R (R Z5499 u91 91) u120 120),Z1564,Z1564⟩,⟨(R u112 Z2491 112),Z6622,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3641,(R Z7353 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z911,(R (R Z4718 u120 120) u127 127),Z911,Z911⟩,⟨(R u4 Z1827 4),(R Z5765 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u120 120),Z6872,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3866,Z7517,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R Z7646 u94 94),(R u65 Z23 65)⟩,⟨Z970,Z5083,Z970,Z970⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5808 u124 124),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2748 117),Z6913,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4270 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z5227,Z1155,Z1155⟩,⟨Z2161,Z6162,Z2161,Z2161⟩,⟨(R u57 Z3002 57),(R Z7071 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4398,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1347,(R Z5393 u120 120),Z1347,Z1347⟩,⟨(R Z2292 u124 124),(R Z6453 u94 94),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3471,Z7242,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z712 15),Z4625,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1680,(R Z5555 u120 120),Z1680,Z1680⟩,⟨Z2599,Z6723,Z2599,Z2599⟩,⟨Z3726,(R Z7425 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4150,(R Z7692 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5109,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,(R (R Z5867 u124 124) u127 127),Z1981,Z1981⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z6937 u80 80),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u15 Z290 15),Z4293,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1195,(R Z5284 u127 127),Z1195,Z1195⟩,⟨Z2186,Z6224,Z2186,Z2186⟩,⟨(R Z3075 u64 64),Z7114,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4522 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1410,(R Z5425 u91 91),Z1410,Z1410⟩,⟨Z2347,Z6518,Z2347,Z2347⟩,⟨Z3546,Z7272,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z730 15),(R Z4648 u127 127),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1752,(R (R Z5585 u124 124) u127 127),Z1752,Z1752⟩,⟨Z2647,(R Z6785 u80 80),Z2647,Z2647⟩,⟨Z3782,(R (R Z7450 u80 80) u94 94),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4178 u124 124),Z7789,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z5159,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z2042 38),Z6006,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6980,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4334 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R Z5321 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R Z6302 u80 80),Z2219,Z2219⟩,⟨Z3321,Z7181,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z587 68),Z4558,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1473 u61 61),(R (R Z5472 u91 91) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u15 Z2417 15),(R Z6562 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3595,(R Z7299 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z882,(R Z4697 u124 124),Z882,Z882⟩,⟨Z1791,(R (R Z5742 u103 103) u127 127),Z1791,Z1791⟩,⟨Z2674,Z6831,Z2674,Z2674⟩,⟨Z3829,(R Z7475 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4233,Z7835,(R u68 Z164 68)⟩,⟨(R Z1101 u54 54),(R Z5197 u103 103),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7019,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4360 u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z5367 u103 103),Z1313,Z1313⟩,⟨Z2240,(R Z6361 u94 94),Z2240,Z2240⟩,⟨Z3376,(R Z7200 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z651 u79 79),(R Z4585 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1568,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1568,Z1568⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6646,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨Z3647,Z7392,Z3647,Z3647⟩⟩,⟨⟨Z916,(R (R Z4726 u124 124) u127 127),Z916,Z916⟩,⟨(R u4 Z1834 4),(R Z5776 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6889,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3875,(R Z7527 u94 94),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,Z7576,(R u1 Z9 1)⟩,⟨Z938,Z5063,Z938,Z938⟩,⟨(R u68 Z1851 68),(R (R Z5783 u120 120) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6901,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4250 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1124 u94 94),(R Z5205 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6094,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7031,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4377 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,Z5374,Z1330,Z1330⟩,⟨Z2252,Z6382,Z2252,Z2252⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4598,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u15 Z1573 15),(R Z5537 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6673,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3677,(R Z7402 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4122,Z7654,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5091 u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R Z5827 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z6921,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4275,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5258 u103 103),Z1172,Z1172⟩,⟨Z2173,(R Z6193 u94 94),Z2173,Z2173⟩,⟨(R u57 Z3013 57),(R Z7078 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z490,(R Z4407 u120 120),Z490,Z490⟩,⟨Z1364,(R Z5405 u124 124),Z1364,Z1364⟩,⟨(R Z2319 u61 61),Z6477,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3493,(R Z7251 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z717 15),(R Z4633 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1700 65),(R Z5563 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,(R Z6749 u80 80),Z2606,Z2606⟩,⟨Z3733,(R Z7432 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4159,Z7719,Z88⟩,⟨Z1023,(R Z5138 u103 103),Z1023,Z1023⟩,⟨Z1995,Z5966,Z1995,Z1995⟩,⟨(R (R Z2883 u54 54) u64 64),(R Z6942 u80 80),(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4304 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R Z5300 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2194,Z6250,Z2194,Z2194⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7133 u94 94),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4538 u103 103) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),(R (R Z5455 u91 91) u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6538 u94 94),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3570,Z7280,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R Z4678 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),(R (R Z5716 u103 103) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2661,(R Z6791 u80 80),Z2661,Z2661⟩,⟨Z3793,(R Z7456 u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4188 u127 127),Z7806,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5168 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R Z6042 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R Z6992 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4340 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5330,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6316 u80 80),Z2224,Z2224⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z612 15),Z4569,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1498 u94 94),(R Z5483 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2428 112),Z6588,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,(R Z7304 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z892,(R Z4707 u127 127),Z892,Z892⟩,⟨(R Z1814 u103 103),Z5755,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z6851,Z2681,Z2681⟩,⟨Z3841,(R Z7483 u80 80),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7620,(R u1 Z15 1)⟩,⟨Z950,(R Z5073 u91 91),Z950,Z950⟩,⟨(R u68 Z1859 68),(R Z5793 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6906,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4254 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1128 u94 94),(R Z5214 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z6126,Z2140,Z2140⟩,⟨(R u57 Z2956 57),Z7047,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,Z4381,Z436,Z436⟩,⟨(R Z1337 u94 94),(R Z5379 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2267 u48 48),Z6406,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3422,Z7229,Z3422,Z3422⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4606 u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5542,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6690,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3684,(R Z7411 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4128,Z7661,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5096 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u38 Z1939 38),(R (R Z5834 u120 120) u127 127),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2817 53),Z6925,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z4281,Z228,Z228⟩,⟨Z1178,(R (R Z5265 u103 103) u124 124),Z1178,Z1178⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7091,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4417 u127 127),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1394,(R Z5411 u127 127),Z1394,Z1394⟩,⟨Z2328,(R Z6494 u94 94),Z2328,Z2328⟩,⟨Z3505,Z7260,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z721 15),(R Z4637 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u38 Z1723 38),(R Z5574 u124 124),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2610,Z6758,Z2610,Z2610⟩,⟨Z3741,(R Z7439 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4167,(R Z7735 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z5148,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,Z5982,Z2003,Z2003⟩,⟨(R u57 Z2918 57),Z6956,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4312 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2207,Z6262,Z2207,Z2207⟩,⟨(R u62 (R (R Z3183 u54 54) u61 61) 62),Z7160,(R u62 (R (R Z3183 u54 54) u61 61) 62),(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4542 u103 103) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1450,Z1450⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z6546 u94 94),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3583,Z7287,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),(R Z4684 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R (R Z5724 u103 103) u127 127),Z1773,Z1773⟩,⟨Z2666,(R Z6819 u94 94),Z2666,Z2666⟩,⟨Z3801,(R Z7462 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4210 u103 103),Z7819,(R u4 Z156 4)⟩,⟨Z1082,(R Z5182 u127 127),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z6054,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4350 u91 91),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1299,Z5335,Z1299,Z1299⟩,⟨Z2233,(R Z6330 u80 80),Z2233,Z2233⟩,⟨Z3353,(R Z7193 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z631 78),(R Z4574 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 Z1518 62),(R (R Z5495 u91 91) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u112 Z2485 112),Z6610,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩,⟨⟨Z901,(R (R Z4711 u120 120) u124 124),Z901,Z901⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨Z2696,Z6860,Z2696,Z2696⟩,⟨Z3860,(R Z7502 u94 94),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3915 u91 91),(R Z7643 u94 94),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),Z5079,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5804 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z6910,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4259,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R Z5224 u103 103),Z1151,Z1151⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨Z2999,Z7065,Z2999,Z2999⟩⟩,⟨⟨Z464,Z4386,Z464,Z464⟩,⟨Z1343,(R Z5387 u124 124),Z1343,Z1343⟩,⟨(R u112 Z2275 112),Z6418,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3467,Z7235,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z709 15),(R Z4612 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1659,(R Z5547 u120 120),Z1659,Z1659⟩,⟨(R Z2582 u54 54),Z6719,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3713,(R Z7421 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4134,Z7682,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5104 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5856 u127 127),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u53 Z2821 53),(R Z6934 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4289,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1186,(R Z5273 u120 120),Z1186,Z1186⟩,⟨Z2183,Z6217,Z2183,Z2183⟩,⟨Z3072,Z7109,Z3072,Z3072⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4516 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1403,(R (R Z5420 u91 91) u103 103),Z1403,Z1403⟩,⟨Z2344,Z6510,Z2344,Z2344⟩,⟨Z3534,Z7266,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z725 15),(R Z4645 u127 127),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1736,(R Z5580 u127 127),Z1736,Z1736⟩,⟨Z2634,(R Z6780 u80 80),Z2634,Z2634⟩,⟨Z3776,(R (R Z7444 u80 80) u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4174 u120 120),Z7783,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1044,(R Z5153 u120 120),Z1044,Z1044⟩,⟨(R u38 Z2034 38),Z5994,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4328 u91 91) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5317 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,(R Z6297 u80 80),Z2214,Z2214⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7178 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4552 u103 103) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u61 61),(R Z5467 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u15 Z2414 15),(R Z6554 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3591,(R Z7296 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z4692 u127 127),Z864,Z864⟩,⟨Z1788,(R Z5738 u103 103),Z1788,Z1788⟩,⟨Z2671,Z6825,Z2671,Z2671⟩,⟨Z3826,(R Z7471 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4222,Z7825,(R u68 Z161 68)⟩,⟨Z1093,(R (R Z5191 u124 124) u127 127),Z1093,Z1093⟩,⟨(R u121 Z2112 121),Z6065,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z7007,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4355 u91 91) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1310,(R Z5363 u103 103),Z1310,Z1310⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨Z3372,(R Z7197 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z635 78),(R Z4578 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1565 15),(R (R Z5502 u91 91) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6634,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3642,Z7365,Z3642,Z3642⟩⟩,⟨⟨Z913,(R (R Z4719 u120 120) u127 127),Z913,Z913⟩,⟨(R u4 Z1828 4),(R Z5767 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6878,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3868,Z7518,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3943,(R Z7647 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5084 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 (R u38 Z1877 38) 53),(R (R Z5811 u120 120) u124 124),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u117 Z2751 117),Z6914,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4271 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5229,Z1160,Z1160⟩,⟨Z2162,Z6170,Z2162,Z2162⟩,⟨(R u57 Z3003 57),(R (R Z7072 u80 80) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4402,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,(R Z5394 u124 124),Z1349,Z1349⟩,⟨Z2295,(R Z6454 u94 94),Z2295,Z2295⟩,⟨Z3472,Z7243,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z713 15),Z4626,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),(R Z5556 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,Z6725,Z2600,Z2600⟩,⟨Z3727,(R Z7428 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4152,(R Z7693 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z5110,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R (R (R Z5870 u120 120) u124 124) u127 127),Z1982,Z1982⟩,⟨Z2865,(R Z6938 u80 80),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z296 15),Z4296,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1198,Z5286,Z1198,Z1198⟩,⟨Z2187,Z6226,Z2187,Z2187⟩,⟨(R Z3078 u64 64),Z7122,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z546,(R Z4524 u103 103),Z546,Z546⟩,⟨(R Z1415 u32 32),(R (R Z5427 u91 91) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2348,Z6526,Z2348,Z2348⟩,⟨Z3547,Z7273,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z731 15),Z4673,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1760 u102 102),(R Z5709 u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2648,(R Z6786 u80 80),Z2648,Z2648⟩,⟨Z3784,(R (R Z7451 u80 80) u94 94),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4180 u124 124),Z7791,(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),(R Z5161 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z2046 38),Z6018,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u121 Z2930 121),Z6983,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4336 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z5323 u91 91) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z6306 u80 80),Z2220,Z2220⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z592 68),Z4560,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R (R Z5477 u91 91) u120 120),Z1485,Z1485⟩,⟨Z2418,Z6570,Z2418,Z2418⟩,⟨Z3596,(R Z7300 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z885,(R Z4698 u124 124),Z885,Z885⟩,⟨Z1793,(R (R (R Z5747 u103 103) u120 120) u124 124),Z1793,Z1793⟩,⟨Z2677,Z6833,Z2677,Z2677⟩,⟨Z3830,(R Z7476 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4238 u120 120),Z7837,(R u68 Z165 68)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z6078,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4365 u91 91) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5369 u103 103) u120 120),Z1316,Z1316⟩,⟨Z2241,(R Z6362 u94 94),Z2241,Z2241⟩,⟨Z3378,Z7206,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1569 15),(R Z5532 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2507,Z6654,Z2507,Z2507⟩,⟨Z3651,Z7395,Z3651,Z3651⟩⟩,⟨⟨Z917,(R (R Z4727 u124 124) u127 127),Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5778 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z6892,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3876,Z7533,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29298 ok29298)
