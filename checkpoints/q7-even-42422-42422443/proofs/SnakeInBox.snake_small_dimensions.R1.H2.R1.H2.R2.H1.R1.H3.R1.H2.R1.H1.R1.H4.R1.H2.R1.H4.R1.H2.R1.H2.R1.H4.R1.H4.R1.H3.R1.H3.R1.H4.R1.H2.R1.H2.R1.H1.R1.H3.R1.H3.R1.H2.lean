import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s30782 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 12013887651) (lf 138552155930670) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 1022399588314824718) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 7674584206371291693076) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 810742499986800684) (lf 1006739467) (lf 1006739467)) (node (lf 15906349229) (lf 918836583665713206) (lf 15906349229) (lf 15906349229)) (node (lf 52232238784583) (lf 1022407286104293408) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 8560226081394077073430) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 138551350525957) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1135023666812846138) (lf 12416622745) (lf 12416622745)) (node (lf 121510599237829) (lf 1130511271226540092) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 8191291205416773091360) (lf 2056411) (lf 2056411))) (node (node (lf 14832378011) (lf 1135009372221947948) (lf 14832378011) (lf 14832378011)) (node (lf 4362575929) (lf 1144026463994675276) (lf 4362575929) (lf 4362575929)) (node (lf 6241820749) (lf 6125039685380314759180) (lf 6241820749) (lf 6241820749)) (node (lf 3359011) (lf 7231979464182001549372) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 139654889193518) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 1044959917650018318) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 8117423157731438084116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11610988683) (lf 139646432821255) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 963882476215304246) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297862) (lf 1022439171941974048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 8117423161029972967450) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 138552290615374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 7600977398250670227520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 47834326425623) (lf 1130511271360757822) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204511707326) (lf 7674674287159932289060) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14832607373) (lf 1135020367338389548) (lf 14832607373) (lf 14832607373)) (node (lf 5570650179) (lf 963886875201421396) (lf 5570650179) (lf 5570650179)) (node (lf 6376054863) (lf 8117423153333391573004) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 7969876249829001691198) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3178857) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 8043645206227906461748) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022435872601735188) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 7674566193072293806102) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 105562176487478) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 119853479051318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 1022438072698765348) (lf 14027432081) (lf 14027432081)) (node (lf 1126034062429536434) (lf 7674593220167616217120) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10268893333) (lf 126452763508836) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 8043735284817523802176) (lf 16980091067) (lf 16980091067)) (node (lf 999917328870719638) (lf 1022435875957178438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 7674674288259443916838) (lf 3260681) (lf 3260681))) (node (node (lf 14966841505) (lf 1135033561478119468) (lf 14966841505) (lf 14966841505)) (node (lf 117111747289283) (lf 9371981935014948159574) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587343) (lf 6789122473134578204686) (lf 17114587343) (lf 17114587343)) (node (lf 3359035) (lf 8117459212916736180292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 9371900851529957670964) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1130517865746268182) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 8191183113528157863958) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 138550948438074) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 1135012671696404538) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 846777891659677752) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8191201133424225517600) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 138550008201260) (lf 1269899) (lf 1269899)) (node (lf 69823350956079) (lf 1135033562820296768) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825607806998102042) (lf 5903597691702104670220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 8191291208715307974694) (lf 3277077) (lf 3277077))) (node (node (lf 999903581216882830) (lf 954865381221548078) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 118211393167559) (lf 1022405085738827788) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241787937) (lf 6789077440436839301140) (lf 6241787937) (lf 6241787937)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 116554944118830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 1022408384407977998) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 7231871355800711905300) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 138550008913964) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 981886979388424246) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 1130504672277626912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958095) (lf 8560289131788860375062) (lf 1958095) (lf 1958095))) (node (node (lf 10182981059645083369476) (lf 1144019867529101376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 1135024766324490298) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 936852083230507068) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548161054703836) (lf 8191345248612301635616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12684845197) (lf 7822284272944942678060) (lf 12684845197) (lf 12684845197)) (node (lf 12953575613) (lf 8486457150283939741774) (lf 12953575613) (lf 12953575613)) (node (lf 139103053766861) (lf 7969714092754625363980) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260709) (lf 8117423179721670639676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 92370185240710) (lf 98962757828660) (lf 92370185240710) (lf 92370185240710)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 1621353596925313064) (lf 7969930269934786052116) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 13758505101) (lf 927840488345157684) (lf 13758505101) (lf 13758505101)) (node (lf 3691405331) (lf 963883575726948406) (lf 3691405331) (lf 3691405331)) (node (lf 8781650092566125265038) (lf 747687706351681572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 116557293060180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35738222026805) (lf 918839883811356736) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610110882003) (lf 1022435875420307518) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 8191201135623248773156) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853200012) (lf 9371900847131911159852) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13624729795) (lf 9371927890719907987540) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 7969930265536739541004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7969885257028256448574) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 1384613) (lf 9371810779537410097204) (lf 1384613) (lf 1384613)) (node (lf 51132727140421) (lf 1022401787874983958) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 6789140491931134230550) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 16912539702) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 126450683117622) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 846767996055027750) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 6936804522011184791584) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780629) (lf 16912539748) (lf 10805780629) (lf 10805780629)) (node (lf 12953559213) (lf 9371900858127027437632) (lf 12953559213) (lf 12953559213)) (node (lf 14564384981) (lf 1022435876628267088) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 7674692302657953431590) (lf 3195149) (lf 3195149))) (node (node (lf 12819062927) (lf 138550545121326) (lf 12819062927) (lf 12819062927)) (node (lf 954873085387358340) (lf 1144034160576069722) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778333) (lf 7010510423617259749390) (lf 778333) (lf 778333)) (node (lf 3506491) (lf 8117540278809540624454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1130525562327777302) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 8191201127926667378710) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 918839882200645637) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 8043699252721969889338) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1130507972423172152) (lf 48933972254741) (lf 48933972254741)) (node (lf 15638143161) (lf 8117423164328507850784) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698111123) (lf 7822230229749414133804) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1135020369485873228) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733439131) (lf 5903624713299868942348) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211543) (lf 8191201146618365050936) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 138550947823662) (lf 1319065) (lf 1319065)) (node (lf 127007486173379) (lf 846753702403866636) (lf 127007486173379) (lf 127007486173379)) (node (lf 729121) (lf 6125039689778361270292) (lf 729121) (lf 729121)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 138552827101230) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 1022421578547707918) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 7674674278363839266836) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 9060139054) (lf 10403045515) (lf 10403045515)) (node (lf 1417385) (lf 918839882200645686) (lf 1417385) (lf 1417385)) (node (lf 122609573945543) (lf 1130507970812559392) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040927441) (lf 8117288053041151606810) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295408787) (lf 138552156397644) (lf 14295408787) (lf 14295408787)) (node (lf 94905178115550791936065562) (lf 1135026965347778618) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002018649834406036) (lf 1022435875286089788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9335178535360133824700) (lf 7010510435711887654948) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894357) (lf 1135012670756880428) (lf 12684894357) (lf 12684894357)) (node (lf 12953575585) (lf 9371909873022863589454) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 7231862344203410636812) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8117459208518689669180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 126455045701766) (lf 7527109350565335220276) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893214411) (lf 1022420479438716948) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8560289130689348747284) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961448974183116652550) (lf 1035926879402246196) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 981901273039798326) (lf 12550824099) (lf 12550824099)) (node (lf 5436448785) (lf 1130506871569350692) (lf 5436448785) (lf 5436448785)) (node (lf 2007251) (lf 7231862355198526914592) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 981902375571374166) (lf 3825410071) (lf 3825410071)) (node (lf 106115557187765) (lf 7822347334334842257472) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610110881943) (lf 1044959920871243838) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 7969876235535350530084) (lf 3326211) (lf 3326211))) (node (node (lf 10805797007) (lf 9371909854331165917228) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 1144052858045317204) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 7010429358823966933006) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424567) (lf 8117504245614475083838) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204805) (lf 3457387) (lf 204805) (lf 204805)) (node (lf 1908905) (lf 1135019268363616308) (lf 1908905) (lf 1908905)) (node (lf 100344827939109294114947140) (lf 1022408384944848918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941675) (lf 6936723451720333836310) (lf 1941675) (lf 1941675))) (node (node (lf 1187983) (lf 864793392096739386) (lf 1187983) (lf 1187983)) (node (lf 101716973625493) (lf 1144040757645852726) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1130507971215212582) (lf 14295916739) (lf 14295916739)) (node (lf 16980549845) (lf 7674674284960909033504) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 16980091053) (lf 9371909865326282195008) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1044959922079203408) (lf 14564368537) (lf 14564368537)) (node (lf 3162383) (lf 7305766428382346068006) (lf 3162383) (lf 3162383))) (node (node (lf 14966513807) (lf 112155286749230) (lf 14966513807) (lf 14966513807)) (node (lf 47834058006599) (lf 1144040757645852772) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376071201) (lf 7010609502809062080526) (lf 6376071201) (lf 6376071201)) (node (lf 3473729) (lf 8191345275000580702288) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253521) (lf 3383707) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 9371927873127721943092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 1022408385213284378) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 8560145016600784257046) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 954868683044978752) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 9371864826031473524794) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 1130517868027969592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134155989614776) (lf 7674728328156437577760) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12550627475) (lf 864785690750533676) (lf 12550627475) (lf 12550627475)) (node (lf 139650863194298) (lf 8486466156383682871372) (lf 139650863194298) (lf 139650863194298)) (node (lf 9224371956933029675162) (lf 8191020978444014092300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 8117450199120411656248) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 981890277923356718) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1022424876948422668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 7305631310497920057364) (lf 827491) (lf 827491)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 1144034160575987758) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270277) (lf 1022431474152505358) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999206) (lf 7231979442191768993812) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155085) (lf 117656804573230) (lf 1155085) (lf 1155085)) (node (lf 1581225) (lf 105559827677238) (lf 1581225) (lf 1581225)) (node (lf 131405666967695) (lf 1022431475360464928) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941737) (lf 8191102050933888303130) (lf 1941737) (lf 1941737))) (node (node (lf 7822230218758660702340) (lf 963883579015348302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 1144016568390025274) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761367) (lf 1044938474623098940) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 7969741127546529169444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14832607393) (lf 8486421102795223040044) (lf 14832607393) (lf 14832607393)) (node (lf 12953526433) (lf 138552290345038) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 7674674273965792755724) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 8117540273311982485564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 9371783757939645825076) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 1022424877485293588) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 6789122477532624715798) (lf 892971) (lf 892971))) (node (node (lf 13892722831) (lf 138550545801268) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286629) (lf 117654455762998) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1022425978070679588) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056371) (lf 8191093047033168429088) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 138552827502678) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 8486430120989594075200) (lf 103916399665325) (lf 103916399665325)) (node (lf 999917878962176198) (lf 1022438074846249028) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 12819112087) (lf 9371927868729675431980) (lf 12819112087) (lf 12819112087)) (node (lf 97926681079912863791333380) (lf 1035945568885309526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 7674521152677973508110) (lf 17114587355) (lf 17114587355)) (node (lf 3211577) (lf 8191327250706466537534) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 1135020367875260468) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 1130507970141470742) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 8191102048734865047574) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 963872583899070522) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 7896071256936496496698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7010609512704666730528) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707979) (lf 139654889193479) (lf 50031738707979) (lf 50031738707979)) (node (lf 35738356244527) (lf 9371927879724791709760) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 1044959922616074328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7305793449980110340134) (lf 3326223) (lf 3326223))) (node (node (lf 999887088542466190) (lf 139646432886830) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821732469624815622) (lf 1022395190134030348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241853521) (lf 8191210130727875624974) (lf 6241853521) (lf 6241853521)) (lf 3227973))) (node (node (node (lf 1646745) (lf 3506559) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 1135033562014990388) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1022424877887946778) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 8191246163922941165590) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 981890280943468608) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617518104) (lf 7896161328929044070458) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311307530437) (lf 1022421581634715708) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 7969885240535582031904) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 7084387488397454164012) (lf 14698373275) (lf 14698373275)) (node (lf 35738356228129) (lf 1135026966555738188) (lf 35738356228129) (lf 35738356228129)) (node (lf 1810525) (lf 8117243009348296425484) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 8191291218610912624696) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 1144019866924613678) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1022438071088152588) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 6125057704176870785044) (lf 1892579) (lf 1892579)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 1035941170838618158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1022405085873045518) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 8117306064141126238228) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 927836090298646572) (lf 1812045835) (lf 1812045835)) (node (lf 15906218125) (lf 927843783054671926) (lf 15906218125) (lf 15906218125)) (node (lf 44535523106831) (lf 1022408385615937568) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8117540252421261557782) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 138551351091264) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526441) (lf 9371900854828492554298) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237781) (lf 891816086956720188) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 8117540257918819696672) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 9371783753541599313964) (lf 10403094669) (lf 10403094669)) (node (lf 4362575905) (lf 1135033563625603148) (lf 4362575905) (lf 4362575905)) (node (lf 121510733455565) (lf 6789122472035066576908) (lf 121510733455565) (lf 121510733455565)) (node (lf 3178789) (lf 7305766440476973973564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 918833285130797108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1022399588717477908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273498665) (lf 8191210134026410508308) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758472331) (lf 139647037456430) (lf 13758472331) (lf 13758472331)) (node (lf 3959857203) (lf 112156897542198) (lf 3959857203) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 1130525562998865952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 138552290631758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224218816401005428890) (lf 7822338327135587500096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232641372183) (lf 1022425979815510078) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511576254) (lf 8117396144929766834212) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 846764701211852940) (lf 7896161321232462676012) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13356277955) (lf 1135024768069320788) (lf 13356277955) (lf 13356277955)) (node (lf 8523604055) (lf 8191210129628363997196) (lf 8523604055) (lf 8523604055)) (node (lf 3506479) (lf 8117450202418946539582) (lf 3506479) (lf 3506479)))) (node (node (node (lf 581639) (lf 3211625) (lf 581639) (lf 581639)) (node (lf 1384615) (lf 864790091213045812) (lf 1384615) (lf 1384615)) (node (lf 8043708269824413548682) (lf 1022438071625023508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811051) (lf 7969714098252183502870) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 113258757996598) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 1035947767908483126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 1022439172210409508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 7969741125347505913888) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 126452897726564) (lf 10805780631) (lf 10805780631)) (node (lf 106115557138605) (lf 954868680830386240) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777753) (lf 1022438074980466758) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8117396146029278461990) (lf 3293449) (lf 3293449))) (node (node (lf 10403111055) (lf 9371981911925203976236) (lf 10403111055) (lf 10403111055)) (node (lf 117111747322053) (lf 1144052858179534934) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144036915530088654) (lf 7674566188674247294990) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3391803) (lf 8191291225207982391364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 8043744285419708792884) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022435872735952918) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 7010609507207108591638) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 138550948454458) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 9371810782835944980538) (lf 34638441930775) (lf 34638441930775)) (node (lf 46734814781461) (lf 1022420481854636088) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580633) (lf 7231979448788838760480) (lf 16443580633) (lf 16443580633))) (node (node (lf 1532059) (lf 1144008871808188460) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 9371981922920320254016) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350227) (lf 7674485122781442850828) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293461) (lf 8191345251910836518950) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 963872580610506798) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1022407284762116108) (lf 127007486189767) (lf 127007486189767)) (node (lf 761889) (lf 7010438369321756573716) (lf 761889) (lf 761889)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 138552692867118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1022418280012775438) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 8191102047635353419796) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 138550008930348) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 102261292744758) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912858300615) (lf 846764697520144416) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 6789122479731647971354) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 927853682484691020) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638710399003) (lf 9371909862027747311674) (lf 34638710399003) (lf 34638710399003)) (node (lf 134704470204565) (lf 1022431477239513148) (lf 134704470204565) (lf 134704470204565)) (node (lf 1139548161054703804) (lf 8560280130087163756576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14832328845) (lf 8043645201829859950636) (lf 14832328845) (lf 14832328845)) (node (lf 106115691421857) (lf 1135023668155023438) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832853197) (lf 8117288045344570212364) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 8191210156016643063868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 1035920284480454790) (lf 1035926877187260468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 1022408384810631188) (lf 5167996939) (lf 5167996939)) (node (lf 1908967) (lf 8117504222524730900500) (lf 1908967) (lf 1908967))) (node (node (lf 13758734477) (lf 954862086109429812) (lf 13758734477) (lf 13758734477)) (node (lf 12550840499) (lf 981897974504865846) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092016033906830) (lf 1022418281489170468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395718072385586) (lf 6789140497428692369440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 138552693268564) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 8486421113790339317824) (lf 35738222026797) (lf 35738222026797)) (node (lf 119311441748167) (lf 1130522266477199422) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 8117423166527531106340) (lf 3195139) (lf 3195139))) (node (node (lf 990895282450497676) (lf 8043744281021662281772) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161600707) (lf 1035944469373681748) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 8117504218126684389388) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 8117459209618201296958) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 7822338320538517733428) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022405086409916438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 6936714444521079078934) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 139646903238710) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 16912252982) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 1022420480646676518) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 7010591498306157215776) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 139647037456484) (lf 12416393365) (lf 12416393365)) (node (lf 16980123837) (lf 8043744292016778559552) (lf 16980123837) (lf 16980123837)) (node (lf 14564384969) (lf 1022438075651555408) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 8191201136722760400934) (lf 3244301) (lf 3244301))) (node (node (lf 14966546575) (lf 1144013269854748718) (lf 14966546575) (lf 14966546575)) (node (lf 954875284410613892) (lf 1135033564565127258) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376103969) (lf 7305658328797149446158) (lf 6376103969) (lf 6376103969)) (node (lf 3522875) (lf 8191345269503022563398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 24741897609229) (lf 981883681524891700) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 1044959918186889238) (lf 130306960629957) (lf 130306960629957)) (node (lf 2072813) (lf 7969849206241004863510) (lf 2072813) (lf 2072813))) (node (node (lf 5570256915) (lf 918839886160166976) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 918836585276473402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 1022424879901212728) (lf 51132995510293) (lf 51132995510293)) (node (lf 16376463576) (lf 8191210140623480274976) (lf 16376463576) (lf 16376463576))) (node (node (lf 12550627467) (lf 8043591158634331406380) (lf 12550627467) (lf 12550627467)) (node (lf 12953575611) (lf 8486457149184428113996) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 8117423177522647384120) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 1144016568389681198) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 1022420478901846028) (lf 127008023044291) (lf 127008023044291)) (node (lf 663585) (lf 6789122476433113088020) (lf 663585) (lf 663585)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 774711505958748292) (lf 1144031961552699438) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 1130507969604599822) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 7010609506107596963860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 102258474074119) (lf 11476787339) (lf 11476787339)) (node (lf 12953428113) (lf 954868679756480566) (lf 12953428113) (lf 12953428113)) (node (lf 114912858267791) (lf 1022424878290599968) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958121) (lf 7010501423015074758682) (lf 1958121) (lf 1958121))) (node (node (lf 12147957909) (lf 138552156414028) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124557991190806554) (lf 9371927876426256826426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9002984002601856041108) (lf 990895278759051324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087))) (node (node (lf 14832378005) (lf 9371810775139363586092) (lf 14832378005) (lf 14832378005)) (node (lf 12953559225) (lf 1135026966689955918) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 8117306059743079727116) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 7969930291925018607676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 7822257255745224917044) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1130506870495608852) (lf 13758980291) (lf 13758980291)) (node (lf 1908937) (lf 5903651740395191353366) (lf 1908937) (lf 1908937))) (node (node (lf 9961593089371192508422) (lf 138550545121285) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 116554944118838) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 1022421580024102948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 7674584212968361459744) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 117656804687958) (lf 5972893719) (lf 5972893719)) (node (lf 106115557187757) (lf 7896134310629814681664) (lf 106115557187757) (lf 106115557187757)) (node (lf 119311441649815) (lf 1022425980218163268) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 8117450188125295378468) (lf 3416479) (lf 3416479))) (node (node (lf 12819112091) (lf 981879283478380588) (lf 12819112091) (lf 12819112091)) (node (lf 55531042054213) (lf 981902373222563926) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 5903633721598635327502) (lf 14967070935) (lf 14967070935)) (node (lf 3473719) (lf 8191291221909447508030) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 9371864822732938641460) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 846759199962005526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958115) (lf 7305658333195195957270) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 918836587625283642) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 139654889193526) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 1022424878693253158) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 7969822190140798730272) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 9298023808194401697964) (lf 981890278594658368) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 977398781112287384) (lf 1022438076188426328) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211535) (lf 7674701309857208188966) (lf 3211535) (lf 3211535))) (node (node (lf 14966841495) (lf 113254932594734) (lf 14966841495) (lf 14966841495)) (node (lf 56630687948871) (lf 139654889193572) (lf 56630687948871) (lf 56630687948871)) (node (lf 778321) (lf 8117414147233648443406) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 8191345279398627213400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3408255) (lf 1384593) (lf 1384593)) (node (lf 11611234469) (lf 1035926877187637300) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 846761398985261082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 8117450180428713984022) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 954868683179196480) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 8043708259921224646714) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726246480931749908) (lf 1022438074040942648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15571026104) (lf 7969876233336327274528) (lf 15571026104) (lf 15571026104))) (node (node (lf 14698111123) (lf 94564711317548) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1135024767532449868) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 5903633720499123699724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 7674737348549831868472) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 105559827677230) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1022425976460066828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 7674566191972782178324) (lf 843875) (lf 843875)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 16912252974) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1022435872199081998) (lf 15638012101) (lf 15638012101)) (node (lf 1044962122311188646) (lf 7305766418486741418004) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9887652990688889487364) (lf 16912523310) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581201) (lf 138551350526006) (lf 1581201) (lf 1581201)) (node (lf 113813078204559) (lf 1022435873407041568) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941713) (lf 7010609509406131847194) (lf 1941713) (lf 1941713))) (node (node (lf 1237015) (lf 981897977524863054) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1135033562417643578) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775721031) (lf 1044959920737026108) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975227967) (lf 6936804524210208047140) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12684796045) (lf 1135019267826745388) (lf 12684796045) (lf 12684796045)) (node (lf 869299194305118368) (lf 1135033563759820878) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6376087639) (lf 8117396131735627300876) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 8191327249606954909756) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 7527136372163099492404) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022425976996937748) (lf 14698537163) (lf 14698537163)) (node (lf 909411) (lf 6936696430122569564182) (lf 909411) (lf 909411))) (node (node (lf 13892706443) (lf 1144013269854748679) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1035945568885194806) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448521) (lf 1022431475628900388) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 6936723457217891975200) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 138553095921754) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1135020368680566848) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176150) (lf 1022439174357893188) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178761) (lf 8191345250811324891172) (lf 3178761) (lf 3178761))) (node (node (lf 14966595735) (lf 1035922479141126188) (lf 14966595735) (lf 14966595735)) (node (lf 97926681115941660810297348) (lf 138552827215958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579599) (lf 8117243010447808053262) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227961) (lf 8191345265104976052286) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 7896161325630509187124) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 1022424877619511318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 6936804516513626652694) (lf 1859787) (lf 1859787))) (node (node (lf 1319057) (lf 981886982408585274) (lf 1319057) (lf 1319057)) (node (lf 9002839869819446395028) (lf 8043645209526441345082) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 1022438072832983078) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 7674692299359418548256) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270046982567772170) (lf 139654889267326) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823350956091) (lf 1035933474257403968) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 1022439175968505948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178773) (lf 8117450189224807006246) (lf 3178773) (lf 3178773))) (node (node (lf 999903581619568790) (lf 864793387331960878) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821735768226848774) (lf 1022398488668962828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 761945) (lf 8191246159524894654478) (lf 761945) (lf 761945)) (lf 3260741))) (node (node (node (lf 1646761) (lf 3539327) (lf 1646761) (lf 1646761)) (node (lf 12684992677) (lf 9371981916323250487348) (lf 12684992677) (lf 12684992677)) (node (lf 8707854107422429315212) (lf 1022425977399590938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7969930271034297679894) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 105559827677189) (lf 12013756563) (lf 12013756563)) (node (lf 11511056563710483300376) (lf 8043735281518988918842) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311307530389) (lf 1130507972691607612) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 8117459193125526880288) (lf 1007675) (lf 1007675))) (node (node (lf 10805797013) (lf 7527109346167288709164) (lf 10805797013) (lf 10805797013)) (node (lf 4362592313) (lf 9371927886321861476428) (lf 4362592313) (lf 4362592313)) (node (lf 6241869909) (lf 8191029985643268849676) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 8560226100085774745656) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 954875276826345518) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1022439170599796748) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 6936714443421567451156) (lf 1859779) (lf 1859779)) (lf 3178833))))) (node (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 138552290164782) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1130491476929937422) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 8191093040436098662420) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 963864887317676076) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 954865381221548086) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1130494776672829472) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958119) (lf 8191345243114743496726) (lf 1958119) (lf 1958119))) (node (node (lf 10182981044251920580612) (lf 138551351107648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526425) (lf 8043744288718243676218) (lf 12953526425) (lf 12953526425)) (node (lf 119311307415701) (lf 1022425979681292348) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664395965) (lf 8191327234213792120864) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12684845205) (lf 7527136367765052981292) (lf 12684845205) (lf 12684845205)) (node (lf 4362543137) (lf 1144052857508446284) (lf 4362543137) (lf 4362543137)) (node (lf 139103053766869) (lf 7231844329804901122060) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195173) (lf 7674701321951836094524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 954862082686631988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1022405086275698708) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8117450179329202356244) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 837768495797583924) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 138552155930678) (lf 3959873587) (lf 3959873587)) (node (lf 8781587041621250719886) (lf 1044959918857977888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 7969930273233320935450) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 1144027564110495822) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 7896125303430559924288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151174) (lf 1022431477373730878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555359906676926) (lf 7010609514903689986084) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 990879889287708812) (lf 8486457131592242069548) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624713411) (lf 8486484175180238897236) (lf 13624713411) (lf 13624713411)) (node (lf 8523604047) (lf 8191237151226128269324) (lf 8523604047) (lf 8523604047)) (node (lf 3522863) (lf 8191237178713918963774) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1171591) (lf 3228009) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 8486367063997741006900) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1022439171136667668) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 8117288050842128351254) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 117656804573238) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 138553095569462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 8117315077937450762272) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 16912252933) (lf 12416393367) (lf 12416393367)) (node (lf 12953559221) (lf 8486457142587358347328) (lf 12953559221) (lf 12953559221)) (node (lf 5973401685) (lf 1022439174492110918) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 8191183122324250886182) (lf 3326217) (lf 3326217))) (node (node (lf 12819062935) (lf 1144052855360962604) (lf 12819062935) (lf 12819062935)) (node (lf 7822338331541218279556) (lf 1035947767908565082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376104025) (lf 7969714093854136991758) (lf 6376104025) (lf 6376104025)) (node (lf 3440955) (lf 8191345268403510935620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 963869283015376948) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 1022438071759241238) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 7674692293861860409366) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 1144016568389681159) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 7822338323837052616762) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076869) (lf 1130506872911527992) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443580601) (lf 7674701306558673305632) (lf 16443580601) (lf 16443580601))) (node (node (lf 1794203) (lf 7084360466799689891884) (lf 1794203) (lf 1794203)) (node (lf 69823216705591) (lf 1144052856703139904) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350219) (lf 7969633027961332547596) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326229) (lf 7010609525898806263864) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 981886979388424238) (lf 4362346513) (lf 4362346513)) (node (lf 127008023060679) (lf 1022408384273760268) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 8117243013746342936596) (lf 729169) (lf 729169)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1144030862041055278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 846754801915494414) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 8560036929110215540756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 1144008872412823596) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 138550947823670) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 122609573945547) (lf 1022420480244023328) (lf 122609573945547) (lf 122609573945547)) (node (lf 16040911055) (lf 7674566195271317061658) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 963882479503720524) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 981886980059775034) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406084) (lf 1130517868296405052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1139548161054572732) (lf 6789149506826970382372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14832607387) (lf 864785693166534700) (lf 14832607387) (lf 14832607387)) (node (lf 12953575609) (lf 8043744299713359953998) (lf 12953575609) (lf 12953575609)) (node (lf 16980353243) (lf 8560009903114404757516) (lf 16980353243) (lf 16980353243)) (node (lf 3162407) (lf 8560145037491505184828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 138550545137716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 1022418280415428628) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 8191345242015231868948) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 963869285364187188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 1035941170838618166) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 846766896543399972) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 6936714450018637217824) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 138552693284948) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 1135019269168922688) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441748119) (lf 1022439173955239998) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 8191210142822503530532) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853150860) (lf 963864884968865836) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161633475) (lf 1144030862041186388) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 8191291194421656813580) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 8191246185913173721150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 8043699249423435006004) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1130491477466808342) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 8117306065240637866006) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 139646432886791) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 139646433263670) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1130506871703568422) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 7231952427191074488352) (lf 2007253) (lf 2007253))) (node (node (lf 14563877013) (lf 138553901228134) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 8486466149786613104704) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 1022439175163199568) (lf 14564384921) (lf 14564384921)) (node (lf 3260685) (lf 8560136018197622521894) (lf 3260685) (lf 3260685))) (node (node (lf 14966841499) (lf 102258474139694) (lf 14966841499) (lf 14966841499)) (node (lf 954875284611965060) (lf 1144052858447970394) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376071249) (lf 7674593210272011567118) (lf 6376071249) (lf 6376071249)) (node (lf 3350935) (lf 8117540284307098763344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 8486484157588052852788) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1022405086678351898) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 8117423158830949711894) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 927847085414924352) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8486421110491804434490) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 1022425979412856888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16376463544) (lf 8560145022098342395936) (lf 16376463544) (lf 16376463544))) (node (node (lf 14698111115) (lf 1135006073687015468) (lf 14698111115) (lf 14698111115)) (node (lf 17114341567) (lf 1135023668020805708) (lf 17114341567) (lf 17114341567)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 8191210153817619808312) (lf 3277079) (lf 3277079))) (node (node (lf 1581217) (lf 927847081589604398) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 1022421578413490188) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986931216839938277408) (lf 7010483405318030360596) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 119853479051310) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 1022424877082640398) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 7674692292762348781588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 102263641554990) (lf 13624270987) (lf 13624270987)) (node (lf 1581229) (lf 963875879145439286) (lf 1581229) (lf 1581229)) (node (lf 131406606508239) (lf 1130511269347491872) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958097) (lf 7010510430214329516058) (lf 1958097) (lf 1958097))) (node (node (lf 14295441557) (lf 1144026464598868044) (lf 14295441557) (lf 14295441557)) (node (lf 105016045559987) (lf 1035930175722520634) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 1022438074309378108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800687) (lf 7305658340891777351716) (lf 8523800687) (lf 8523800687))) (node (node (lf 12684894349) (lf 7822338316140471222316) (lf 12684894349) (lf 12684894349)) (node (lf 106115557171361) (lf 9371927887421373104206) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353229) (lf 7674593209172499939340) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 8117504244514963456060) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 8043618184630142189620) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1022421578950361108) (lf 14698520779) (lf 14698520779)) (node (lf 1908905) (lf 7010456384819777716246) (lf 1908905) (lf 1908905))) (node (node (lf 81605370723237347941498886) (lf 138550545784884) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 837768498751226002) (lf 138552692867126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858317001) (lf 1130507971080994852) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 7969732118148251156512) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 2214797333) (lf 2214797333)) (node (lf 12953559227) (lf 8043708263219759530048) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631447) (lf 1022431477776384068) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 8117504231320823922724) (lf 3514795) (lf 3514795))) (node (node (lf 14966595739) (lf 8486484153190006341676) (lf 14966595739) (lf 14966595739)) (node (lf 55531042086981) (lf 1135026967226826838) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612367) (lf 6124994650483552600078) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506487) (lf 8560226103384309628990) (lf 3506487) (lf 3506487)))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 927840485996347444) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1022420479572934678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056431) (lf 7674593214670058078230) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 927843786880041018) (lf 10805715085) (lf 10805715085)) (node (lf 6936804533563976614036) (lf 7527136375461634375738) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 1022425978204897318) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 8117396142730743578656) (lf 16443416757) (lf 16443416757))) (node (node (lf 7969822190145161576596) (lf 139654889193477) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 8486484164185122619456) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1130524467245318232) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 8117423167627042734118) (lf 3244303) (lf 3244303))) (node (node (lf 14966841487) (lf 126450682740782) (lf 14966841487) (lf 14966841487)) (node (lf 98530627489893313900199942) (lf 1144052859253276774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376005665) (lf 7305766415188206534670) (lf 6376005665) (lf 6376005665)) (node (lf 3178821) (lf 8560280160873489334360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3441023) (lf 1646737) (lf 1646737)) (node (lf 12684992683) (lf 138550545514548) (lf 12684992683) (lf 12684992683)) (node (lf 8117504253868195217548) (lf 1022421579353014298) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 8191237156723686408214) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 963875879145439237) (lf 10403111059) (lf 10403111059)) (node (lf 94298575369917379513745432) (lf 1135020368277913658) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400518164) (lf 1022439173552586808) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 8117450185926272122912) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 138550008266796) (lf 12550627467) (lf 12550627467)) (node (lf 35738356260897) (lf 9371909871923351961676) (lf 35738356260897) (lf 35738356260897)) (node (lf 9224362949183415074970) (lf 7010438364923710062604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 7969930289725995352120) (lf 3244315) (lf 3244315))) (node (node (lf 87650737709102135901454371) (lf 1035933474257109038) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 1022431474018287628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 7969714097152671875092) (lf 811075) (lf 811075)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 56627600613411) (lf 139646433263662) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564335817) (lf 1022438071222370318) (lf 14564335817) (lf 14564335817)) (node (lf 1071983720075411622) (lf 7674701299961603538964) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887797105876965343236) (lf 16912539694) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105564660367504) (lf 1144019866924613686) (lf 105564660367504) (lf 105564660367504)) (node (lf 122609439662223) (lf 1022438072430329888) (lf 122609439662223) (lf 122609439662223)) (node (lf 1908945) (lf 8117414153830718210074) (lf 1908945) (lf 1908945))) (node (node (lf 10256632912558071889926) (lf 113258758176846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227824150620029098) (lf 9371981919621785370682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232775720983) (lf 1130531062436134972) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 7010591500505180471332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832279693) (lf 9371864818334892130348) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 1144052857642664014) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 7010609501709550452748) (lf 6376087631) (lf 6376087631)) (node (lf 3408175) (lf 8191345264005464424508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3506535) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 7822284277342989189172) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022431474555158548) (lf 13893197963) (lf 13893197963)) (node (lf 909387) (lf 7010483406417541988374) (lf 909387) (lf 909387))) (node (node (lf 927820697673220230) (lf 1144013270459334708) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 138552827101238) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 1130517866685792292) (lf 14027448465) (lf 14027448465)) (node (lf 1859763) (lf 7010510433512864399392) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 138553095938138) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 9371873836529263165504) (lf 139100906021045) (lf 139100906021045)) (node (lf 972895731106496662) (lf 1044959921273897028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211529) (lf 8560280132286187012132) (lf 3211529) (lf 3211529))) (node (node (lf 12819112079) (lf 138550008643628) (lf 12819112079) (lf 12819112079)) (node (lf 97926681115943860034904068) (lf 1144031961552814166) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967038159) (lf 8191029986742780477454) (lf 14967038159) (lf 14967038159)) (node (lf 3277113) (lf 8560289153779092930622) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 954862083760619572) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1022425977131155478) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 7674674279463350894614) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 102263641899066) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 864793389747929146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 1022439172344627238) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7969840204539308245024) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064574753816586) (lf 927836086473179180) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 35738356211759) (lf 138551350820928) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 1044959922884509788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 8191237165519779430438) (lf 3195157) (lf 3195157))) (node (node (lf 999903581619568782) (lf 918836583665713198) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 98531217821735768159698950) (lf 1022399588180606988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241853473) (lf 8117540248023215046670) (lf 6241853473) (lf 6241853473)) (lf 3293509))) (node (node (node (lf 7379454317793767374980) (lf 16912523271) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611185293) (lf 1144052855897833524) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 1022438072027676698) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 8117504223624242528278) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 105562176782400) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 954865382295502906) (lf 12953526453) (lf 12953526453)) (node (lf 121510330785941) (lf 882808887701962812) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072827) (lf 7969930276531855818784) (lf 2072827) (lf 2072827))) (node (node (lf 10805797005) (lf 7822257251347178405932) (lf 10805797005) (lf 10805797005)) (node (lf 4362592289) (lf 1035940071327170636) (lf 4362592289) (lf 4362592289)) (node (lf 6241869901) (lf 7010456379322219577356) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 8191345261806441168952) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 963882476215304238) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 7010501419716539875348) (lf 1859747) (lf 1859747)) (lf 3244369))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 981901273039798318) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1022407284896333838) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 7010510426915794632724) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5033385995) (lf 138550008184837) (lf 5033385995) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 963872580610506806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1022418281220735008) (lf 52232104501263) (lf 52232104501263)) (node (lf 2089199) (lf 8560280124589605617686) (lf 2089199) (lf 2089199))) (node (node (lf 83418980840614172431630340) (lf 1144019867394883648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845361676440) (lf 8486466146488078221370) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 134704738771093) (lf 1130512370738184252) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127525053) (lf 8560262115688654241824) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832328853) (lf 7600923344060025405484) (lf 14832328853) (lf 14832328853)) (node (lf 11806208975238779568160) (lf 8043735292514105196622) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14832853205) (lf 7674566187574735667212) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 7969849227131725791292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 981883680853508148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 1130491477332590612) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059530792) (lf 8191237155624174780436) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 11611021453) (lf 864790088797028357) (lf 11611021453) (lf 11611021453)) (node (lf 3691405347) (lf 1144026463994478646) (lf 3691405347) (lf 3691405347)) (node (lf 8781650092566125297806) (lf 1022408385884373028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 8117504225823265783834) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 963886877550231636) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8043699256020504772672) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 1130517868430622782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040449) (lf 7674692301558441803812) (lf 1040449) (lf 1040449))) (node (node (lf 990895282853200020) (lf 1135023665873322028) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161584323) (lf 1135026967092609108) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 7674737324360576057356) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 7674737351848366751806) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 1135012671293751348) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1044959918052671508) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 8191075027137100775446) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 16912523318) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 1144034160575987766) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 8191102054232423186464) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 16912523364) (lf 14563877015) (lf 14563877015)) (node (lf 139101174472885) (lf 1135023667215499328) (lf 139101174472885) (lf 139101174472885)) (node (lf 12691760790363645214744) (lf 1044959921408114758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178765) (lf 7010609516003201613862) (lf 3178765) (lf 3178765))) (node (node (lf 14966546583) (lf 98962757812270) (lf 14966546583) (lf 14966546583)) (node (lf 918844288368394372) (lf 138553095651418) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6376104017) (lf 8117288046444081840142) (lf 6376104017) (lf 6376104017)) (node (lf 3473723) (lf 8560280149878373056580) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 837764100167843978) (lf 1135024765921837108) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 1022439171270885398) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 8117414151631694954518) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 1144016568994218042) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 7896125300132025040954) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076821) (lf 1022421581366280248) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443449529) (lf 7969849211738563002400) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627475) (lf 7527082324569524437036) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 7822347340931912024140) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 8190993956846249820172) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 7674692312553558081592) (lf 3162391) (lf 3162391))) (node (node (lf 1297071879269580816) (lf 102261292744750) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 118211393151171) (lf 1022418279878557708) (lf 118211393151171) (lf 118211393151171)) (node (lf 5973352481) (lf 7010456383720266088468) (lf 5973352481) (lf 5973352481)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 981902372551442478) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1022420479036063758) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 7010591491709087449108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3624255495) (lf 13624254603) (lf 13624254603)) (node (lf 12953428137) (lf 1144016568389681206) (lf 12953428137) (lf 12953428137)) (node (lf 114912858300559) (lf 1022421579755667488) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 7969714100451206758426) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147925139) (lf 112156897542151) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 8486484160886587736122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8117540287063797563540) (lf 972880880249536572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1139548160517701820) (lf 6936723459416915230756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10805747853) (lf 8486367059599694495788) (lf 10805747853) (lf 10805747853)) (node (lf 106115691389089) (lf 1135024767666667598) (lf 106115691389089) (lf 106115691389089)) (node (lf 139103053717709) (lf 7010501415318493364236) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211559) (lf 8191237177614407335996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 126455112851590) (lf 1144013269854765108) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107521035) (lf 846758100450377748) (lf 6107521035) (lf 6107521035)) (node (lf 15638257865) (lf 8560280123490093989908) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 1035926877187244039) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 138552290164790) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 1022420480512458788) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 7010501426313609642016) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 1144030862645379156) (lf 2214797335) (lf 2214797335)) (node (lf 35738221977645) (lf 9371864829330008408128) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610110881991) (lf 1130525565012131902) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675))) (node (node (lf 10805797015) (lf 1135024765384966188) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 1135033564162474068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 8191345237617185357836) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 7969930293024530235454) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204807) (lf 3441003) (lf 204807) (lf 204807)) (node (lf 1515689) (lf 918833286741590068) (lf 1515689) (lf 1515689)) (node (lf 51132458639373) (lf 1022407285433204758) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 8191093041535610290198) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 139647037456438) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 138553900974134) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 1022421580158320678) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 7305739403486046912544) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 138553901244518) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 1135024766727143488) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 1130525566220091472) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 7231979452087373643814) (lf 3326221) (lf 3326221))) (node (node (lf 12819030159) (lf 105557411676206) (lf 12819030159) (lf 12819030159)) (node (lf 1630279) (lf 138553900974180) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 7674674275065304383502) (lf 778329) (lf 778329)) (node (lf 3408193) (lf 8191327260602071187536) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646725) (lf 3359103) (lf 1646725) (lf 1646725)) (node (lf 11068532865973856059428) (lf 1135026964945125428) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 1022407285701640218) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 8191210135125922136086) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 954868679756480517) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 1135019268766269498) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 1022431476971077688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16376332472) (lf 7305793446681575456800) (lf 16376332472) (lf 16376332472))) (node (node (lf 14698373275) (lf 9371756731943835041836) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 9371900864724097204300) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 8117234002149041668108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 7674728341350577111096) (lf 3293463) (lf 3293463))) (node (node (lf 12953329817) (lf 963875879145439278) (lf 12953329817) (lf 12953329817)) (node (lf 7896134315035445444742) (lf 1130507969470382092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 7231844334202947633172) (lf 1859683) (lf 1859683)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 138553095569454) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 1022425976594284558) (lf 14027399365) (lf 14027399365)) (node (lf 1071984270166999238) (lf 8191201126827155750932) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7453250302387237781643) (lf 105562176487470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417361) (lf 981890277923356726) (lf 1417361) (lf 1417361)) (node (lf 122609573945487) (lf 1022425977802244128) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906709713) (lf 7969741122048971030554) (lf 15906709713) (lf 15906709713))) (node (node (lf 14295670933) (lf 954876379760590926) (lf 14295670933) (lf 14295670933)) (node (lf 105016045559979) (lf 138550948167738) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834291348) (lf 999902478013808700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523604031) (lf 7674593222366639472676) (lf 8523604031) (lf 8523604031))) (node (node (lf 14832377997) (lf 8043699245025388494892) (lf 14832377997) (lf 14832377997)) (node (lf 12953559201) (lf 1035941170838798414) (lf 12953559201) (lf 12953559201)) (node (lf 1135028616763703500) (lf 8191102043237306908684) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3440941) (lf 8191291220809935880252) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 1135009372758818868) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1130507970007253012) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 8117261029244364079126) (lf 893003) (lf 893003))) (node (node (lf 9961593105863866925062) (lf 138550545121287) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482805) (lf 1144030862041055286) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1022424878559035428) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 8117306070738196004896) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 138552827486294) (lf 3825410069) (lf 3825410069)) (node (lf 139101174472891) (lf 927847083066114112) (lf 139101174472891) (lf 139101174472891)) (node (lf 122609976533143) (lf 1022435875822960708) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 10805764239) (lf 1135026964408254508) (lf 10805764239) (lf 10805764239)) (node (lf 97926090784102505085681668) (lf 9371927891819419615318) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 7010438366023221690382) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 8117540274411494113342) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 8486430114392524308532) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 1022421579084578838) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 8117315072439892623382) (lf 1958091) (lf 1958091))) (node (node (lf 1187981) (lf 954865384644313146) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759972) (lf 7822284280641524072506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 8191183119025716002848) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 139654889250942) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1135026965750431808) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 1022439175700070488) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 8191210143922015158310) (lf 3260687) (lf 3260687))) (node (node (lf 855771900466610318) (lf 16911876142) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217785703672605851654) (lf 138001326563388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778273) (lf 7674701296663068655630) (lf 778273) (lf 778273)) (node (lf 3195205) (lf 8560289170271767347292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 3473791) (lf 1384601) (lf 1384601)) (node (lf 11611234445) (lf 1144013269855141940) (lf 11611234445) (lf 11611234445)) (node (lf 8707800064226900869260) (lf 1130507970409906202) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8117459187627968741398) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 981890277923356677) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 9371873833230728282170) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510599237843) (lf 855787289937690684) (lf 121510599237843) (lf 121510599237843)) (node (lf 1040507) (lf 7674737335355692335136) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 1144008871808253996) (lf 14698111115) (lf 14698111115)) (node (lf 4362592317) (lf 981896875664425036) (lf 4362592317) (lf 4362592317)) (node (lf 9224371956382669815962) (lf 7674521151578461880332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 8117504242315940200504) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 138551350525998) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1022435872064864268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811043) (lf 8117288049742616723476) (lf 811043) (lf 811043)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 138553900974126) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 1022439170734014478) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 139646903238702) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1130524463487221792) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857723298000) (lf 7305766421785276301338) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777027746147745798) (lf 1035941173053407310) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029082) (lf 1144052856300486714) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204511707358) (lf 7305739405685070168100) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 14832607381) (lf 927836087949836332) (lf 14832607381) (lf 14832607381)) (node (lf 4765294659) (lf 8043744303011894837332) (lf 4765294659) (lf 4765294659)) (node (lf 8523604059) (lf 7674701295563557027852) (lf 8523604059) (lf 8523604059)) (node (lf 3440943) (lf 8560289152679581302844) (lf 3440943) (lf 3440943)))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 7896071253637961613364) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1130517865612050452) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 7231844335302459260950) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 102258474139655) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 1144031961552699446) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 1022435873675477028) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 7231871362397781671968) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1144034161180262490) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 7896161332227578953792) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962077846) (lf 1022431477910601798) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227913) (lf 6936804525309719674918) (lf 3227913) (lf 3227913))) (node (node (lf 14966595727) (lf 1144008871808630828) (lf 14966595727) (lf 14966595727)) (node (lf 112713432342723) (lf 1135033564296691798) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587351) (lf 5903651735997144842254) (lf 17114587351) (lf 17114587351)) (node (lf 3309881) (lf 7674737355146901635140) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 1135023666410192948) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1022431474689376278) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 8117396137233185439766) (lf 2056395) (lf 2056395))) (node (node (lf 1712273) (lf 138550947823621) (lf 1712273) (lf 1712273)) (node (lf 9002857885867424645268) (lf 8486367067296275890234) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 1044959919260631078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 8117414157129253093408) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 94564711252012) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 1144019866924908608) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584816600607743361050) (lf 1044959923018727518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 8191246172719034187814) (lf 3227925) (lf 3227925))) (node (node (lf 999903581619536014) (lf 927843783054671918) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 118210990497987) (lf 1022401787203895308) (lf 118210990497987) (lf 118210990497987)) (node (lf 761937) (lf 5903633724897170210836) (lf 761937) (lf 761937)) (lf 3342661))) (node (node (node (lf 1138699) (lf 810742499852582956) (lf 1138699) (lf 1138699)) (node (lf 12684992653) (lf 864793387331960886) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1022439171539320858) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8191291199919214952470) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 8486457139288823463994) (lf 12416622761) (lf 12416622761)) (node (lf 117112149942421) (lf 1022424880169648188) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 8117504229121800667168) (lf 2089211) (lf 2089211))) (node (node (lf 12684894363) (lf 8043618180232095678508) (lf 12684894363) (lf 12684894363)) (node (lf 35738222010401) (lf 138552156127308) (lf 35738222010401) (lf 35738222010401)) (node (lf 51133398294605) (lf 7674539165976971395084) (lf 51133398294605) (lf 51133398294605)) (node (lf 3277089) (lf 8560280143281303289912) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 112156897542190) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1022398488803180558) (lf 5973286983) (lf 5973286983)) (node (lf 59930430971973) (lf 7231862348601457147924) (lf 59930430971973) (lf 59930430971973)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p30782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c5b28a2106b2353c6724c4d8dfe1c045e6865f0caa328c2ce859b173a2f0c25084a70a9a034480f4c0590d61d2240acccd0d3a18d485e87010cbe19543818815162224f460285990b4a168c5c98bb5094e1534068807c902b333431587030b3e195432f86f5186617c430f869d102a301458d8c4d18c31c9c5704c4d8dae19e437a8703052a26044f48257189a411c1108a8c989b1c0c1b48a8c980b333434e90bd0c6a434c651862b202a301261fc51713ed301631a90d30dd21a7431587010dfe1c0c8128ce51a9e170c860849d03a60fcc01283a321aa04ac0a683710d720dcc1c49027187e17ac6024c2785ca1ef2602cc89180a31346428c27192a08dc01e80c505ca00b420187bc987f1ae435682d91a1a33c46308cd9197a30fc15f82e51459353e2a690d49947353c2f58ca2a1ab145c1b850d382a2431606d807ca183197c32a84a1094a034403e815103aa3394812c3651a030d9c4eb4ce59a4e17ac64848158b3e011402588e3129e129433c86d71192248c1b2842d0e3a21dc439885710da20ec40a909d12721524862892c999b30cc85e86ff0d6a195438186ad0d3e1bb4672824f01be340403e90250096256c4718619129e1c9c48282fd07260a5445c8ccd1a3b0cb44454d018d5a1bb437f89571a02341e39389029a031c0c47082fd07260a5445a8d01065a2222680c0370072347465886011a0133461108cd0999b3474666860b1a0d30ce61990bd8caa1ab4319869f083a1baa619cc33218242f2861c0dd00f942f64a389490a2e2d72672c6ad0dd6054c3764c33a17a01ac03b86ff0d721c0c3568bd3162e430c377814d05b21c9c53a8b5d052a26f410c832d1962339415e8c32a1870c1486150d18d3a1bb2867c03f0ed2047a5d9c59f1765433611090c8a1970d8c50e50c98dfe1c0c1b8822f19a11ff639f88650ff9431e14b807c8f0f21943c350c5899215ec2ad50bda17a0e24861cb5d21831bfc3938bd2a17b1bfc5e990bd217f1c9c5ae50bd8dfe2f4c3818b17217a07b41c98c910d5a1bb434e85eb1a4d42f61b28aca8a2f0a6c14c807c8a1f143c3588516a177427c2ba866309ba136c130825d004d3fa60b1833f1fd142e60bf818d1dd142de15982b120d542d63e587d3103942ce37f868b0e414136380904c8da31bf436885930e1142c64338806a15f20a43fc50ad81be01f2855c7d30f9542a63d990a790ae20ea7c0c3b51f01414637d836520a142961f68616a1471bec1ab9050a143132c2cd855a8fe721c43f950558be6415284fc65b0d7615d284ec3d30c190f061e08026a13719ac3855099896e129284bc43108e541be20d807c8b0710d426785830ae93f863818fdd06463f8415882b320dd42563bc877390d21dca3bfc77f0e831d0402e4fdd8e06198413182651fb91eee43287ba8f7f207c3df47398e721e52849c66d0d3d42464288646a11f1a1c38f508d8cde10ec83c506d8e061afc15882b320da15da845c7030ae21afc19250898d661afc288481390e2204a843c6d10b261c32413c68920551cd639a8826a10b1514293508389a2134c01350818e060dbc392507f81720a7283ec251053941ee381817920c941e63448662a0ef10f421c80268c2317cc308505f8862417a83ac5f90bfa08aa425c7391096191a839c64705162134436879c90371cd440d507190da2052837c44120db10fc013506b886e10cc01347338e662052834d05910e9419e2fd85fd004d419626a85b30aed1fbe42b87eea0c705c40ba8026a0c308fc11e8f1ca0bf19d4815505d899215fc2ad47a583fe08c239bc7370f49416e3cf905990ce20e282bc25b051541561e98610901320ec42b8808a08f1c74823828aa0a7191c40c885710a14146152830ca09f131c292504d8da2161438444538ab6114c3f6c81310e21fb2825c7e11081412642b87a0a08f1e8442b8876a08b03b408c5043809208a23dec2f900ba1ef43a0c8550e8141061d183f085bf00e4047845f01590b5616a86b305bd40fe0248243045140f63ae903b90d61dea81cc4d50ae140de06381e681e303cc07886c080070004001815aa06b0aac18e45298a521b0277bcef71df20ff477e4ef787fe102477b5021806a052c03e46138c26105481046158bf21854331503383ee084a818c6cf05b140be02583a908620fba816c5fb078d3bbe77783fd07f63bc2777cef708063bba815c70304be198a814c15308424092813c2150dc60b62810c04920414096024824500f9408e21a8662a04308b401283f2a03f012c20a807ca03b0c1c80dc6cf05b940660c7819505b91e164358784a02f090402481f7045940560248243045d1f8643487e0a0270c0c182807ca023107c03e500f861a403642e88670f89402e0388552a013152c29c4fe789aa1c047f38577087e0fc2803c8710f811cce39988729fb73f6c2bb50059f0236742258f849fd717c436386671fd5400e15582dca0031bf433983510d961c2a7ffc701086a15d27fec117034d3fee0b28fe69ff30bf416c4ff788321baa7fac70109aa16bc21d856e9fe71c0426a85af087615da7f8c8731fdf21b43e14fed85460c327f5c2070c0d3fa612f83209fcf10ec26a85769fcb0e8c20786cd079121be438886e9fc71cd443c4fe18aea1afc1914fdf8b0213b27eec5751fb7136c26e80269fb3168421383d30911) (ReplayFast.packedGroup 6 0xdc14682290d5e1af432e86ed00220e64481862305ba0a1c45a8889065e081c65746238cb61aec3578035006600e40cc817f0a2a11ec84f892b122233641da8d3880530adc1834011806e08a400885f9129a017c007806d113608ac6538221118d004611486530d3e251c35786ed0dd617e44a6887d00be003c008806d00de08ac3118cdf11120a5448180291256152449b83f31a0e21346788601194a351c39385d707a6255c6af85c11241341e034800b00be341c3008ca51842175c05e84971abd00a62fc894d00da017c007822b0c4621f40148d5499bf01a40368269040e0a7417e88b48c47188c1d9c23519bd00a64268035006600a467883b3076a18045fe8ca5188e04d46664cf1806a00cc014803917e2324c61c8d3d010204d43108cf099cb339402e4d558bf22534034800b00be341c1da86011222308425b80bc9a0f01b402f85f9001e08ac034800b0072305469e8cd3017a182c2498d32845308a44634ccd80ba339404f484d806600e406180c11b0a18046c6479d86aa0d844ab86f58d0e1c82114c79d0d9e22d4366892b0d86251c02f800f00da0a3437a8903045221444a6884d12ae1a1c1b68720909b226c110805f00da003c11482a10dee1b6c1b48ccd05d21ecc42b87a11099333601a80370072333478982bd1c1133362f88035006e33347888df906d60aec27188e10d56096c8074ccd8c020af470648518d0a186237ac6cf0d9a01ac036806f06e60c1c37985530dea213e2df908e8f3b251c146879d12ae423c34386eb0a8616642f8805f001e004401b803900da01bc2dc85bf0b8224ec49b892107de226c11488c709961a0c30b894d07a608844048f150c023d62426c679052a226c4448369100f088412b828a8f3b251c3ce89210d121a7c25b89110cca17c4035806f051a1bac2a1884d109e24dc2a98d07199a24ec2be84cb0db21bdc2ad8819102e215c4338851100e149439383cf1206185c14a894d1136222433c82570c8d3336376843b1999341e3768425085224ec666c5b7099e15dc36081791a0e003400782fd056930ce26785870a29213e4268911007215244958581076a16f47e28ffb0b2d21362cc859f0b4624ec7fd89368f3b16943ce8727052a240a3cec05f001e01b4444879d129a1a1411486188f3b226c46386d704ae19fc37b83690442411a166c83910ce1fd2146c2cd051a1bfc37ac72712ad0a36666869d0519197e2a485388cab215c417428d859a00cc01c8ccd0c56187c61987010dfe1bd432f86550e0611dc2f8893b12ae23844a6890312221b5c33c82950cca10a4444889b04b20d9c323884f10a22134433885710da20e443b879d1aaa1c7414683cf0b5602bc25289208ea300f443487510165355633c860c8e7f219439f805c8ffb1ff402e4d4f828a01f2695c52f0a66077a693d0d31a1a1bba406c80d0ecf21a43b34d21a14e2062686c14f21893406436885b0d5533ee24188c2902b20543b5475d90d61d7264fcd550bd2327a678c05d01363396602873c976f038c08f4b918b3616742cf8b90972b2e345db85a117292e362d185a51719336666c857b0afa2db266ccb790b022e9a3a4d03b0e9133461f984aa997b32f41b3835b13ed32f6510835916c932c61b489e899232a346808ad2990b1b5c36f8ad298b30a8c1528a2c8f63219c3d84c4d8d8e2176433885d0d552046432881097df21a43a8481590ca1df2166cccd0c5618d461990bd0dfe1c0c356869d102a1bbc64282cd00c601c40958301029e052c182814519460a741b890c91a56349c6488c59186e102406580e317de09ec67d838316c227dc1108a9a97df30dc016804104d232d4626823504fe01745f7873d10d61d243ae809f19620412651cca315c20d9454d4ca386b60d7c5464c4d992232d461b8cfb07060afc5234c138dae19e429e8c130a7530fe36b8679094e1294609c599079e1c74834860c859b18d431586ad0dde321438182cd071a145c80a88e3129e2274464836719a10b3631a862b0d5a1bbc642869d0e06313480a8ca3059a2c6c57089e9151a0d8486642cda02a328c03e80d101b6035c05f82cd187e2d8454d836721990b3637f870306e20adc1ad90c91a56349c6488bef182601042048383027a00ac0408cfb059a0b3c65a8c37046a017439e886b0e921d7404e810b196311141da84e1079a3482651c6ff0e060dc44a7889d120a23241b08cd0989b1a7430f85f10dea1adc32f86550e06313403e901f008e0114471894f113a241445c853d094a19e436b836104b60ca4151893912460c3484e8c95a14e1f1a626c703052e0d4c10c8c4d15c2260451b8207065e32c2626c70306a61c9c4c88a47065a3132642c6ff12b6321428b86ff0e062c7c5108b6506b22f544ad90cd15a5321637f8a2117aa1c0c58f8305202a2d94569837106b23342626c20719612056666869d0c5618d430f8c330be242f438086ff0cbe19542a18815179a256c5ea90d3189a166464285490aa22f0c2e1807d099603442528a21079e19f44044c85999a18d434e8815217a1bfc4ad90d3189a16643158bd50e022f343818b1f0a86187c61985f10cbe19545d884c9190a01f42a68bc30b86288433e8809079e12940ea8ce519130d8c56948098dba1494404860c990b205437f90bd199a18d44ad90d30e062c7c34e80710536)) (q (ReplayFast.packedGroup 6 0x40a306c5f30c19082e017820a841b00bc1064209805e08221dcc03107710ede01883b6877700c41dd409b8056026a04ec02b0139027e015809e824300fc090411f807e047a091c03f0245047601f811c820f00b408340b1807a02c205ac03d016902ce01e80b2816f00f405b42238082088a112c0410449042e016810a877b00c41de42278082089a084c02d02110416016810487af010c1eb43d980860f621eac04307a90f7602183dc87b7010c1ed460f8be6183a3a1c8710e8507d643881f4905321c441a472f90aa1cba3edc8550fb51e2642a87888e9b21543a6475790aa1d5a3f3c8550fcd1cb6432872c8fcb219442247d990ca1f623b5c8650ed51d7e432875e8fa721943f247b78fa61eda3d6c7d30f591e6e3e9879a901720a44054805905220123f8c8290fe120b642b90908f53219c3d4480190ce20023efc86710591f363e687de908f1f3442447eb8f9a1faa40fc81f108d1e4640f87908f17207c3c5472b90d61caa3ebc86b0fad1ca643487288f1b21a43c646ab90c61aaa3c0c8610d551d1642f86aa8e872164355464790a6191a0fac78103e901763a2805c8e7b1d0c02e473b8e7a0172398c73b00b9002639880088e5f1cbc004472d8e5a0022395c72b00111f2e3e587d310f61c72186c6fb06190c4e37d831286231bec188471d8dee1c722b0c6f90ac1156e37c855a8abb1be42ae455f8df2157a302c5f10c09181e2f886068753012c1d4448b8096122a787c5fb1e1d1bd637f86f490a317e44284df9896e37e2146c6fd05193fa63818fe8a1371bf484d508f8dfe423a3d2c0490f4909061209042a10f1bf48435045806a4112820c04b208141963809064a0731c0481c50358e0640d2819c2412065184e1238612845b01241164231809208c21f9c04b07e50fde02583f687e3012c1f843ef80960fba1fac04b07e91c8e37f87228e431bfc390471f8dfe1c7a392c6ff0e4908be024822e842700dc10945738e0215ca2b8c7010ae10c9638183248aef1c042bb456f8e0215ba2bac7010ae91c3637e870c840717f410143af8bf60eba05ec045017918762fc861c8253011c09440ad806602b208cc0350231186e2fc861a8c3317e430c46178bf2185a10cc0370431085601b8214842f00dc10b43c780720f1a1e2c03907890f2e01c83ca879300e41e443cd80720f3218ec70306390c7e381831e86431c0c19043238e060c8a388c6fd0e211c3e37e870e8e171bf438547098dfa1c222c1c7010b05363601b8d8ca13f1c0484f5075809241d2816c03920593f9601c8fe48e531ca400450dd812a198a86dc3f30bf60eac36050d98d8203fc7f150d78cba099413186c109b3135c26c8026a1ab435476d85e51db943562f585e91f253f8e32e865b012e419a78fc1ad034e022c0564f0d85de017c1038f1f0c163c323fccfe30ff1122e24583a987520fc2866c6af0dd54316333820704dd430637c86f71799429634485f90c56429278dcf1b009614fa85ec5f10be62f3a81dc6d70db22efa813c5a50b462e3a807c53b201b1ac43774ffb8d9a15243774fed8d0219e450f4f599dea180475b4cd1803e10f46684f1b8a7e14ec1d583f09e2b13342894f11887a02ec04b4f0f882610641d74ee5828e05143774e0d8a9a14f2704c6eb0dda054c1834df98d1210c42534dd996c20f4c5a74d8d80ca005c10a4d559bb23ecc2418fac9a0f1b342a786ea99e31a2431984bb0d3d1f062f9867d0dbe1f023d0c7c710ae1e8414547c18442183a39cc7390f812386358852d0ddd21f62f8882b0f4e1814161861f05da1bb23cec5f90f3920ee78d8e4b05ca3c3a417c7ab0f33215c3cc47f78ee6056a3e1c25b1fd91e7631588508a5709d4331438b84360a2a1a1c8570fed08ae29586c080bf081c417401186860044315894d0c3e251c2f8803500be003c01b806d113608ac33e879d0f86231c36f82210c1e20d4438882b10761b3c17e82d505b60aac1c588e106c63c4241dc61f128e17c445a86c70c0a199c41d486d856a1b023e1c0110c56253433e861f128e17c401a8037118e1b7c110860f106e21b43e1887d116a1b3c17e82d505b60aac193829f11c232a637d825b06c60c3264ad0a91099216e01a803710b520be33385f10d8e0cbc15082ef0c0a0b0c41788570f55240e12c84e38656428a1a1c0110c5600d402f800f006e01b444d822b0686240c27188b510b70bf41a282d489c70044315894d0cfa187c01c89470be200d401b86c7118e1b7c11082a119523c4c6fc860f106a20dc438886d1056216c30286ab0cca1314271891112561b342c8851492070d0c036805f002218ac007822b1136253403480371206325445a88c704423aa41c18f0f19bf0d3414e4c9592060d0c036805f002218ac007822b113625340358037056e231c183822105de3c32490c26f107320b4433879686870044315894d113619f430f89470be200d401b879d124222d436782fd05aa0b6c463832706860cc414f86df04422224470860f04ae1bec1b188389243251c43ec20710770a544444839992a0c323cec0110c56253444d867d0c3e251c2f8828d12061e7446386df0442183c41c883b10ce215c3cf87b3109a22d444d8069006600dc036829d0516095412d828706722382426c2a105de0ba2311cee50bca3b9a114d00d0d5500464a380350066) (ReplayFast.packedGroup 6 0x18cc34f417382ee05cc833522b849608528eac13504724752914cc8719020af461252279a8a355c28f8c66a44b094c183522381de022c83352218d5e1c220b4c16d02d2009a90fc5a3160946be0a391aea43b091411650458282411230dc24304a2186a90dc2b104c60c72885c61d2216185a90cc675050d485e06b80df08ed0efe33684bf077e11da7f0c16f0b163f8290ac69b0d2a198a909c047008a0782836c6bf20d94846330826304ca21828fcc3b523f1483e1258218a41b008410a51ff8f3a482c12191fea4171a14315869ea413144c23685108eaf1d5c3bb52078cd6456619e91588d57081c355485f8be6217a902c6cb213515ae35f85630ad63f7419246778cee1c82836c577088241b2901c56b1fc1437e36690dea403092414e51ff81be0a728fec451095a1a7a355d18505421aaa8fdc655103147e6301845123ef1fc44184ff7879a106c7fb51f5849a08628f9c4d10dd6106c1e351f182360baa404c3d3101147be12c830ca3db10d421f83c6a3d70abc08782d8a3d3133c2c39136a3cf05bc26a912c81f318d4008807c81ef03dc07c91e58dc61b028f1c2bd041147860a286e723bf04a407c80f70d811d661ea847d8fd61d62083c0e3020d11d6324865708ed11c623e864f08e9118623884610cc547761588263064546f63df8762876f0fec1cf8105237a0eda8edc60b044547663b3811ca3af00ac0648730a3ab031c015803f01c6474e8d3873aa3a3053c067906e8d231a5c3488662a39f0b4408c51cd8fd61dc2254c101057a13a428982db14b9128e25184a89cf3010c01f8e7891431a2c392489386c20d641ae8a8e911f22844498365111d46d68da87828e9f0edc3e6874ea397107c20e807b00f20c1c36786eaa3931b3437651c7899e161c8e2c1650ae1470e20a83f4a383192432b8478a37f164428851bd8f9a1d923a8c0850ea146ee200873ea3731b4c388446988b611a433151b7a14e1d128dac78d04453e6e0668f9aa3671d7c3aa40fb81f61b028d8c0e3020900160818005013546be2998128a35b039408251ab892214dc1f751a98ed2469e3ae8104a34b155c8cb51a38f161d8a8d0c2e503e608928cfc3a3079146560409194a33b30143a9519b820645ac08f519980e2130a05ac0810169465605991950ea5465e074815d023e1dac3ba5195980a02728c9c083013605743b98746a32310ec2db8576a31f097c87f833f05560ac4143918d849208528c5c6d5022e462616c82dd230f092c109518585420bbc1615183825e45e407487550ed6047a837c03920dd46065238991065a2b828bfca37065625b24c0c32f065226027cdc0890159283e2cf8a0e9f273e6c7c985d51db945f611487c2a2f703a408e5179810a02ca8bbc02d006200bc6ff46298e7a207c31451758d7e14ea61fc40f187d45ce0f98208977b09f41094bb397662ef28b8c0d1053945be19589ae89e3131c278516d820645ae3ae8768a2d31a0438e5167854244fa8a6c665229945963a68760901b20342a351638d961baa8b0c25f067e0c728afc5e508a1446e2a1911a90cb1a04432515d8d1a0fb430b4605840e1b1c302515b8c8a0c4a199c333225d4566369870aa2af1b2c38551558d961bba8a9c6d3068e1c2a8a8c0c7013d453e10382c2a29b0ed4303514b867640d289ec33b2279452683b8662a28f435c19151458112009a8a1c6cf05fa1bba8a0c6df04421f04854d0a905d144fe2f986df10b944f6155831e999b1a0c666513b8daa045c28945278a4e43b287bc2650641149e87b852688d711ac331508581961dfe3bf81e69ff3131c84247ad8d9e3fe2355c7ad0d5544e6122822ea26f1b5408b8510a26b0f1c287513385560b6287fc33f21fd44c621a9120a25f097c18e512d886a162c2ba512b85561b023fec7fd096544a612f9034a24f098c1329082a24b053c03e4331866240d2891c3a70789448633a80ab08f1447e364885ca23b1bac30b8543079e149288dc61f0dd5157640d855ca233133c286511782de3f8288ac3a307dd0f0608b82ad07821452889c6650a8a1b14263858122230ed427684510fde200a887c4cd0a1944363178616a217091c821510982960c1a883c3b70f9a0172882c81b0f01440e1da90f2a2031b2c82384210ddd43fe12f8322a1fb0cec19150fb849e0c1a87cc52521ef42c440b50f5869e0c1a783c20710f93b0e761860b1e0d3f663328fd8a1e715fc7ed88349fbf0ed42a284c70d8a3f7a878c72b0ea519c63388708a1df0d2c38750ed8afa10a442450eb899643a62be9090a1cf180c872c4ed100a20c242bc4af10ad438e1a18818a1c319c438550df8ce2163c38450bb8b2a19c438750a18ce242762ca8708a12310a42ad505d84920862823c6cb0dd93f9e2648293885a156a147c293051e01f27edc4ed1002205a7ecc3b50c05343612d831299a31a3c38f47f58fea42c42924ccd84ae20b2251c657094530fe1d183f29827206c2ad4bb78c3e1bb241ac429106921f6363887c90e31bdc609486b8dee30fa434c02b1999219e38090ba90cb1bdc82344538df2114a431c01319a120262f9880890c31c047ed485f8dba427242cc04b1fcd215e33d8fd88f871bec3e14855807e2eda427c6ff109d214e1278d0c90931be48504845828a0c1a41ac6f920b90c3e37d830e8c0717c43014103805a))) (q (q (ReplayFast.packedGroup 6 0xa729b0c0d701594d7e334882ca6bb093c14e5129841e0a1a1d2c3a508850ce619c9128a6b748448368322a6b313ac70f53578be61b7c11087aea6ab1d0c41553538c92195c239535188320f229a7c1ad01ae3c7a9a6c81910694d2e569835d14414d260a6811887d7012c1f58026a68f011c02281de875b0eb426f508ba11619842b953458df2132468047b384b60a9411082e9051641243d94a85950a0d6c1ab8ab6950b2c0c1af8a84a68710d42b944dda68605a42b8857309ba1104013534389b610fc2b75341886a02ac33a847aa67f083c101533d86e24cee0b182ab21fd4ce68ee90ff04254cde19782572189486617783571ec90e2e1c5879c904f19bc21d8826a31b463490c52bb82ca15da8f7c2a3065a47ba8f9c12f257503e631980f8a28f1c0c8a348718be621c2435c5f310d509e620e8278901f04e4407510787f6441a169c14b05a513e627c91f2a66b10442a951e18bf2478286bc70321ad436e02590da88a710a4229521f8b3e487a901c56324054cce20b84c2a1e7132487951038d8a440a998c2a526614c9e1ff9326a187011c861529b826e4a6a978c0c525e14aae06292aaa55f031495752a7880e4a9a94ec133253949de11a9276a51b04d40825195818246528e8c25323a1476e11c91daa3c708ec8f141f58bee07d2052c43701490b2612582c8893f10ec24f5173846a45ca1dfc433077d49f6325927ca39f052c8e7485f8cf6217a8d5c411235502d606080b4977b09245de4855825a215292ec0d12519467e207919ea47f033492e5115883248fa326c40f2229122e208848a851b19341465041881e4102819c03720654cc612c836506194c5e1579316a16f41ac85b816706454cbe0f581e900f94cb621a858b0ae54cae1a5909aa6530f1c00f80ac8f5f34043d782e8a64f146c24083d4a64b01ec03a827d177a0074056532380f601d414e53218472180498fc1f30415437606880bd251a437298ec64f094d4c6e32c866109554be606980bca023036497c450b84a2404227fc50b09fe1b0298cc4630a024b8a98bc2ad004d4c5606f84c2848307dc120528b87464a2a989c0d309854c4634484310cda198a861c143218544ae381912aa61f05ac0b39066a61b109c22848e18a7e238429c530b8bf617e435d8539261310441f8470d8d961c32983c62b0de54c162fd83c8814b0294981c261012d4c0635886eaa5ff15d40da856ea5fb05743b9875aa353038c8d452c988060e7c24092c8a36304b48d852fb8c022e8297cc46501594bde93c811ca5eb0204060809ca5b3120496c400d802a00340a6841d00f94bce209807ca5e3021495552ef8dce03c2976c7eb00b94bae8de82fa81fb0af417d40fb81fa03ea1e2c46307894ba68e683d881ab054406a52a587b24a941dd52e788360f22972c41507e549560a992dea34f49540f3480f8a8e469c40752e38746103c1e252e188ca130a96fc4190aa54b76064844b01394b6e041809ca5b30ff41ea52d784a601f296ac58725a7133c2ba52798f7e1dba8d4c12d235249e2968c59b02b94b3e060844b090a4652966c081018202ca965c41307dd4b2629183d4a58f093480f52c581da04a2961c4cf0ae146ee02191baa583003400a807ca57f002c009807c800b301400252bd889e027295dc03f0efd4ae620e80dd09854ade1d283c6a56b1074248852f07dd441e021839f220d0b26164821485a7046416582d30d811866346861884f3036423283c7003e0e9405682790d214ace09a91ac811b02340478662a56310740a385310aa54abe24280b2a55b0a2405852ab890602ca8e9c02d23a54aa601681390812474a953c39f0c160f5a06ac03301aa01f2952c7d70fc54a8e19483590f854a862dd8cd0a53f0e9c1e5449f8b6e15ba24dc49b093e198a94ec51f023d116e06c845b011e02b294dc0e5057a040a934c23724d14a661fa83f700ea4a5e00f80bca01701d48055295846a07cc1065293899a15243668512a523130c947c66d08f54a3604980bca023037c808528b882e118c28483c4a513021405846738ce61abc1a8870aa50f30ac3058c3aa50b024483351838186460a93ec65d24f94a0e02380f525030584833526ba4d632ac67182bf185949fe0618c18a4fb49bc143527b825a49e6071811ca4d30b8417a5267a4ce34f42018d50876749a41d98cc4a4ef0afc8b95275806e00cc1435273818e49c6041809aa4df17f48c6526d857e2972935d26b18620ae4614526b85760af46575269847a08e465352678816101c69a5263a4c61cea932c0c701962fd2002c75d0009498e3ae810aa4c30b44915525f808200f4604525d811202f291dc4132475496e92d8d490ba2353292dc5e70baa355a92ccc3b0a3e308a92bc55718c949568ec8778a45717f491552538c02324a928c12f023d493e021803f18b9493635d85f90bf614f429d849107e1492e2758a5ca49302e42535247a48e179c2f08d52a48f352c2ee8d48a47b48e491e50e78cca0ed48735245a486324a816c5fb0792437c81652438bd634d2920c5eb197548fe2fd8501079148f664c85e519351cf640f873ca47717e42fd852f07e548e62f485eb1a91325636f835d0f82088464a523788c648d620b83c6a4670b946255223806a488a918c41707910ef602e87cd077948be0a9824f00f948b606c84c282ef) (ReplayFast.packedGroup 6 0x4db604580269a1b1c049b647cb82ca15d2351c6a90d460d9c3e58d0ca30f1b3c01b803505b543f60b190fca0071b3c8f5810f230e400aa10c4312841424e3439092a8e31a14885546f882a0fc2a30c5f128c14c363328fd90b024c32a36c473034211daa35c4590d3d51a698a869ea8cf03449d64a7f86ce0da453f54658b4a2bcaa31c689094151863338ccca8bf0f9c2505403884e500a9ced3d326ca4e7406b907ca61b47dc98644f18a8a13c2a2ec18b08e509ae322826a902b096c40a512da33e4e82828c6db0e391cf60b2912c88ab10a42bf84c90cca0ed437b85f1163a20d48818819102e19543f7882d10023f6422a84510cf213cc11e840b019204e439e42298dee0a941149050a6e74dcc40c545987d2442aa26c6990cc5184602180410c214b5e1f385408fef1fdc3ad515f8d9a1bba135c26b08a9444e2578427222543be41a88190fde10a41da866522be440a39ec73d0c4d2c7641a91fb22992c6e20983f2961f10ec2da856e960f14340c9851295db107c96b4adf963651645768b0f160e2b7c2c690ee960f2bb45878727163a2bfe2dc908e95db516458d944d160e2bb42a28afea8b319ac58d4aeda8b22bb458d945b8d964272a2cd44d160e2c6c2cd8b1522062bfe3688afea8af17046685455895e168423f844509c215142c08fd31fa2514e8059422a32305948c8545182ca160aa27c36d0de9513658d884f163a1c9c56f932b8d964caa680c2a10d923402a25c15100fa104c20e84a2a89313342a4853aa88f16fc38f50f5848607f482140b1810202c24abc54f25de04621bec1e3268e0dcc1be83851eda0e0c7c5824f0e4e17a42f58fb91f66054c20e80df00fa1c8c87a8956a88b19aca21c6cb0e11510620c8039008a0344917543f8bd23ee2355c32f0d5550f621884b708e550ee1108b62a20b1be487684cb22091cbe397877702b51b5608b86d505b950e60b190fea86f05bc7f954358676045c36a9132a867132c2d38292a8630ec4080851499cb3394939503da07a042a843c34f210d50be07191d2a85b10a4416542b9326081c52451b5846a46d2811c70120454fce36c93f2a263162c898514d8d8a4532308c6d70c214e5e1b59396a74319b49d04fd98d8a3f62302c6670c09474602291d0859307ec16444a985da12a21e0c6b307814ede9db80d103bd50a6332930ca7ab0a949ea8ca8a84f0a5478f5425a156240aa11c41d0985508625b84a0a0a7199c8294a3f94ce28fc1a590baa83f0cb44e2530d876a12bc986541d8b022e12a0dc363139550661b693a899530a94654541782ca07628cdc0e32335505612d830ca75f05949d754138b3e2cd2a08c58d2781503e1d183c6a2b73fbc838915aa81b1d7c8d8540b8d1212928a4c689229150262c392c2a2b7456c2b0540783da50160b281a6a80717c433286fb0d02096c4164733883214522d5d3f50b561cca21ecf9b26c210f42535401876214529ffd0410a794ff6855887b0f92206c26585a90e3a18f42b053fb8b3e43a28dac1f3236a08329fcc66b0da14fde9af87c6a7a71a249e953f58cfe16ac38e53f38cfe16b438e53ef8d024fba9f8c7c312c14fbe33f8a04a7db03bc9a451b78be646dc3e043e58c5a1a141f28616a6df17c41da936ea7d7043c0af93e9824e03fa9f3c0a3086e11e29f2c25f05394f8600a93e0a7c74d7c43b53af8b164eba9f0c06302314f7e2f9867d20a54f761279020a7b70f9c1d753d9808e01140eb53d786961c2a9eac2210f8a1ec417453d3896e424a9e1c165278547c617691f0a6bf1bec12c842726bd4566123822e867b0cf481a865122b1191e3338646a7a320e486251b9869e46e29e7c8170ab54f3633586d2a6ff401c41546d38da60d3c3854815885a4dfa091c81502454f2e0b684410aed4e5e19a93968c2319e430853418b164d029e4c16f21fd4f060b293c0a4eb198421f844124ea009a9e3c17927814f0e21d93c2a78b19ac38453c38b6e15ca9e0c5b320714efe2b7818d0aed41ce2f9867d044241ca8fec665076a10a4343866b211e166441a88190caa1fbc7ec861f23f94ef640d8834a777088430853b98b563f9a399c73305254ede0ef81db012202f29dac4150a7d4ece3588540a76348fc0ec53af815606a29d6c24305394eae2da8cd0a75316fc3914fe186763f829d3c6af0e1542062df9080a74b059499653658cda12dc9b253a38ebe4a6a9d0c4b7273f10c423b539d896e10c4890539b882e0f328b6c0e3025a45b21f5c3eb22154e4e2bd9392a73310641e650cf8e5604b486750a38f8a428a9cbc163063d4e561b7913ca72716747f351038992440a9c8c14b02314e3e2f9867b085a20b29c6cf9b034544f60b1913ca717196c36053898d9e0aac86b90fca70f4c5c360505b898e416a353c6430d4e0c329c2c43b0ae543f615590fca7070ed498653818d661bc29bfc68310594df6024804b0c394dee03d822c8abf13242af537981ca040a8b6d16d02394dde016803109e5416e2f9905a90db008c012886ca6eb1bec15289030dc208a29b9d0a710bd4dc62748f02a6df13b485ac8050f010c3e85a830ea6db1354360536b879211c29b4cf9b034948661949218a0b71b7442e460f8516416c307533f855a4cfa2afc42d0abd4cfe12e933ea6cf193c3308286a6cb10c423c50238cda408a9b1c07700e2)) (q (ReplayFast.packedGroup 6 0x1a7412888cb119e2b34a6386ef0c6644548699245176e2a9c1da93f9156d2ede357864b21390cc65668673068e25dc1038a2e85170a2c19843198632321a50ec5030aa5024601a85fd0bf6024407780269327401c43e496392c62874a6385fd042e2edc4e5428b998e0d3c339828b298e17f410b8993195644049d3ca1d040e258a880c28b1395264e32586af0e12331c1a08cc7298e264c1778a772202411c2ca8593033240b430f8a5314c20ed4a624993998e19cca6393a706962b8c5af899326fe187c82353a7998e0d2c52452339492528c5af5059848e1bb267ccbef0ef2079a663c28b274e2882628cb1f283e29f253dcc5118d6182c62e49c3a98e4c32198c28b14410c669198c82851717e42fe823106620a2c1b88ccf29920884a68831919f20cac5ea867313850c662fc85fd04620cc41458371199e0884a638ce729920bbc53d834f17a90a2e32e86bd06320c8ca47942b051608842fc8bd10d7a197419194c7067643fc53d89c3176f0bbc3cfc20719550a2ea1586bd0cba0c6419185f90bfa08c4a6386af198e0bbc19d90ff12de29ec12b867d05161e7c82c8bb70f8150ae198865d0d7a0c64191948f0bf217f41188b5f2876329c19d90ff28550c6619883191212241c98743198bf217f411894c728e6331c66783190366332c1bf8c82a8e717e4a67822112a325449874331a8e617e4a5494cf044225441988389297952a62fc85fd04620dac6675473a95217e42fe82310c961abca688ccf07121c2c58f43318bf22f4432e86bd0bfa0cc41998a7b1386085ca3954a9a9ca0a942fc94a9064e50543e390a70f822f54325867322a6539aa54c6af0c961c2ca6394e50bf217f411886bd052a530c16b94e7044252a465354e78bf22f444e1937f14f55396a6386af176d534e1b194d195be08844f547b38dbe19f41b187b2a98f534c0a994e529a21abc325870b298e194c34f8011083a256c28b54e587265342a71c07900f60c1a943d287188d537635e864b0d5e0d3ca6e91b8a9bf537c69f54dba9b6325aa70c40107fe356291bc5fb246d537e6a8860b19ad53760c982dca9b7320c3058ca4a9b317e42fe921ca9af0fc469954d59a66180465c54d1a98e192c12794cd0da6534c4ad94d0a9a7531c86654d1a98e192c329869f2396037c008922ea99f233c4a98221114553363578e08a9971c2c0cc8708a4a7494c65254c9a87627e2a5ec65d0d7a52f2a0dd41b147150eea1d8a9ca0c72b8c1b18a9c913f197435e85fd0bf6227c4ec88a313f20d5c4f590630649531ea6594c70dd25324180864b11ce036c339895b01f1532ea6386e904a60c1c0a794c98d3a48f2a63c6e90d3a0e6491e537f8c0a4dfc8f754c59a7a1a7492254c38bfa5182a60cbf1089a34d2a54d4a914f922f610388bca0eb090c83a406980da01a414e54bf938a2c7c1958b64a97b4c3c19154bb8bd6342aa5cc6af0ddd52de23283c6a96b350c2f08d3ea18f17f401b8249218e084aa59c5f90bf614cc1f954b18a0a525a929d253190152be0c7817b1fc552b636e9104a95715f45e653a78c964e9aa54cbd3040e2712a3dc65b0c9651eaa4dc5fd0bf6526aa53c64b0d5e06540cb8710a94b01bc03386bb0d7a1ad4357819303024362a51c207132552860cb8472a93f091c83a549d8d761af435a86af037206cc86c546f8bf217eca37549b82d2427aa4cc1810645525e20c9304a92b166c5ac54938b362f22a48c1850222066c7f1548f8bfa09eca30c2490425516e15186c704b2081c862882f05854c7632d86bb0c9617ec3578417083211e428883ca99cb324c5f88c79018e04d4672528581ea4a12986c6af0dd93f3698685eb0bd23f32986cf030bca3bfa84cc0c7209b04d40f34b21885210b459048e781b64d7246ec6492639236ea30881891af1524375485f90ae0b3442f48d38c6618d403e48d191a6239c39388e326562342469c585211d16be26a94848b5310ec2d4458591c623742c288d50cd6236446986d10b0a23542cc806300ce150c2a988d70b5e440c46d48d98d12012c022843121311616471847f00ce01842c284c3101319b4a2d458591c6237482688e70d961a2c56f85990cd64f14343869f0c3e161446b930d0b2a234a2c2c67b0a8615242c288d911b6132c404504d8e26237423f86cb291e152482685c2a91f166403180670a86154c46b85b311b6440c85088d28d171a2c9be46718d9619c2a46c6890c9e123434f548b8826107425054898c56185a41ec4cb106e20f4838880b2866176c29252c7806e4b1aa43c413235e14cc01183eea90b011c0258540a1e343c405954838b323342478c8f111e601f2a14c53102514ff61728224a5e7012c97946838d060d5c1109055107e1cdc82b536f8b0250a28adc6c50b024dba690c42d1092348482a4739a5461ce499b4b0f8b2206b23d7c2a10d921e8617787ae8d1f19f43d0463f899e161c58745a98d1e12aa189c5a909964ff48ad831310e618fc38e504d8cd64132a40c41107e5415636e90549953401c65453878d9e1c0432d8441270d4e2e380938b0aed51fe36b871ca7ab1b7c9ea547da3de3fc49f9511f8992447aa3dc0a308f5191e2f886fb04b2191a3d0c363195208843d054798d9e0904821824505ad09361268212a8ef0ac41318324a8eb095c8395473840e32ca82ac67b20a9) (ReplayFast.packedGroup 6 0xe4c002824f0d3a53320e2c395038a324c05a8c0518f2210c5f8839901ca1d74081805324e209a44734395838a324c15b922b196e0afc67f8395108b053c87d41c598f2039400280b50eba04d4483810319fe0adc0e2484398f2211442149518d3a34f2483c0e5016a1d7408182b7057e48ac65b4845800a00cc07280b50eba093c4228103027204b469b8c5b083a430a422c5fd177a32dc15f89829087001463c80e5016a1d74649813502060adc9158cb7057e33fc0e2c24f0d3a0e4ca664005816a1e14a6c8cd3044e30140028c15108a2fc404081c51926026c13494c3108632da0e2c005182a21145f88081016a1e14a6c8cd3044e01040e28d35180a00b409a8951196e4bd411a873f0eaa12bc0594845849e035c422839304fe0a72422c5fd177a32dc12794d919a602d43c2875d02021af43578cff05ba0afc93b8269120e022c63c80e5020604d40968c9318b60e6442249078cb6192c9b084730316065c63c8c93044703944b14005816a1e14a6c8cd3044e1d740228005196e088c6498135120e00cc044906701c225dc67f89cd857e040a4bbc65b0c9609fc0d084731f35241e01694d919a602d43c28227000a32dc11a81c50082088c6498c0517e2241c67f839312ee09a467291512982272e0c68d3892ef03449ae4005808a093c05a8c050bfa00dc9158213177a0adc1348bf1000a49c40968c79250a316a111c0b50f0a53646698cb704462fc4421c84319fe241e136927690872fc405a878529b2334c1138c0502fe066463c8d3929824b6a111c19512ee088c67f42279a6a17f406280c9019630545f88c93032a2ef44bb8cff196e088e1349276816b53643b48101005a334c02080b518b604b451c82230e76089c69a80c9120e2fc2113c0b518b6038c1138769083a10444218d36920f1af42fe80cb1926093c5de8195029e0e6480e4227816a316c3b480e30d7a1ad42fc86af044e34dc92690db10874a74699422799a602d462d8a390ed2088c42186bd0d6a17e435786e91a7a215428c90db1a66182c313422398b617e42fd83f9038a088c3748d3d080234cc1f9851910a9088e1fc86bd0d6a17e43578d3707fe493448341c5951e34d205ac2271a3e02d45f88cc7139502d63a982271a3e07144e683f900de02d41278145071a0c1c0238cd300821e3c01685fd177a32dc0f982350446234c69e860b1a66104c2088d371a6a04e4655873a998f1d4c0e28cc5818202c24e6c0b5049e0514023807d0372073c0198c93182a2fc44e680b0816b17e42fd807501a2037c06b8c151a6a2fc405a847f0906535a547c40924ce1ba469b41c5844e347c3a9838d038a3314329871e838b0a2c54781cf03a607146498c151a7631e44e685a522f1089e1aa8227067a3054663828b0e2e074469d4cc78ca61c82113c3550ca6089c390828a844f0d54669878f0cba1af42fc85fb0e2e34ec66283990726324c18e8a3924861a748d582271a793316127814519a60104421802d060e331469a8cab198e34dc09c840914721cea663d23b0dd234cc69e92670c1608e43134cc5828a093c34e91cb01be43349609428844f34cc305822706ca2b7a655c6bd0bfa1abc06580c919262fc45de9018947308e469e869d1471329e28c85f90bf614742918d37163634ca5dbc04104721cea51ccd350dd228e2035c06b05ca0b8462d81b91a3d2a3e0dc81b71a3e0cf460a406b85da1abc37682510d5e2a3c03c806b00c6349a547c6530cb628bc34e8045009634d460a84a519f634ca51cc5e51a6d28be06d864b0d5e532c07c49cd8186272e0e78c14938752cc69942d98d7a1abca4782d924dd227e0bd80ed113d260e0ca8cfe92ef196c32594a11f35258e09a810292a3530c134809a920f436c699489f808e3f8a3cfc7250e131c5c145434786be273219ec5f90bfa0a241188cd2866f1b1c4de4331806a52ba145c5fd067a227c10b8331051617e41188347194e0cdc1848363274e506a1a3c5fd067a227c10b83310516531c1708cab0e1217e4a67833105160d5432e86bd29a608844a88324866f0cdc2fc85fd04620cf444f8217068e0cc41458ca7066a506c3cf820713050cde2fc85fd0462227c19e833706620a2c1aa865d0d7a0c7462894d11995227e14a83468f3f432c58c4709a74e272a1a3c28b068e0cc414583550cba1af41b1835d15c62424483879e867b0cc41458355298e197435e9187067a1c241b1835d15c624243cfd30f06491c2619e828b068f0d5444f433d867a0a54a61433da98e1af4357834505ad0cde198828b0c960cdc1a3835706c60cf48a989f8867b0cf42fe8673042e0a2c1988337068e0d5ca6386af0e110cf6357864b27ad0cde339828b06aa0cf44b185fd0ce60a2c1aa833d042e1abc325870b066e0cc4a638709a4661bb430f8708868f1abc325870b0ce60cc414594c70bfa2c644c1879f06f62b8c1a382171472081ca7287088f3f19cc198828b0c961e7c8a98ae306ba27aa3cfc9831632531c2fe82170f3e28e24b1c33105160d744b1470999563314170949f194d0cc65668ad30ce625dc33394e50e12192c357870b22a60c9c19b8331145e2a3c30282591241232e35786ed0dde0534469470995a62a7456694c70c961abc339897729861c2c3848cab040e0d3c517470986f60a2e1458ad30516192c35787091386)))) (q (q (q (ReplayFast.packedGroup 6 0x17e42fe86af0462537c4c18cef05b232ec16d82bd14ad260e2fc891f187a00e442984191a9230e45c484e71306527261cc6bb0d5e14440cb949c816f17ec20b83c7088a465405b4c15825a50ba05bc891082e4c1427080af007230e45ef8085016e014c05987550ebe1dac60a8bdd008e3f8c42980ed17ce04dc5ed40b7912248dc5fc80b720ea2f941448bed03722f7c0428bdd18b607045fd4c5b8aae148c8cb4c39912248dc1e786530cb61aec97f81af036a06cc2558bfb0e4a210a05bc417260a138444880af00722f7c04280b70eaa1d7c3b58c1517ba011c7f180e101da04145ed4c15a36203a45ed929d18292fc61e780af17e13056a588bf697e3194c32d86bd0bfa1abc34e8a8f12a2529c0ca818f094a2ef416e8d0b187a25ac65d4b8d8bf6326420b8891078e2f8422291948ff7001425685df0ff6327488a923c951f17ec20d92e70b220f1a3fdc5df0ff600124e5cd530a3e3192279c4c709e51fee32d83cf0ca602bc25684a5018a00f401c865d0bfa17ec4c18951222a06040cc8193012e270c1e583c70b26019c03d841b294a009c07089a104d206ec3fd80810136467495549a189c21af42fc85fd0426462c4d089cb197e4aa451cc22d0765272e4b58d111a3608f495449a197b630c4614826d1341270e0578951222a164498294a5088a06ec8ca87fa9307196c35e85fd0d5e065ca538195031e34546218963224246242fe8217198225ae15f8a5892c71aec2fd86af07960f1c20c851092a3196c32585fb08f20f2c1e38067263a0cc608883308ff72fdc5fa85cd17f51d463a887fa912317ec20b94b69103356c6a1852318c9210e14586bb0bf241042a08b911719146e6a684831a890cf6913833d0a36147462e433d9a82148c6314227890a121c69f4007a33a026a002c0051872001c69b8227032617a46494227800a30e411380ed02820cf4003887f006a1aec3578d390a1a526c421487f8d7605fe023804b0a7902d6074811e800f21fc649833d02fe14c462d8007016921fe19e817f0a62316c0038d39000a30e432d86bb02f615d42a483958cb6192c3578394908700d43259067023251ec8dc8cd88b0b2ebc2bd8bca872b063c0c8847b0e223362003c0051872061c0c98c79000e324a19ec0051872089c142c1412589089e62d8285044e31e2142c17f000a30e401a80ef012205840e69067182a347c0248cd3067a0b9c4484227844e05fc0028c39006a196c35d865d0d7a192c3578157050a064c0c78191037e070469c847b19fe0c8c3888d1f19b20c2c0888b070b0a3f8a17dc04522890a1664980b5000f04bc07480051872067c0ce8cff17e2020c063800724e61d2c3a38c050f0e1dcc3bd815b03ce0ca41bf907519d6334c9309173196d089e0028c390aaa059463c909f01d2067c0c9819d19fe324c5f880c7000e464a104c0ed20cd0716325922082ff34ec0bf8d39000a30e432586af0412071438842098cb6192c0bf822708f62fc469d8d39041231e42ab86bb0ade001461c85fd19b2045c1428217196e172c649819119fe09b44db428582fe001461c81171a72089c69d927d038b06440e242279a7605fc69c80051872063c0e24209800a30e40bf8d391a7605ec0e2c5cb192505fe69d80051872064c2eb8c9281230114048406b8bf217eca40400784d209b4a618cb6800b001c0028ceb020208ec1ca400780d600146758137000e316c07181c517e20824081876102fe1e241134209800a33ac2fe82b7057a0aec65b8cff050a085a0e2c00718b6038c0358d35000a33ac09b8101019205fc421810282ff038c01f8d35000a33ac09b802d0bf217ec3ad87610ece1d041fc926707fa34cc1f9851902420b94a4f8cd2800f01ac69a800519d604dc016804702fe0bec3b0887f1102305401e873b180a1e140e28cb7057a4a6c0818c7901c2001c104890717e24bd413694c1139633fa483c5fd0bf600cc9b6488185f61d840028ceb02020b6465b929b038631e243fc0c5019630540db8c9285f701ac3c482fb044f089c44042fb80d634d40bf800519d604dc01686af0e82010c69982fb0826105437842fb805a01ac69a817f000a33ac09b8741007a30540218d330bf217ec1f894b3093a34dc2e68d3a82ff0fe420483fd138634da035c06b192600146758385000a05fc63c80e519d604dc43f81030ec61efc4a882fa80d70014675806b110341d4669487f800a33ac0808843857a0e520bfc00519d6241c6498843057605fc67f4843920e324c00281010cb61aec35e864b0bfa17ec357896317e2071465b82db108633fc93e826d110221fc0c081691a72145423d896b12d215fc4b34843920e210a4b1c90702fa324a483c00519d604dc0808907018e030c5f88c1505b200cc0c4804503964a149358d3b18b6329c8cd4907800a33ac1c2890692a308fc4a84907800a33ac09b81e7000a33ac08080fd072b0b6465b41c5800a040416c40fd8efa1eec09b823b01f902d62f18d38800b071405a875d0bfa00145f8803301162ef40c48cb719fe0afc0be8c93026a040c07080e320ce011c62d4005920e02d46028395182a020404d8269000a037c12794c3196e09b467f839305390e561ca81c5016a1d740d88c93026a040c07181c318b5241e0e280c70182324c0d88c14908705fc6494395856e48ac65b82bf19fe) (ReplayFast.packedGroup 6 0x1abc35e82dd222a17e4a5a8a391976342c62f82bf233622c41e988a894730014057949709c2445405885e107fa33046328cdb046a3052250c0b1139604d400280af296217f45de84a1292e138488a926b02161d843b187bf03ca280c2f085d5198233cc6ad823b2476350c02183fd0e81280e0588005015e224488a85e31a9507960028891015e44540588055019622b40f28d4b19de41d417a85cb19ae0b846a68d25247609321bfccef06fe342a4e5c005015e52c444891150162270e62185e1187902be00280af246e48e4058496ba9b226823a4c749013d230e129906e8413011c10440af816200140578891248d02be05785fb000a106c1e3865b0c961a7423c40af800a00e435d86af12d6105c44893050a22045408880af0bf617f40238027250604a47f180bb03a24c2a057c00512d6105c98286bb0d5e144489b85fb078e224401c865d0bfa270c05788c3042e3634a48918c918702c42fc8005082e493461f8a031396493c4488a57000a224446180b1018617ec20b83c7088a17e42fe92f50e961cfc1198a38938700144b58417260a1aec35785110222045405880051122105c2fc924d187e280c52b89c30162031c01585f9000a105c9268c3f249e17ec1e38445112200e42fe804501a6009c03e807f0466272c39d8c05013a295e5fb85dd17f1280ea708d41081a351a4e5c13d025e318a4e1cc1b0bba30724d0c043008233524c1c9cb1a8525ae92380b0918700bc0158be2915b032c93f44a1805a00bc614424d8ca6196c91f80b783aa1282058c0b1000a02dc601824d0d3a1abc45694410dd922b61269237193a176c64d451b84a64082126cc99247a44542ef8c9c844f3c4483340b7800a00e42fc80b70832525c8168227049a152461f851a913f124c820424d8cb6525c32985f90499089ea4b86530cb617e4113824d849a152461f84a5108706fc25042278dd24454a588963083203748168151044e192c25b80f9008e01140248c011816302417288c2816f001486680b7246e52e48e888ac816f106c32d86bb0c9617ec3579305078e46fc2c880b6844f210c8668227246e210c44f88ad9836176c60e489f882e037498286bb246e1abc2888149205a192c02280f89087089c20b902d0bf211fc82080390d3a146e06e86af0a3615be91786ec8a3717e40228049182e3084604860b129d089e23f8227049b192c88a94b112c6196c23c923f1832177c60e42278d7617ec3578227260a0f1c86686ef23a2280c8df42278836433205bc18f08f102c600280b7049a001405885fb25ce525c86640b1800a02bc0588a030bf211fc82082270a3602bc35d85fb0d5e15bc2888591032e0f1c0dd94a48adf17e423f9041044e146c35d864b0bf610641e3865b222a11e40be857511590cc60e086f48163001432d86bb246e0cc497f80b108fe15bc2cc908f108515be27086bb246e1abc28880b108fe22442fc90410ca615bc44f81ab036606d40b18c67188a1c9469688d1235225461b2828a913f01942fe889f042a0d34109489f8d761abc288804908fe138444286e90766227c456c1c10a921bd42e1489f807a319c2a38d45188a357c06084011829221635790d0902304b48cd47fba4d622e22b7c6bb0d5e02bc01c86bd0d6a1d4486c40b1882e224401c92830bf60f1c22285f908fe410401c81bb0a8e4bd43a38bef0ee6030404081bb015e011c7f180e1211e0a2ca4e80b10b4a31fc696836702b5151e5f9848717f50cc60028891015e00e444f8005296217e423f9041112248dc2a3833d0cb61aec2b7853d015e17f41988191022e0194498893324fa0854456859d110a081c6614547a96217e482086bb0a7a48dc329865b02f615d42e181c10e4109362fc847f2082325c2418487193232842fd8417078e11144488be125ea1d2c3af930509c248dc1268c25034a46c40e38c4a849b20444488417260a138401c94b119360ffc1268c4b0a3e04cc2a3424d822202bc02392831fc502de00285fb016e093464b840f078e11143fd8891232a2f823fdc5fb081e0f1c8cf85f9187e410405786530cb63264253923b0a6e326c62587fb08da176464e47fb888a138432d864b17c211e497a85090e965034612424d800a17ec126841711220f1c22287fb232a2fca3fdc417260a224491b80af007217e461f87fb00961aec35e86b50d5e3f8c0888511296643623fdc6bb0d5e05ec2a485108ea3057c940424d815e0014329865b0d7617e42fd86af0ea2106c97383c7049a41045018983094d09360028751015e196c32984a50bf6106c1e386bd0bfa1abc5478a032242254461d824d032a529c65c901912d634123a8c0af14061fec0578a571a8e26840cb8963088a05f463d840b096703143a884b2934302bc52b8c3b0cb6194c25287fb018a00f401c85fb17e602044e183c712c6019c03d84191a8204e40c081991fc631ec07083cb09c2164c8d689a10ec209a43a6809a94af194c32d86bb0bf217ec3579041081e467c25383c7130748ec8df47fb815e194c32d86bb0bf217ec3578d3f2082103c61f919f094e0f1c270923b0a6e111462f8a03187a48248d88bf50ec21d3497a40b7815e00143fd8b8d016e260c501c18f032625424c1cbf1016e196c1e78653015e12942fc89831a4a41d4a6f8cd70512280a4c1cc3d0cb6194c05784a50d7a)) (q (ReplayFast.packedGroup 6 0x2ff41898bf30c160014a478be30c02073c329865d0d7a17e45f6832515be07443928951159100360658053017e00141d885fd00662ef400688ad12ee32ec022808920ea342c8338cd701c2082c3008d510b5a1c240868209039e0dfc61e8d250ec60afc1ba87bf24d2074467786e924b51c262fe8bbd197600141d8865b0c96488c61e927704d25174056410d8196003400285fd177a32ec10586011aa2094445680450066022483380bf0d761af407f810d033a01f42109246849b094401986bb0bf217ec12681d525ca407c0a6853a8b5b032c00680050bfa2ef465d88ad20ea335c02280330112419c07083b112ee014c05f865d0d7a1e0c3c4876106fe317c8ec85ad05ca3494677838d039202f4a2b832306e10dfe68580330e11082e06585fd177a003465d88ad20ea335c02280330112419c0708005076225dc68580530cba1af41bf8d25063a082c3c187890ec216b462f87098412273461e45ad80a60b9c8ec420b83e6015405f86af252a082c134832d015a438458b437f86fe093c06585fd177a003465d88ad20ea335c0f980450066022483380e100a6015405f86bb0d7a073c1c691710392093462f80ff04d20754810820b1a9a104c3c18d490ece0f5628e811e86ff003406588ad20ea335c00283b112ee342c2fe8bbd1976014c02a86bd0bf21abc677837f05ae0ae453992950f0a1ee417a8221138d003600681418d3a4332006c0c3001a0f5460b80050d3a30842fe8bbd180e180401980bf0bf210740a08c0120ea30243058943245e302c1728ac8828310740a08005018600341ea8c17073e1a7461085fd177a301c300803300ae02fc2fc8047028e01f41218c090c162e5c25487dd07761384958908f0fd2307c14585ad07b112a602b8055103e18920a0c005018600341ea8c17073e1a7461085fd177a301c300803300ae02fc329865b08fe12ac384804702821074958814709c201f41dd82430faa30243f092a6828300cc00685fd177a030c60383d50e12011c23f8c17000a1a74610860100ae02fc1d886bb0d7a1abc60d84bb0e2e302412194d900fa302c0a084a917fd1c5e002839f0c024a9c3f187850fae4a541dd82b709c213a48228bfe8e1311fc0618c17000a1a7461086010d7617e42fe8c010e12107460d853d0a3e2ee4305823118111c260618c01000a1a7461086010bf21c2460d924d0a3e2ee4305907518111c260618c01000a180402a80bf0bf241d460492a70c161fa44a18791245e468460540b180a6015c05843d5801a012c0ac849107aa030c006841102b2124460f94b30ba2306a1eac1e303b2057c483431389260562006c31300190cf615f919a86270114019808902be419a0f2c6db054a0c4a006c089017e003405e41598bf217ec984400d801a0114019808920ce038434e85fd177a194c23f8497092607940ac8c6b039e1c943848d3082b317f45de800d08fe125c249815920ea0014329865d0d7a17e46388c6f189231ec95381f3039e182c3f48725064a31d456f879105160d9c8ed41598bfa2ef434e8089008a00cc83380e1001a11fc24b849303ca1af435786bb271641d419e81cf02b10cf600286bb0d7a17e407f8c4f14f606743009257178905662fe8bbd0d3a0224022803320ce0384006847f092e124c0f286bd0d5e1aec9c586530cba1c94192828b02b21c5c6914159808a00cc044906701c241d42fe8bbd009a056438b8cce82b300141cf85f90c164a9c56f87e302b232cc1b3836513a9056600280310bf207cc300872b02b22f120f2c6bd0d5e1aec9c59075009a0014018865d0bf233746618c7f18ce35146af81f3073e180430592a7178a1f8c0e7872b064a056458a400d8112011401990670d761af408d80ff01c206740f2907500a6015c05f8005017a11fc24b8493001a337466a839f0a4602c6058811e801b1aec35e811b01fe038402980bf07aa494408e833d05ca00341278cf50a4633b21eac0570eda1f9c1ea85cb1a890f56002839f07aa4a9c291869d1abd12861cf83d483cb02fc05e811b00a6015c002847f092e124c4408d43023e0e7c058c76d0fce0f52057c19d01fd00160f28005015e4454a588963088a525c27080b10942280c5fc80c7113e350c51c89c318f9227e00280af222a07945fc864b2962258c32d8479088a17e4820889f08fe465460e4a3981620014057911503ca280c5fc80c70c9652c44b1865b08f21a746ae84a1026a00b422284011472307497a874b180a46ec5db823f19b653646794a39800a02bc88a864b2962258c32d81e508f21a745018d5d17f21284a4b84e1016200e40229075250a336c8ea8c649407178c05849cb818e270e959916525b5128600280af222a52c405885e31885079600280af222a52c40588891138612840c48005112202bca4b84e1222a02c40f28a030bc2175460e8c7d1ab64acc91d875b296a22c65f792f083cb02c409a84a10312035c0028891015e525c2709115083252c401c86bb0d7a0114044907520ce038407f8147296601f44d094b5046609440f291d307fa10046a841e5816204d400280af292e138402280390112419c07081050ec61efca2085fd177a224406581e519760af467744a181ae17f45de8005112202bc20c803913961284a20922f0cb6194c02584a5009200ec02380b1115a04d400280af2962) (ReplayFast.packedGroup 6 0x2ef400283b1031e1a74929819b0c961abc0ce87110bf241d418994db179d00a6005800d000a0ec435d86af005205f40c4818b184a327428a84eb001a3234612800b000a0ec435e85fd0d5e2ef40488c8105ba02c460140298052002c0068053000a0ec435d86bd0bfa03fc02b806f184a300c07180c5193210745de869d20ea32049298c830066068464682bf0206468c94a4033817e002c0199075001a309400283b10d761abc64e851509d624a48d4922f063101be35d86bd01fe00a4005803300a600141d8865b0bfa1abc0a88197032a529c28a8575021a0314037841d0aa614645de869d20ea40641138c431a2a0cf46604227800a0ec435786bb0a2a17e42c28cd9088a51ec833804b250e012c00280e309d60edc4558d05057e32e2086c6bb032e00141d886af0a2a015c2fe8bff177a001402b8197183a13ac0ca8c0f294e1af43579019021a301a014c00b000a0ec435d86bd0bfa1abc2898bbd0122089c0ca94a7203200a460d8bff181e301c274810d857e297a014c6bd001602440868227032a1aec0cb86af0bfa2ef480c94a7000a0ec428980c500de1a740148d59188232fc6888d530c020afc925406f8d76196c2ba80050762192c2398cd91a9500a62fe800b177a1aec00283b10d5e144c037806b0d3a00a46218c2924b2311c27292fa805300141d884e90052351c6828cb929aa49b2014c0e30051089e0068053000a326c6128c0309d2038c062810519321d6c037806b0ece4a7464b410d8bfa2ef435d800507621abc289800d0d7a05f40c48c9b184a32046018c8d05ba13a4058c2bf018a297464c869d24a5024600580330d761af402280570ea203fa014c51f0051015e01985fd0bf60bea014c057000a13a4407400b8052002c0a0406f8d76043429e40298016024406080c9001a326460c94b920ea335c6a48c5f0ca61aec32e86bd073206f469281bf03620b9c6a6853b0e4a0c9428e8a95150e0d6c145400b81220304064800d017e1af40148c9918320544022800b00de104c058824f073248bc8108037203a41fc105c34d060d02c63578091019200a40608c19008a003464c8151145e1bb2037c00b0122030406480291832003464c86530cb6210a005c029012203240608c1920ea335c022800d1932317c05f86530d761af42fc86af001601bc210841329be06f43a88d25037e4e2c1738d4d0a821c7c5c88ac2801741d466b804502a2317c00285f90bf60fc4005922f00fa33bc124825105ca32ec6a894df0c022b22005c00b017900a6058841d0122030405f86af0d3a082c025806b06263004376851902a2014c05f824f073240845ff80292335082e113888520ea1a7420e820b1842305c3058c08844f221434e841d02a20e6432985f90416308411388ff0e4e0a2c198c3310e3d089e00285f9245e431c4a08601180d082e0a88399049e192c022922f218e0c1ca6e80108163107404880c1001a02fc00283b10bf2300c02283130d3a41d4a6d930d245e00dc9298940812302445f9800d17c202c491d81bf17b203145fa806b021b104492640b181222fcc0258bdd001a2f8405f80050ca6196c35d85f90bfa17ec08685190a7602c42098bdb07e221543b7878b044e129c34e8bfd041652741c8823100da00dc5f28be3264209a414e420b97f6194c105422797f600345f08653037a082e3cf8bec821b2fec35e86b50bf21abc03590db17ea104c2e68bf6816300345f0800507621aec35e86af016205ec9c58193072a2fe2058c5f901222fcc2fd86bb0a76104c1f8800d17c2012c01a865d02f60444113409197ba02445ed80e3021a148c2cc8005073e0f3c0068be10ca602c42a38bd9037a1c942d2828a821b00345f08bfb021a06fc5ec410d81222f6c002839f17ba015c1d8865b0d76192c35780c517ea1a745fe810d0416145423d8bf906ea18045f194c3291e19cc66c816503550dd600284eb07761f343b291b0841700345f08bdb00a606645f5919b056e0afc9378be2821b03145fa869d17fa00345f08bdb01c600141cf805300ae0ec435d86af0a32147c2908bf702a210742a984e10a2a15e40c08bdf010a46c41db875b0ec21dcc3ed815d077617fc229409197ba00345f0805700aa02fc00283b10cb6052404885190a46147c5fd8bf7021a2f640628bf5083a1a742a9907517fa140c5f2860b252211fc953904b0c4d043600681bf17c102460488bf5001a2f840c985df17f102460068be1000a0e7c5ee805300ae1a745fe817b17be03a408f876d0fce0f64305907517c9003602b80bf000a031c061800d24ca2f6434e907517fa2f941898bf3073e182c0868bdd01222f7c074820b06ea0f648e6925086eb0c4c5f980050762196c28c85230a3e2fec5fb8497083a053450e929084170034063810d17ba015c93280c317b241d45f2869d17fa0c4c5f9860b041600141cf8045017e1af42fc86af17b60dd428f8bf7083a48bc16c8be705b62f8c15e82e514550246002831317e60e7c04881cb17b62fec2918375a5d22152086c0c7001a499434e8bfd01862f6483a8be506262fcc305820b008a4a14086420b800a17e401b820b1281043600680c701862f6483a8be524ca1a745fe831317e6182c32e86bd0bf22f7c0868beb06462b7c18581cf17d9082e3008be2821b003406380c317b241d45f292650d3a))) (q (q (ReplayFast.packedGroup 6 0xac018802d11de1b4c0d0819f0332229c6b486c90bd2175c87942c1864e00c4002802f005a13347fd86c105da0b1c14f82c1114d163e480858d0b1113be27785790b13511448044ef91f600bc27788e9120251143358589229a1b44477458991d220ac40990ed0b1a23da277c4ef0ce22402277c901005e00c401685890b1e23dc477859b0996151436284ef10061ffc32a88130c0e18dc2ad4c6781e24d2255bc369156d318e01780310d8e181a62fd1f71fd53176162882f04e13156172916c989f49dc15f87890ec2040a1c8c3912401122636e83d30cf6169c21684cb0fea1222007c00f2921232e00788ca8ea3003c3a84209801e0822626c00f29793126007949a91a7003c4694c47801e4e1a620c00f265d30f600792f29877003c88b4c39801e512a619c00f284d30a6007914887d7003c1f54c21801e4d6a60fc00f2711306e0078fe09833003c9a744dd801e137260bc00f2185305600790b6981f003c98b4c0b801e48420b4c00f02d1142e007850a82e7003c0b94c09801e48ba2b5c00f0ad5301e00791269807003c8364c01801e480a5ffc00f228d136600784d88783003c1e04bfd801e435a5fbc00f1e3d2fd600790d897e7003c7f1428f801e0a3a5f8c00f21a5214e007885297d7003c7ee4867801e219a28bc00f0a2d2f76007907697b3003c8354bb9801e420a5d6c00f20cd21860078860972f003c8144b8d801e407a013c00f004d01f6007807c9713003c8094b15804a4b9255bc221156d2bb635d940100092b0e00786b905660ac412f9148956f415483493f2951f08bc89c82470de529fe007841d21590476098811c94f701ec52ec46507991efe36287be94af1be488f405781d2015a31cc665270509ae31c826a947300848014a2f8a32515240ac6f9102928ae2bd90ee943b0cb4a2d46a38d021a8a506c36327a913e627c929e820704b408144a187f612823cfc4130f3d239e1cc88e68b6b135c9ed45a98b6a16a2501c6cf22652756367912a939b1b3c8f542d78d9e0b5a086c03f021916c62d885ae938f052c0a686f29123193c93a4279912209e24e1c031220d13e635884f89327003c210825121a5040e071810292ef112c44d46438c8a190c37c84c9223e4f3a49bc4cd126d258e49e857b125925462668549113d2536324864f0949251e358853c9283362c77f844b1de924ee1b08a7e926f012c02385490a7924ae2f185df1e0124a641a91fb1fb1244687690e310ad243e9e98251096e19b4344843126ca11cc06b83b1000a417c14e409183e6024216dc6cf05b5176633f85a5099610b42d585250bb21222483c66d0ec61e742fc828d241601a487a902f2429235e0078aec918f04dc07e9036916b0e7c1fd83ba8497092c168920d239d22b601580c10e61122e24592148cbf133432f460d8c1a0b3424448ab801e1bac80682532249227e36685109137031c96d48898d9a235a442cbb1065a2eb410386670d962adc151887d19522832126c259049913d6099811e89df13d435084ee9103003c03e922f04a21bb22b7c00f01be142c2b7485b9da237042418ece8f73003c0238d4e8f3f14cc8d7802307e51c5e171927a8c5b3ec46d0844b1f4501b600f843727ce48c423d40698cda1a1425f862d0d3d00463248659050d003e007885b002100e63308476806f0d5485940118f3e00443378068806b47bc1038992801f220401b8039006a4a4c366806d001e410c3ce879f002219b438b87b9118e251c4a68911126e24ec15086c70dbe441201bc79f002219bc44088890f3e24ac036800f20861e743cf80110cda00e401b889b118e251c4a68911040e08841da8f1291031e7c45a4843908617942f48df2908738a42f58df48d1f096c34747ed8d8e453a3f3d36f0fda4e4a3edc22120a91efe2bf91fc8f7317c44a3479fa65640040344783a8d651a23b1c68529111c96150854688ab1b1422a4717806a00e461947098c561baa2ffd07121d108a636d82288b5b039440745478be23132290c44b25e9114e75582bf1d910ede0c68ff2872b3bd49b88df686ff3d6478543758dba151419ec3d3209d0c663ca90c48627059483242fb8d8a439a16ec3f10a810936302832d27a1089e1da8fea83fb483408c410d821a19b473c81fd05ba39fc0208e59049a04348198e4f044e35ec225890f0c021a6474442dd8d360432126c66f0219089e086866f1cf200f46de923f092639fc08686510c92010472c8c6918ce3e6c2308e850bc2391c0f6946683fb39d40acc40f281d043601e8dbd01a200f46de80411cb239e46348c670126126c0fe90430082090c72c4093817a007c00e8093012a18549bd83f08163034c2088493252e0fc2048d1e300df468c94d4057825e469a019c6df236d00a633291f88017003400283b10d761af42fe86af001600a46258197031e05f40ca8c651846145407f8c5509d6015c600803318d62ef462790190c0249b2019c029018a1a7462f40298016003405f80050762196c32e86bd0c9617f43578029031e060c0ce819b18da32743888c8d06462ef40198c9908e603142248c0315de2dfc1859253049a323a019c00d001600a40c785fd177a060c636819b0c961abc0ce8711193a00141d8869d24a600cc601808500de17e42fe8bcf0462536a037c00d00a601ac0ac84910a32469465040338bfa) (ReplayFast.packedGroup 6 0xc7a453c67d27751fc670b82bd1e511eb6821824520b111462648429076a453458e8069106217343f8845080d30ed4872914c806713dc26286b10b22164c2c390c100661eb445389cf00d224045c28b1f21da207485588170dd61bbc5e989f512b60c0456988d312060a5c4e249f5931e29f2480c0330b0e164c5e647ff814209843ff4069806613f435f859316ca24040348a7c920300cc2c984c50f5a229c2c38bcd0b222e1487688172182273c58f82a31201273e45387ad006613142c885930b0e256c5c28c07179a43b440b8ad32182273c87e8a7c939f0a84480c54717a5229e01984cd0b262f0a3d6c03309ee133435887ad157e1b7c3848bc08f5b00cc27b86b10dd61b74370862b15a10cce3708ad280d30d143d640338b0e164c86084f7099a13143588591128a1c9c01983330e4e1bac8a18b57217e18ac87485f10cca2d8440c881b0cf201a43038355194609548a543338b26164435884c5099a13dc2c390c1128a1c9c019833314de1bac874861f0c5628b440c8a79214e1f044e4433389c2164c26688a706662402453c6db20761b6445349018b26164435884c509ee161c8608727006613dc26684c50d62164c2c386eb0c3e25143158bc715962f3c8748819214e1f0450d43338b26164435884c5099a13dc2c390c10d7e251439380330be21b1c1998b4f16ae1bac87491050c3e206440d82a30caa01a4570860506aa45844c843338b0e164c35884c50d7e133427b89010d8e17c44a28ac5157a1bac87491050c3e206440d8c590caa01a4546860506aa0ccc4ba49018d8e17c415087450a8e195440b93fb127a1bbc37583050c3e24044694033965a1bac8a1861f0c562dfc5288aa517060a8436380331401263e1518546928b168c2cf8bb492030a5c30289b68e671ccc28848fb88360e9c1e448f78106056a02bc0c700ad23a606d827b0721237e33586870d3d236e16b82ad208521c606492da8f6b0c8c8ee86bd056630a23d1c93b139e0d944ed474fa5ba112c3a7478181d205722aec3490b3e157238ac3490b3e4ef2361c9292236440a340c14d0a0a4b7a1eac0e907a919061b881da8c770d9c8b4461584920b5a2ecc6db0a923fec266888905da187c175811b10e10e2e1a4880b215e0f4c2ec434b8db60d2440d859f0dee15ec264855b0c7a190438e8d0110e50d261a488790b3e18ec1a593ef0d850d2e03483490c760d2c340859f071627a41b58763079e18ac23f93d30c2a280436c84cb0afa43b47dd8817092242c47d885e50a491c16208849326251a0631d83490e4e27da1a5c34b0c770d242cf88790abe1a0438e86db0db21c9c567862b0e0a18ec55e90a5155d18ee37b863a8e0f14bc2e1463b885a2a6c55a829527262b2c46d897487170d242cf88790abe1e8c31d868104b61c7436d838b159d18ee1a488790b3e18ec361c71d0db6275a31dc67f0c760d2c3ce821b0c560d243da86f70e2a18544eb84cb054a0ba43c082ed0d861bb2353c6cf0dd90d2e1a4859f10f2157c50f4349a88a01a61a486a70e0e01a434288b280d31c9c1a4834b00d2167c43c855f0b262d12459c6cb0c56482c9be90470dd610740a9856e8d4f48141a4434ba6560d26034834b0d4e0d24453c62b156a1c164448abc86930d2c2bc859f10f2157c2aa86d909964fcc38e863d0d020d22353c34b0af2167c43c855f0aaa1b6c38e93f50c7a1a0430a84cb0693212440b90b106921b34352c7630c560f3c37585430a49185650290a514210d2e2cf887906961b6c7f6871c8697167c43c855f159d0d262cb8a1f0c564f4c502406989c2167c2aa834b0b2e01a433683491fda4fbc25b920a869321e42af87a30e3a1b6c4eb8acf04b60e2a034c7a30b3e21e42af83490696155427085970c2a01a456f461589c215542cb88b31fda229a1a5d20506931c9c1a484e10b3e21e42af87a30f9223dc1a5861486a318ac3388e08869715541a585970cda12dc1a88295068a482c353435193ee1a945b0434b864e1c1c369834b06a247fc4fa87c314891a9612d868107151856270859f10f2157c2aa8adf0c2a1c1c4744349864e13842cf87c90aaa23dc352834b068a0d2430a870527e225b2382d1ef266228b2353c9c123de29e2352c59f10f2157c39388f7064e1f243528adf16c22ce4353859506a24e4c33f8b2b131e4d7c40c46a58b3e138447b85550d0a1a9430a87050e0e1654315920b0dd61074a3446a58e4e0c9c26485790f92237c59d85ab0d4a50544fb48df8e0e237a47bc8790aaa1384477866d0e4e167c2af8341066a0cfc8ff8b6091eb1b6c56748ef8682165a474c34b11bf0d448ff46158b2e21e42af8adf0f4601a64f4828d00d21a1433687630c561e74340838b27a61e0c12a8614916701a433686850e061d8c315879d27a61e0c87a8614914f167c2af871d0db64814567455f8cf251fa187c30f0abd221e0f581d890a312f4924408d811a02b23ffc1611e2119c6128824310a118de218921701a230fc25246078df250b22c7c433075d1626015802f006200b47018d6b08da37fa277c2c106920d1419a834b064e00ac01788df1166221c12c84ef04e21e5c3ef8c63128913be3338944858313bc47a85891202163c2ca92050cd61b2c37e8031000a23a430384cd1ff60b0436082c70f5623ec45386550cca318a303c8e911ee)) (q (ReplayFast.packedGroup 6 0x129a72bc5bd094537a62bd8bcc9b5b36b42ce85a516b136be1728de89b5b504c59e4781810a1e026d2c2e305c2395a6c2c80906a532fe4a28bcc889f113c7e88daf08963f125d9cbb30b46524a4a0ccbf1281113e2278da5089236b2227c44d089e3f0a65fcd85197d382609d812f1cbd1866025861907d23822793cf2716753cbe778934900460f22793caf506522962791cf9b10c602b2754c23b046e3aa278fc1530aa53c7623181ac9e3310742384d85889a11246c24f17981e406a789c3fb1a7d3c460c4839a9e171abc35e86bb17e937366e681a69b9f02a40f581a89b9b069405583529b7336e46e782e51b993c1e018802f1e5d3bd611b8f4c9d031bb407882d29cab244c2be893c9337266c2be89b69ca7394c596423981ae220202bc02b018e015c3bf8e8104723952778c6cf059e1bb2725cf351c9638aa773c0d1110118c6318807c9dc715ec5ab4ed3887610c42cb4ecf811602b201cc651007111aea4b846a9d67525c7564475832e11d2757c5670b2d025e21b8096998f405c66382da9a7b07740ed80bd028e34f2756c64b0cb611ca755c64b0cb611ea4b9c973206134d63669031055e34d2688d21b02e234424b9c97305a938a635e86bb1c513a9612e88609d1f2cb42c08b469d13019c03185529d0f083c013452b828e03d2140c2810a5539e61288c9a8e931d2481b44dfa476137a73ac64b0cba0a1a6b5c2770506198a6accd591ad5397620983f49cb747b428a4e598be217cc5e84e538afa2d5a727c57d14dd393672d8f6505ce3cfa70ac1350efd2ee60138bb9075d384620384011f7d380609a813b1c2137666ec8b3a9bd738046f58e15057a3c9a725c2bd1eed09fe0d2827f034d37ce7258df29c0337ac15d82b91c01392e76882bd1d6539265028a11143e122450b4deb9e42384415f8f669b97010c020803d1b9535ae6b58ddf026237aa6dfcdbf047608fc79e4aed8d5e2bb2300ce731d0e18047264e3985c60b9c7a14d8b9b161dfa718c12f027639726c5cd8b1ef608ec79b4e2981fe2eb2436c5fb10d936d601f8db49c1307fc0134dff894e128c21c83f29b8700fc6e14d59826a3562091c12f0246079a0fdc1fb042e17f4360410b84760af40854de18576042a1dec02f0c02101c1de4dc3808601047294db5808200f46da4dbf9e4608f47bf4bc197823aba6dec049048601f26c8cd911c920afc72d445388a60aec15e8eac9b230aec15e8e4a98db175c63645398a7214f26c5c23d04723c5a6c4c23d04723c626c3c02d24c535ee04092ae9ad704dc09a812d1c7135a620183ba9937011464d4d63a57e02b26b0c249049e0b526afcd5f1ac603240628d609ac7361c0608dc29abf031c06580c31ac5356609d812f1bc1354609a903d03cd353e124824f05b53526171916c9a8b2aec38e4d418096103c03e4d3d803604a20fbc04903ed34ee17f807c9a73006c0564007800e4b3269bc64d07de0eae1d5851483ef303c01381f7203533e667c80b281eb03d40944d358de215442a4812893f31e8c4fc410b826e4bac0854c718cda50f2534cc7114d134ce42a916b236134c622284e125c534b6325865b08ed349e24192f108fa1282691c5df0ba638b2690c27d26c1347e6c082371b051d3e040874e9a370aec15f8f1c8a73071c29c43db8a3e4a748e683da8e2f1d9c94e42f5825a0b8c38b927905e9344687b80268abb13242ae4d0b810602046df4d05a88a06649024d018d8a4d1267fcbd9075e009a67dc4cb21f250ca67ac14f01ba235a676c6b30d7e143227ec23f005a04dc8dd44df8cb6194c25243a789fa165c26f83ad033a0e9c23b4ceb84ea0a0424d4ce589064bc423e83d699bb012c20a851a99af036420b92e099ab13442894cd38a3e038c4074ccf82a2154a100c2010cc520e610390c510724532663c1ff0459330e77485e91f6d32fe778844f1b0d32ee7f89330996f170c5c88fb2936326c42cf85a3135526c64dc859b136132ae806851295771b6c36b86d9157532a675285eb1d1d329e6d485eb1b112c2e585859b162507be0f781549937034403e42b5856a3b4c2f28ed0856b17ac2f48f7484030804133801b0569325e1b2834a848f0124123807c89e7131c85a84f2860708648fa83030de507ee0fd8216806b0a8c196803499272a1c7184c7b839a0e6a62fd36f076a317a63cd29302b2197a638c59f0b46298a534ca710b3629a2637c6c50d9229da636c5eb0bd23f3a581c6e122092a1e136860112bd2a0e5438a8310be2a02442ca61135222145814c6ba76a1baa634c031005e00ac6c84c6398c63e5c2eb8eda98c7174c2f58ee0988f199c78348bb8bae173c77348af915e184445d4b9581ca038c71a4b9197222e525e0ceed0c023b8a5a2c501273127d67658eaf057a37b24dfc01f004a099a311c6230bd217ac7d749bd80f601dc2a949bb9f4a3ef43008f2c936719fc38e93f30abe1b6c55d49ad90ea157a4cfc601080e18a24c6cf251eca0af47094973855a084a4afc95f131a4cac4de495f937e257c4b9908f0b3216fc2dc85c1135a26cc4cf883d137642cc1b689f5131920f6370822107a620f482a4b3985460ca41864ad18b1a51124dfc727137d291621f8c4693eb26b41b989bd0d964f14335857923fe26ec1108d2128ae267a4e7c6c10a1a0ec4002490180e20c1a0b8c2b302e2) (ReplayFast.packedGroup 6 0x3b9c440823901b62fcc0ec422b9a9617ac64e4189909e08ac29780970516048c0c4829f012e0014357854d0a9614643a88ee71fba0b7460e8d4b18fa349c6a14189812e0a2c091829f031110e603288f111f225c4476422b8246025c35d9485000a1abc2a6854b03123b9c7ee823905ba30746a58bf9259e356a0c4c54b0a92025c982865b0c961abc7ee8fd88247025c32d83970a96152404b86af0c96196c982843920ea0dcc329851903da08ac29885bd0016062466c946919b6327463286e902460b94679418983da4c14755947b03360624714838927b108ae2a5854d045510e67ec839321a10ede2b385ae872f16cc7f0431786fa3baa186c0450096128a16ec54d0a92152c4b18cd9203e0d4c3678fdd047219b48e084330d3d08ae1cb8389268e145a04bc097068208aa04bc22b012e15248f3816f076e1354381854b0b664f1c83d85af1806193c32b91e50f05025e11580970d0e420204bc22b0a9615242a6830d067643ec0b1809701b606540cc819105ba0c5c2de936524264e6446984390dda51dc35886b3064a09949f48026862f08ac19f833b02c60b74a3b82170a96153404b80db1b7a1e742a4830d21f60c5c2978a9d0f3a0cec19f887a862f0cfc19d816328ee085c2a5854d01b636f43ce8549061a43ec90988810d660c9492e81e10a662a7443d42dd812e06e42a4854d038208ac47484d7067e036c2a5830d053a019418a8dbd062e080c0de879d0e0606440cc819502c6220435893b301fe122c16e868917ba129a16ec471153a2ec47f88b9c812f08ac19d81630e06152404b8c67208a1acc16e8f4303b60c942de925c85bb08ac19d87030a92025c633934900460084822854b0a9a0c341aa8317207e1e7416e8a9d26221c9c8018b4685bb1e7419f833b20ba153487d87030a92150c16e9311176239648608bcd149213245108bd515a629f436f82210f5d0b763ce854b07e22f9c9d940978456058c2a685490a96025c7a18ee71cf21acc192925d27a623bc7f9409784560cfc0b18703062e025c16e81a501ae14a4115854b0a9215341868163034a035c6de879d153b0cec8098fff0e4e3b8c54e42dd84560c5c19f854b0a92153418687030af223bc336931123fe404c19d8b631ffd025e1158317067e058c3818097034a035c16e85298d1216f4988843d061f1a6c04642dd8a9a152c1158163012e069419f85190a920c3406b829d067643ec1248dbd0f3a0c5c3818bb1247e37a416e830f0a6238ac2f58f3e861f0764299887a85bb035c261869508d1025e1158317062a152c2a4854d061a0cec87d833f02c61c0c2a1857911de0684336931123fe417480a820317620c3c1d88be7012e3b9c35882dc812f025c29481d897cf14bc43dcbd515a627145b28a7d1e1a2f4a294c0470a5a14cc0938cfe861f2f9c5ce430d872e0e24a27851727b2055c4ad892d127a232444e83690ab908ae427822b288a06642a6854b0d963b9c9959028853f1c9c482422b8a9a152c43d829f0456405c2a5854d10f60a7c11587270a96153443d830d120a407a186c87b0a96153414f822b06a61b3c2a5854d053e15247738b57120a328c38a8fdd110208e42ae8b2d01b6055c81481a508663cbc238429f8b6616bc80f9018845715245d8887b16ca37a42a6854b064e0a344ad8b1f179a407c1a989c50d9e09647738fdd1102036c5108359053e14a4360822b0a5a2e740ec8157061d0a7e58f8a2106b2096414f830d06e231646958b9ca05306341b88f42a03f0a4414b807c90f715342a58327072e0e2414d8517268e36f446885990f3a0d144ad887b1139406626a8353148a3f8280bc54920271c9c5a3500395362d5c59689f706d21c527ffc72716752d8e3938a9d96ae4ee440b8a9b16c2291c36d85f30542295a524ca9d16b229245978b6316be0a8426486df22b53fc65e6939310321fbc5e9936f170910ce33688d3098202a42194ac786ae2b1a7edc35928292f9e5e68bd30d8a2f9a62cc7c910364e4c5e64be789923f6c9c949718cfe4e4c216881b06920d944b8864715312f961f385b497c70d7c1a54a27854a0a8c51348f59fe218ea43dcc5906ce5054855887b0abe23d431d40358cce00d21dbc3b71fe92f7e32a8fea97b72f9c5ef8bdb17c602445f24f3f9c8a37dc75b8f3f1da910ce21984789dcf01147734437886e02f27f9c27f26d10b7606880bd039e007c16e443388664daa776c5eb1dd93f8e7f985969a5716f46954fe189aa4efa77fc5d31dfd3f762a6856e9fb351b42cb4bf3808e049c0e78bf299cb0ff467249f98f46418c4fc4fc3873e0fec1ec43b7876e165a7dfc0e924a134ae69584a284031ae41004fbd89aa3ffa561c6bd158501b6051806c8abb15ec2ae4f7b8df24e3a428c68910a122ce33588b287ab04f41ea439181b60e42456c03d115924ae2e4892a9e6b08d48d04a39867628e2083c12d020d137e26f8f349c23102c7084f77846a4c7a2dac689284110e621c85b48adf10742b7495780f2255a1e0c6bf0781183633d860c9eeb0d74a3a4c158cc230520ffc1ff0f593d666f681371d953cfe15e88109e6f02148cb4e4b9e6e1bb447d8f3e9c57392c71544d7a6a2467c26b85409e9b448c97185409c5738ac4088e7c9e87075c29881dc9e7f467c2a04f378d623f942a0422b894608ac79ac65b0ca6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183242ec6e1054a217247ac36711ea1f0a3f8c7f11ed132e609a899e994310d494742b184c60ac41014c9d9eda32747374bfb8d7e2fea64fc025259532761728f569913193c32b869e98ff2e447ce4c7b8d621bb2636cbdd17713166a46940a87572c6c61f83aa988b47244de4c07800a0ec46964bfb980e0c925fbc115022e0c1a2b5c56b0ae92fd676a8df7057a3ada3abc75717e91c5e2f487168eaf31b43ab4bf598da3c142e98efc97e7105c8914bad808600f46ed4b638d9a2c1a55ac50f082e44d24e7c92d0b02244a4e5c1330272378a3c0c6e50d811d5e2f285cf1e011d462f28e408e2f179474647119a4209f400e821685071a5414146b78f021d5c8bc46ad8e0210ec75285e089a7272c5a885a1167912d606b8d6b011909de171811c841302140418d64800f0204003408b818e030c6b3406b84ee1ab4357864b0e22022c1b98751034e06a4035820909a61adc00283b11d5a1abc2e184b50ddd082635e86af0d761ad44e7837319b23e6c64e8d5318fa125460e800d027a170c042847f19f101ae35e86af0d761ad44e78b33014232746a98bad04120034923813d03ce0384632806b0ef21c5c6a146b79ab632842ee8d568d5b312413b4547a56e2fca24ac28503b10c3e6e891951b390a3e9ac8fa084ef022c9958277156a0a140d3427791e22ad418785c304ee075c24b897084ef25c418785c3096e0c3c2e18495091a022c1b58ab5035209dc64f82838d360a5452442778352069c66c85471ffa04545b1828f04ee0a0c20b86630d5a1adc2864b6397ea266a55acab511e12c2e90f8b0a956b0c3c55a89710b86073404584b507352ad65b18ab512e12fd65fa832d1c9e29425facb110afa2bba5d7c12f03cd2ad60af808b156a06b45fb8baf17e92fde06f81150a162fdc1278d0720411d26063874897ef022c5facc7b11e12fce0ac82dc896b12e425a8b8897cf133c44f4baf82960bf408c4b8ba83a2ec255ac0d91d9d0c3e187897094172e2c55a8a0a861f0c3c04584c1097e2f9a187c08b02ca069c0d4897101b20c3c14284c3083e1bcc91f838d03ad2ad65d18ab5156e2eba187c1a901b21c04344830f0d1210ec337886697cf2e244874b63852a022a599c4ab19b1022e045828b0d5e192c3888b330e4e1abc35d86bd0d6a273c1cb8c9d0bd2354a599cc4901152b0e2f886fb05464d547f547a5a2161e9254ec5a32929263e7228efb0a3e3c0a386c6fb131d022e386808a934f269c1958b0092e32a747e648f191e225c24e3c6cd223125161808d3a86ff0c0417f845a81170dfc0458fcc91db234c375445b898212fc03e437f953a022e1bf808b02ca06a40d3845b01b215d4358890f0dd618cc28d456d80f246620fcc1f928c10dfe0458c3b128a23b44a2808b0ada271c4b881cd0b6e2b0c21a8fcd0352335c916841f04fa0e0c393837f17a515b64a2856d12e325c42e785d71e0515b60458b33087610d42b689451f9a022c0d4922d07f2107c20881a9247e09f40d385550de60a143b182c122722d8c7818e911c8a371c77d81330a3e3cda5b1c5e91bba3a0c7ea8d89018647ca4cfc23d133d2cce0458ac382ca06a40d380a70aea1ac480686eb052218cc81049cb8b4a168c59949c787060ddc7744945928a23c44e3808b02ca06a454e85b713952a762ef85e30bb63bf24e5d22d121e18cc20887632272178c2ed8ef90e4e3b0c5ea49c7811605940d388f10b6e25143808e8f25a6195c33790dd050a0dc40eb4945a75e022a487c69d0de523c62e489448d2f1c04846408b921e23c40458703153a3f344b885c3092a272c25d84bd02c62fdc0d48a49015a194434b801b21fa0c8c99489c719da046254ec5991722058c0d481a7050a07647cd866f158643fa524c0d90119272e381825f0cde2b0c3da81cd225d243e478808b121e2e442e189719fa617a478448f18a8e23c472984d30116243c2e189458bb6178c78248f191de15f4269808b0e4e2e1448785c30bb60e0c7824561a1da206c1a4408b8116158447644d3928a134c5e145618ac22d5c477c727179915862b08b65169e3f34478943321da23ba478c81b19460d22477cb3b096e2cb22b0c38306ee0dc4774408b81162b843938b1e83cb0d2440d85608117151c0f283290e4e52fc6f48a7d01162ec2269c59b197d022e89b81171ffa1afc26984d1035a406c0458e868a8f176c2f18edc83cb2d5c5a78b650b460e5c86084cb0db22d742a38ffd02ae328c0f28a9a8a8f291c15189f70a8e21d431d48ed9f3217a476f44338c6610ca474caf5095e2bba43dce231eda0af479647af81a6508a2f0c66f20f1159e2f08fba877b00141de89c3197114a65108c89163d135e2eb8efe895700141d880ab1d55122e43a87a910ee19541038feb28620b1221cc66d27ce0f021cbcee3168d0b7634484aa838b106478c4189800a101c1fd8d46824700145fd8ca1188a31fc6a6844b1395025e04b86bb031252142d98549012e0624091834111a219cc35d94852656152c329854d288e16f414580610e4e10e20b9c65b02e641920c4c123012e07140d0818d0332067c04b86af0a9a152c77386bb0d7a1ad43578f4317e62fd2091c0970cb60e5c0c4833f02460b74032806105390b7604b865d0d7a06240b183250ca6420414581230a9217e416e85bd15390b76357854d0a96) (ReplayFast.packedGroup 6 0x1c2c00692610e3e34ec20e80df29b215bc61e87b9076600ec0c48ca500161c8409787410e621db43f083bd022e3a2428c8fbf0d6a3aac0c1909f12c631f235ad42308fe00147448519139e12846a143bd801e0504374871f001a49840a98d3b083a536432586af0e16093c06f8c3d194a15bc3dc8721025e0ecc9f086b5088a0ef235ac14102a634ec006824f01be1ba4930841d29b21abc61e800f0e3e192c3858ca5257e270c14a93610bc61ad2390c5e318c91c7e0069261001e1abc0a0824f02a6140c69d80df0ade4f840ce82fd1cea0a721dbcfe32845003600786bd0bfa003480d8bbd035a17f400786bd001a406c5de82fd0c961abc0a08153000a0ec432d83b708ee15bc2c880050762196c3258477083a1abc3858f1f120a1c9c427828a876f17f4007800d0bf2487417e82b7049e050437481530d5e34ec20e80df0ade1ee461e83b70016138438f88c111fe225ca6d82211aa230aa38fc64b0d5e1c2c2fc88c9113a253c11094db0706332a1dbc00f0c961abc0a0870b0bfa1af4006901b177a1c7c1db8f1e8e3f003c0a080670a9e026a006c00f0c961abc0a0870b049e1ba40a980050762196c937800d0e3e485c7568c3d083a53643dc8ca50016093c0a98c3d12d649bc2f187208e3f00340078a8718310036937824f02821ba40a9800f000a00c41d8865b0c961c7c0069217187a25ac0c48d3b083a119ca6c87b912660ecc00588d0801b1c7c937824f02821ba40a9800f000a00c41d885f90bf62a1c61692930a9e2c6c4b58189189224cc69d800d01be53643dc83b311a323443bf4c4981ae358a616ca87001e192c35781410e16093c0a98d3b083a037c78f8d63076d2a1e14a81411387054c87d471f8282054c1b990fa877b002c00285f90bf613842a489c31636351c92783bc8d6b1ad468a43b78b2e003c04d83b703451ad60028d5d19822a1c5fc409b8bfa17ec2cb81690345003e00283b101361ad438f86b502820534357800f0d3a30b2007c6b502820534357800f185b1bb4778839321f5003e0a080970136192ca2186b5029a108473c855304560614007909f1ca9308e00283fb080634fa35ac09b0282025c3578aed0d6a3acc34e86ed083a3c7a35ac09b15da050404b864b0d5e510c7448c230dda054c2b78c4919b21ad2611c09b15da050404b8e890c96510c34e89a19892336411548d1826a04bc6114721800a00c46608c431972357238fc19b1d551ad604d822a8ce708ac2f185df1931026e0cf86af19be434404d42f58b16170a04dccdf0d5e026c3764123826a04ec616409b99be0b640c681410842025c04d932b0ce64fe49b18552813717e42fd8141012e2c6c4d08cdf0842026c1b9838920ea0bd42a88517008e356409142f58bf217ec58d85530256051c091c123190249042f5823b19dd048e005800500620bd42f58f130efd026e0d081410bf2025c21083270ca61ad4357809b0e3e1c8409185510b0e3b9c26f892703a63c2c4688bdb913a253c34788c8824700141d8865b0c9616e47ec409b8342050404b825119be1084357809b09c215442c38ee709be170c5c881228137154c7448e8d028e38a483a800b00fe45c41458269067e2f6c04d83471cbe1d2c61a8cb318ea4e8c6734e8d8d6a154c74481471e15337e0a081531a76037c127839319be43ea69dc14119071ba45f0c6530c961a7a4d0d075134124ce73a8be1000905060a0923c924f0dbc2e1490d800a243449383b5126526068c0898122fd320664082351905329600283b10bf2536c9298bce97c332046468be1150e3292658cc911a7632c2743c27d2401397e14a83709a230a1416d4ca98a8a1222614c69328991c5e38b8ca884c30074009801b04c230a2455c4672459197e21d856c8a7714fc727853b009631ac4554415a892222432f84150f7105d66888175004d383e1298e0e9ca304940eb4e4d911218ac26692930a924ffa71cc6cb22ae025c3774dc788ca4b8a40ac8150f8d1bc63788e4d1cc60b947a34b8d91c22e343794da5a01a14f2647cf8b0ba63e12643c23f1de91bc672682e305c2394222fc5490de10e9622f83a4989738e46d28e5e984b133429e45d19f2617446e342f5989630946438c8f24520bd21f3d2131a220c841f3931a9cb3009c26c92d69c9f1ac429d4e0f824a0c1a21bd041086e11dc03a83a8886f4e7c21b84769a5700b40188e268c6315342a5807c8c5f18bc3184d1b9a3637f415c8e0e868f34ac1a345d18ba2173476d4107820e45ac93d4e2b86de1bd2480c073120137a60a191de8e4b1c9440b4ddd840e199c1384ddba8fa2aba63fc5c318fd32fe15082ef197d0cf636e833c85d30a9417448b38d0a22ca245c6c70915371e7cb85e71dc1354e6a98b649817108463d417982f2302a16ec04500960b726c4c4cb09922cfa6b3d07d0d3d359691286ea9ab74d2c5b24d578be619f430347258dc21c92378c6cd0de1354e4fb83691535201e1ae867d100d09be12b826e9a9b30fc7d64d3ba04a14a2696c68d07c6443207ac1df01ea077249dc6cf128a1bba3d1c14523bd0d1e49d83470f4534ae1ad87a29a432b6c1af8a8899ff0d6c1b28a9699f31bec15186c922f9281e3418a0699e74fdc4814ced854a450266dd3a1187e16d265fc6e104420d7485490549243199c10393d30c3e2484302460d87a6)) (q (ReplayFast.packedGroup 6 0x3b1a4d0ce7f1ef20b947b0499f804a0fba413c8270ead260e2f58e4292db1bcc4b5c69d12e1232e12188ca92af222c471832d17b524ce58889b7065a29ba486c0e309d6041247fd2e31e9a152c29f482f865e4cdc41787ec91b71354522906486831c9c9958a9126564814a22834f06824fe42c68a3b15aa2c8c64b8b269127224c9958b7291272c94449872716e923461a09204912727f437a836f15422b9c5b9920511660c9c3478b7085ef04c497b82f6841f0ab4107474f93f2224c3a748cb8482236a43fc165258520f636782fd22861bb42a688d28e9f0d1c3a789f8904f1084644948a8ff71a2425347b583920e6a3d1c6891bfd1e0e1e980688f032d045d28b9f15622e1c5038afa895719bc255476d97ba517c013474f93b20d5c4f547419f723e942748e228e4333fc690420f841e0b5a38fc33b14051c2e103800c8d8332ec2af460d8dba183235ec6cf0dde0b1c31b43a5871a0e4c18e426191123fec12983a4800b001413046bb800a30a235ac0051bd11abe00287a2896b001425a46ad800a1ab234bc0050f010a0e00282828d2300146b54673800a2922331c0050d2d178600285e0840300141004281800a0a0232ec0051d01196e00291de8ca70014675408d800a0232325c00518cd18de0028d0c8bfb00144ab45fb800a408a2fcc005104d13fe00284fe8bdf001486e45a7800a4c422b5c00513a903ee00280fa8937001424d42d3800a0b4a2a3c00525dd137e002921481ef001407b44d7800a1a42230c00508c112e600291e488d3001423440f1800a03c2255c005205511ee002866288d70014360445d968e4ee459d44518cda482a20ac39f07b10f6e32886590d3d0f0600f8025087e21821ded373286505d690d8174876735cc720844b1c7d07de0fb933e874f1acc37743a5882a3fea1cccc5909450e2e2b5908a85b31b1c561428b9bf2151a0c4c45d031103e62bd80f88137164404d42738b92135a007c54b001d023e04783a483f309cc0fc40f381e60e9a115c64f0f05084ea248e4a8313140423541738b4220f20a7c02f133d050625c863682471c0c3da40f98d8a114204dc2af078102261ff83da80d3169c67d403b8d9a32aa009c3ff19a5003e7278c6a801b1b14034400b8dba0e2a003c0df083a3022002c0070076003400283b10cb6192ca21808908f603e40bd909f1caa022400780f90016045c93e803b1b1a001c32594431a2a2fe4660826d1115002e003800d01f205ec84f865b0076018400283b10136004c0338089252211fc325847b2886011c005804b008a1ad44b187d318fa30743aa917881f3196c01d80050762004c003806100ce0034044929105ba003c0da81aa8113026c006800f000e192ca21803b008e019c0c7817d15da427c66789630a3234546328c4310220adc15f8d8d1981004e00780070c96510c01d800d000a0ec4756801301f205ec84f808909c2395401d804b1846001c02280051a8630746a58bf9073e1d3a044c007213e026c01d804b008a019c0068005199e258c04440f9800e026c01d8067001a1aec57681ab199e06d4a424013800e00141d88ead013600ec030804b00260114033800d031e05f40568aed213e2ccc667808998fa350c60e8d4b0a32349a007c09b012e001c01d806701120032003c00d0076064c35e864b0d5e003c38581230cba003c35e800d03020c8c0cb80f9013600ec0c98063008e019403386530d760e64198828b000e16446678519290a07041838347056e30d44088c56800f00341cc809b0076011c00580450cb64ae423f82dd0382239c1a3826917da001c60840f98c961abc007870b001e1af4006803b032603e4091d03105b21fea07ccc83013700ec006800507621aec32586af0dde2c1c04d944302463aac2558195031e07b407c412390fe012c023890d139e260a04dc6af0dd61a7404d40f98d7a00ec03285fd0426018c80e409b8cba00340c086bd03320c8c32586af0e16065c35d800507622c1c37786530cb6301c1cc8597066215dc14581c1068e34a42f28d248077003404d86af007605442b7409b807600344c98be0811306445768cce80771abc377800d0d5e036c0a788ec801f0664006c00d001e1af432585fd0d5e1c2c376869d0076022481882d7177a301c04d8117139e08aa04dc00f0bfa003435e808905ae2ef435786ed0d3a301c818803b0c961c2c0a0865b0a06061c74490650b2d0226357800d0dda1a7401d8141002a02249a485030ce50226937800d0076003c325926b0d5e1c2c45c403b8d5e0034376869d02821084007864b0e16022401d809b029a407c28b8c4d1302048a04dc00507623ab432586af0e162bb44d040898d7a40c416b814d218d00ee357800d0dda1a74007864b0e16050400283b10cb600ec90b8477119603e40a380a3031638a201dd26f0d5e0034376869d001e192c38581410d761af42f785f90bfa17ec01d85510a9a05340a38597013649ac6268169271638a42cc80a10112137c091898114b2075c1aa836d051619fc4d9896d14a24f8c51b4123a976323201dd26f0d5e0034376869d02821084007864b0e16234c773901f0a2e08e405f84df293e51bc92f8c230076140c2a981730b2d00ee04d926b09c231344c08c8d1862338c65781230476361a006c00f0282001401883b10c961abc0a986e9049e) (ReplayFast.packedGroup 6 0x24c20bfc04b0ec50196576892280c751140c6920480330a7c00ac015069e0db42a185e90bb60eb400c86b1002e4fe403288d9211e12340bf86ff0dd6135c12a93f90d160d6c4a7894921da199440c8d571139006600b85430bb617a403288d9003248d489d80630d9a1bac8af944f244905fe0bf893880cb1a1c0bf868b002e01840258049008e019c261859106623b144c78064875b005c030806727f20eb42618591127a160c2d885db0bd2150c025804712722b9c4c743ada7f218fc49e434f802a0d3c9fc83ad12b5109600b806100ce514426143ada7f221fc49e434f802a005c030806727f20db449b8939069e515c261436da7f2256a1add3f912250d3e3458017095a437c4a7848911b2248a186c6651521005600b806100960114033830d069e0054261944506b616a46688599125a252449e8a2b12250d6e00b944500c2019c261847f009601244978915171618744a583b51f823d6c305869d1f8d00561a7830d1012256c40480170dfe1a2c343908f096e005423480ab04aa248c1ad85b912790d6e45286f9085a253c4968949111619ec8299392802b423c37a928f194207041ad8015039a069200ac6ff002a4f8436786ef05a616fc1d6435b80c6019c2df8552869f006403383c8861b0c34497895b0b1a202449f89150cd640044a586d3111a199445e80f8861b005c256868b061a0d6c1a7884f1246253c4968ca912710d3e2aa836c861b005c031806100ce202436584c321364a841a78e8906190d6e025804506b616a41b6c8d90b2d0d6e00b806100ce130c2c5893c861b4cac8aa922522c501964628899044224d200bc01706da0184025804500ca2254212835b061a248c48288a907321a24a05861f0cc20a74307889d11c6325419f903511710c3602580450cd61bd444b8399061a502c30f8599087616ea44bc9251232242a212c8952656248c44e830d11b20a54489888b0cd2095c21285c112b51096022804b281610ec49e86f9084a0da43b19073129d22560228047119219ac44b401786da005c4518895120922a60258763129d228e3358045008e225e9029443033206340eb48958dea23aa00bc36d112a4cac464932b113a225c0258017044251c44a74897809601240228952912b0d6c995889d11920d8c251436186ce128a1adc8950dea228c1ad889706d223021adc8a306c223441ad48a3914624241ae88ce912b2274482835d11910d6e44b88a306b62252452c5f10be6250a251cb0711c50db6251836d114a4cac4ad804b0ec64cac4a782951116227412b85a506aa1b5c4328221119122961b6888311d62412331d32b11050db6331836d110622949ca88e2914b1a1c1b688831192012c3b1894f06aa183e36f806100ca227414e825b0cde1a7c30f860e8cc70db41b7804b0ec6220c471866317b5220e030806520020a72251c355094622944858925123a248c33586d311a2400446f88a911aa220c30f824c9217012c3b1891f0abe21cc838892327f25114485891691e7095c6ab48a589460114025894d061a0e6430f940b087616eca2b830d008a012ca05843b11b2073472b80630382006403383c7129a1d8c030806511d6241414a8389160e358c4ab81a3035203cc76985032276435455888a491d71c9c4ad45bb91b2018c03393f90da64cac36588eb0e4e23cc2dd855321f61bba251c04b008a166425189199246166484789191249242e2ca858d121620d448d4b07808a011c0f6836b02c6075a0bfc4cd02fd254e6e48f5109063d4a30ec04b009224944a9868d0c392bb61e9894e9233167c2d1891b28222462558cd1d11710a4e2ce8292914f1b7c4534a5f83524fb40d649c7a1da1be4214825727bd219e7cd81bd0392068a356c6cf181e11aa194c329102119d6364905a8cc722e419489048c73219c31c83290cc621fc558466390ce18e419488b91302297c3318f2702ca19d452886ad14ce444c53a46ad8b66423c558466390ce18e419493ab156118e633189051302059431c85b30b6e2d3c7938675165a1ab45a3911316b91ab62c38981120a05942db86750ada0a4453f901f082e271a31cc16528122bfc5618165265a2cb44c08905000a3c9c7478b470b4a19fc33184ad19462a6c36d871d10ee1fbc31c8b5c800b19bc38080050d59198e57f898110ce1c04576866f1562198c002832904ba241457dc43b02ca16dc4304aed90ce2bb44338cbd1302219c8988afb1e4e2c1c56185a513ee2c942d983711f652c965618f27169e4fcc43b940316b92c1e2578afb90ce2cb4576c32915612b0e5618a7c95cf05ec5f3486798c22bfc58f46758b1610d433a91310d2a219a43fc5870b7221fa561cb1f06522d92558ca470e4e29f253cc6cd0a0604546b2915e946f28dc52389c9145a299c52c868314f12a8672e91c30dd52a46264842922211af604b86bc939f03b44e7812884db09b46274a879912518a27ec4fd0e951d663ac9178949347347df44fb89f611aa503c0970aa527f60a994e30aa527e617289d9825e45ea4eac08318b5273e29682d2883f107c12349c38922193247ececd1b06112c76843c3878611c247cc33f11f2058c8ee41678566059c87f48f981560cfc12f918c91e72454497893f1252252a475c8fd11f223cc49488ea9367035c743460f8cfa088430749a1934217ac76b8e4705ca))) (q (q (ReplayFast.packedGroup 6 0x164165810f05a21e1c3a5844c85a317dc2f882b705a20c6a226cbd70326063c6898be90106027495e8445089a33f468484ff17e60b4a24dc18f17d10cce0bd8c7286370834656429389ce46c20bac17102e902be07f8026807300a414984b7058615ec3368809007223e4057831b273e0ec42648c6f14fa0ccc276854517850cce40186551fd6271218dc029052600e405788f9086212dc054831b08da467c2da940b037e0754199833506190cce0b181a700d605c49a4431b805202a4149803911f219b425b9097032e126c199803900520a4c25b84310cda51b405787030b4e058c35986bf05660c6c0ba858f093a129c0eb449b807200a414980af0e06169c0b1849b0d660c6c0ed84a79dca196a24dc293005200e447c8333a72e0c3625b86890cda359a057c7030b4e098c1328163096e1a2433685bd03ca16d43b6919f0566049c84b80af274100e6014880900720c34014880914fa00a44048b1f00520a4c4048039052a126a01cc029052620245618431066616f442880390c6209449e9433380520b0c4048ac314fa2c7c26485f114422f0c65e833319f1126e4e28259124100e625b8689086219b425385b5051a126c8cf8039212e51b40cb85d0852700a44048b9d085a0b0c2bd84c9005217c437c829310322074855855b138a199c6668a208ab729f447c8b1f052a2d949518a20861b0a54628402985860c34014855b0d8e15fc3db455ba0022e12161c55b176100a6014830d0c8a20cc4ce8af1065a0964862832d0546081c30f86c70f2e1ea416182ed208e2e12419c645110a0c34363883910651e6e04b86ea8c8b19143cd4839840e03e633280f8906715f44d487b78f6e174c515479b91a22e12322c64511a22ec2322c64511a22712322c665061a081c07c402980522ec4014855b91a240044424029805220e41868b850af61324800899d0c0a20ac41988130f36156c32290c5065e4cac5974839861a166c5ba85cf170a40044ce82070bae400433592051a0a38e404b920f1d6900a6264830d0d8e10a42bf892905f61734014430d94c220e45298c6f0afe440c2e9830c9073173c5308a2b14a516fe12c88388b7307840ed80cf017905ce84785990d0e16fc2dc945716120dd45468b1115ea132c370817321da217c41f8911102e1b3456f90b1223905ce57a8b09151a2bbc483817315bd13e628884f90a1d22962a28ad6913b12f43454897910601e4351485f95ea2c4458b87e71601213608b8a78859b0b3442b483f8c3e18ac42f8ade86eb27a41ba89eb26561c9c4ed437586ea515c4ef437595fe279441f89e113ce1f9c4ee908f2726205c858859d0b7e241c4f1837515bd20fe9fc89e884bb0974894468d8d1a51623dbca2b0b9e0c3207dc0f101f6068a39bcc1306911b7e0b1825f02450dbe2c693c286830d04597433da1620cf219cc33916464cac5b6435d82ca222a19cc89716d62a7c4fd889d0d0e22945b38339288e224a19cc6df06ba08843ed8683107e2b9439b87b7100e21344ca8a4b06de0ce2452d4571139228e19d850a913b1c9c5b748998ec618ac36787090dda14bc4de900b060230f244bc8b316d91e065d3932b16821e043938ba88f03515c427932b1166423c37a89270f01225614d85aa9123051c30546ad81e24e42005c00b0d5900160058004911b002c57d488b8016236a41ec00b10791db6005876c8783002c1e04175801605d2003c00b000d220e005893a9103002c67a462f801618ba318c00b0c6121fe0058e5882f3002c0bc4861801631b2429c00b17f50e2e005838a8ea3002c9ee437f80160dfa351c00b11d91a2e005894480d7002c035445b8016116a219c00b086510e600584388cc7002c80f4239801608e231fc00b1e2d18760058bb88247002c091460f8016230a305c00b14fd035600580d48b77002c4c945b1801622022b7c00b0add16be00588d68a37002c28d45ab8016234a2d4c00b1489145e0058c408a17002c61d44dd801630e226cc00b1841135e00588908947002c60f448d8016306a244c00b09b911a60058c14884b002c60743ad801630220b4c00b02d10db6005850a86c3002c601435b8016300216ec00b20dd0a7e0058bfe83cb002c26c409b8016026a0bfc00b17f901f60058bf080cf002c429406580162faa030c00b0a2d012e00590c88093002c5ec404780162182013c00b004d0116005807c8033002c5c44017802e17a43a84017930639ea00ac68708f5002e0228015002e0a7c005801700324cac49e400b803207b400a80470db2005c995817f008a1c4c265894f009223642e18923268e0d540054049809200649958015122643a440d88790c762272024c0192656128a00bc017087616dc16e4017808e0064995801702fe0114030804b00ce130c212858b1d1224b403285451f92178c0f68ef8808f00649958939008b07940228019002a005c331893d02fe24dc2cf894f125a258c36b84c9008e165c25b89230b560d8444e40478096011c29f80491f963a147b1860b1fae1ba47be82e5119107962d78045803207b4331801706b612dc02281570b32006400a892302ca058c49e88e3085a22741b086a303c90d6e00b806100ce16f42614045802a011402381d70b7a16cc1aa8663124624f41a489371036258c9dc892c869f164489b40199106006214fc5a30b3e) (ReplayFast.packedGroup 6 0x32e2fa85f1007a017468c8407077205340048c530be608fc0668d09083a037c3058dbd049233246568f350c4a211c3c9405d829a032c02e412d830e31ca065c5f10bea00f406580cd077103de68480cd889611245f4819d1a25032e0a6840300bb0db468440598012314c2fb85f3029a146c1238ce127fa332201ec03d080e3464201869d1a1100f601e8c8b0faa1d9c0048c5300b2343c0968c2f029a01740658139019a34246648c73000e27e4670405d8012314c01f80510f9a00c402e823300b2343c0968c2f029a1f5c3058d0901ee303464d84211a322edc11e81c881ef0164687812d185e05343ec874b0faa1f84018813b1a0603dc06b852117d104ee2fa85f3046d04b601887cd007a322c02c8d0f0fae1dec3ea87670fc20024629803f00a217dc2fa85f301c61ca409d805d025a30340408be901ae08946708007075a34242098d03046f120c1eb4225847608dc0e4ccad0482332209dc03d19161f343b287dd0f160024629805100aa031c0658be91a12001c081890d19c20adc689820d08ce1c44656412d8012314c42a851924f61d9401f805100ba04b467b81c918e6088c959904d056e0bc4270837313fa3382096c0d10012314c93d80e304ee0b9c6708cc9172e090468c823d1959016601e8c8b0f9a1d940048c5300b230bc07184e92519042e28f8fc2819b031c0c18be880b300c43ea803d19160164639803d1916061c037c5dd1a2501663b3800918a600fc2fb85f51f7e03a41ea851f0e52345c681807f010a020c6068be9093a033405e403d8faa00c402c806f1a1e13a401e8c2e80df036c0378d0902a21f743c880ed0faa1f84018800918a603dc68192c9005e345a07bc7cd0fba0024629803f00a217cc2f88413187a08cc02e80c5181a39e42548d1880df05443ee879101da016427087d50fc2207c0048c530be617c406e841d008a333c11985190c4a3f0c68c8d031102091c03740ed8012314c2f984050806101c1fd8d0f1a123464681815101ba107c440806fa58e016e6648ce11e6a32b202cc7cd0eca00246298059236230ba02cc7d5006200f60048c53007e17dc2fa818f02f62fa4639808301d21ca2017c00918a600fc2fb85f5036a06fc6398c0d01d201ba004c0f70216345c0048c2f01da00bc68191af1a1e17140c98d12805f03dc0048c2f036e303414285190216345c0d78c73005e33f42fa83fb00b2030424d400981ee06bc6398143005e33f401885f70bea03940db8c0d007a0214394872b0faa1d4c1658d0f00b613840048ccf027e104c68492f11a0500260178cfd0bea00c407b81af18e603940db8c0d007a17dc04287290faa0b2c68780090fd617cc28c85331f86340a085c1bb01ef00bc67e80310bee17d4645810b185e03dc68b81d103a6071c6068cf718e600f4061808501ca1cbc394872b0ef21d4c82683592511042e645802f19fa2f5c2fa85f30be203b4142851901ee345c29881d103a6071c29a85371a1e303467b8c731a0610140618085082a1f8c3e987d70eaa0eec95684e11992411416988ca81ef175c645406f810a1ca2017c5f70be600bc20b80df01ee33840378c8b0286305c1b68dbd04663464664810b1a1e0c6c420878d044a0b840dc8cf68217305c1248cad025a0a140dc8ccf185e33dc270837b021501be01780f719c204ec1428c2f0bd2343c448852b04660924639806f195904ee017812d0bd2343a096c14711220db411982491a3204b465640f7849e129a017c2891916342401785e71a1d00be1448c8b048633846848bd7028e10640178d1904a239e416e8c0d01ae2fa409d80f7025104ee2fa85190a6214cc68b8d031af611f496c402f828e032c02885f70bea08fc205802f195a09240228c9b01ae30345f4803d0056475c040813b0e520384094402f847e00bc09d852b050a31cc617806f80de0832144c24319c217cc2f882d11a1e10642dd807d027a34646438249199232b40968285037206dc6178cf7181a0af414491b4825b00bc2f985f1025a04ec25487e885a3036c0a1824319c234240288409081e36f40228cc90466094412480411a3232b418d802f108e017406282d0881f17d420d840f1a32340c18d88410fc24c9c0dd8d16848734242fa85f3028a093c12187b91a82106468184ed191606bc6398ce505a113b62768d0e8487342406d80d11916303427f82431a1d13fe0a28bd70bea17cc2ea8d17038e14c4639812919ca008c68191e1163513b62f38d08894f105c06f87b885971014165420d8bee17c415e820c889b1774645431b8be617c411f840d0c490b2e2fa85f109d20eea121cd0901b6179c645413f883a154a09ec24300f904ee2998d0300860144096840125d904e60658d090486182a097c5eb1a1104b62fa85f30a3214cc681840107b1016e0a385f50be20eec6b484071a12346406e85aa80a30144645812f18a604d461780ed0276338409e8d0f00b604ac5eb85f50be617c414289cf235e146427085051a064a9467e405180a206bc629812d02f630ba028c05300b617d4639805119c204fc09b81311a1e30bc62981bb050a345c0db85190a6630346818059890e1d62028cc73059630bc0968c530272343c0728051009e17dc2fa805910821ca404282d1836e303202cc6e91a32016c02c85f30be21892165c12b059607b487d42cb80a6)) (q (ReplayFast.packedGroup 6 0x1bcc2d580f7024a403a07bc1ed01da0a6c14c86310de61a642d58693051a16f42f78e5081db0a6c14c86310de61a740f6875705360a6431886f30b56403407681d31c1903b614c829b0c621bcc14693070c660e9c14a85bd07e20ea4070c01f004a1aec9cb826681ab2f4c01c8bcc819b19b423940cb92ea2a341968a2c81930db430586f281130e9c35985bb0dd90176625805c80e7346c4c6406f8b3e519202ecf55189639b41728f6a80b70b8c17b40598c022b72028c1a5059e06a201ec547239d00be20b83c4805b092403e402b883a333a004c5f50bee00246298059185e038c015803f00a2343c01684f50ed21cac01e8cfd005e17cc02d847f0112340c1d18493181a01bc0428be918e611946e3818b1569016e2fa85f70012314c02c8c2f01c600ac01f872b0eba0144687803d19fa00bc20b8cd717d20a4c0408d13181a118c989405180b200bc02880c900ba303402d803d19fa3c743d740518192017460680731a06016c5f4803d19fa00bc0048c5300a24ae40d8846318e606fc68989d51a2d0326017805d181a01cc681800918a6016461785f50be611fc24b8d170a460f743f5877110a901762fa85f70012314c02c8c2f01c600ac01f805b17d2020439587690ea61ca40398d03005e014402e885524f633141e888ad043e33241208cad047604e202ec00918a6016461780e3005600fc02d805d17d101ce02d8be90012314c02c8c2f01c600ac01e8cfd007e17dc2fa83a300de4b2c28c8073181a02048674073819200f467e83a300b62fa401792b51a2e01bc96585192632344c0699333088a01ca064c05b17d200bc01e8cfd00de2f5c05f80c12666303422b925d09bd01ce02c8c2f0012314c42a87690b96301464592db036231ca037c00918a6016461780e3005600bc01f847f0926303402ec0c10102032a02dc00918a6016461780e3007a33f4017841700a2119406c805d09c2335c23f93290142041402d875b1a321f8403785f50be610041eb406f82b2340a02ec02f007a01cc67e405b805e00f467e901104d2036402c8c2f0012314c5eb8279195a016c3c4876102060af467081530b5d016e02c8c2f0bee17c47bb91e319922e5c6704059807a33f4017841700b2141402d8a5d17d1016e01e8cfd00b214140a6802f082e002462980510be2017400380df06da182c6de824900b6338468c8cc9195a1e3c3c8840105ca1e143b78d03252a4cd415b851902320384090405d80ba1e3402dc059029a00f467e802f082e002462985f3000e037c3058dbd0492016a02ec05d00b200ac0048c53007e01442f985f110821cc40638c8b0b76189468c405d80b2053401782330c150166017803d19fa00246298d0f005a01645f4806f1a264a2c68183ff00ba064c3f58c8b0ee23efc096405980b200b4017803d19fa00246298dc7031e060c6818c8b18e60ffc524805c80df17740378c8a80b300f467e85091a26113402c8be900df0ccc016802b0012314c01f85f70bea03a4041872b0ed213d202cc03d19fa142468985dd031e322a016c519005e00f467e8009019a314a015c02f007a33f4016802b185e2fa40c78c8b00b2343c064850900dd033628e851f1a2e270c68140c9807a33f4017802b17d201ce232939a80b3036420b814d0a0a29ec022402f805e04bc645402f807a33f40768d0f083234240048c53007e01442fb85f502a203dc63980e9005e2fa401580c901061cac394875b0e8e01cc60680cf008a08cc02c873b185e0ff496d91ad1a62340a039c00918a603a406640598bea17dc0048c5301ee31cc074802f17d200ac01f80830e561e3c68480c9007a33f40768d0f0832014403982330e7601642058d18805f00bc0c78c2e805f065c689800918a603dc63980e91a12014401680d509c204143ad802f0215035601e8cfd01da343c9cc803d19fa03b468781971a26106406a80f70be611bc08f8ccf1f7a14bc387861b0b09047e684810b8b8e345a07bc1811a12177c68940ed8bca3422066c0c5007a33f40048c53007e01442fb85f50e56032c3b4847f0906047c68185190c99032e2fb85f521e101762fa85f30a3e0f6201ec5f50be200f402e8d0f080a0b2c1dc8c2f01ee017468785f10bea00f420283bb09ca344c1658c2f0012314c2f9818718e603a406680cb1a05033694e91cd0215032e065803d00ba343c2fa85f1080a0ee422284112629032e01e805d1a1e0b2c61785f50be210141dc844507761394689819319160024629818718e603a42f9847f0112340c3828491181a345c28e918280bb00f42fa85f100ba30bc0658d09083a0334645815101ba03b41dc83bb088a138427585531a2648140c083b681db032c684841d019a322c0a880dd008a08cc02e8c2f080e0fec0768d191a061e3c44092c70f0a33841068cac819b032c68480cd0273001c67040cd80ba30bc01e800918a617d42f880cd1a2613ac1dd88b5235234cc2038d0305ca146468c86131991033609c8be9018e032c684805d185e00c4066413980ba30bc0658d09083a00c423388ab02720336066840702750336066823f02771a7468c41398d122f5c0618c0d0d36123c25a40cd8012314c01f83851c29032e02e8c2f007a17d42f884031ad20ee4275844b1a262fa40cb85eb1915017601e85f50be2017468c84070772032c670800701ed) (ReplayFast.packedGroup 6 0x75c07b85b70aca4a6492e86bb0432060e07080c79b86057c708906103061dfc84280c71b3d060e7658ebd1bda27d462a8e3c82bf3bb47da41578276016c1c481ed26560cd40a3862301c332c4294403b80f2053c14d829900360a54146805d00761bcc1d383c7256e03820a7c13b00ae067c02d413b868a0a6400d829512e604ec3798113112904ee14c801b052a25cc367814d112a1bb209cc6cf112d04be19f86de825b1acc0ff40c38df62172058c0b1018502b615780ac8243009434640f582ce28e2065c5bd07cd030e91f8436816718c45c640ad8b2210e203fc6570455016e00d81ed07360dac02b829b053203b414a932b00b6074c0ea807f0b6e02342cb805d0de616ac08a8154811b0a34483866d096e169c2188cf1281626fc1f9407f80b6015c07685c30b160a6c00d807f2846243a03fc01b03da0e6c02d81d306d60d540768295265601fc86a808d202a02b455e8ad312ea2a346ed8a2c815b02b42f58f671e920b9473240ad9d9238ec1728eba80ff015c0f6801b01da016c2e185870aca0e6c0e681d503a616641b583550af20a3414a932b18a2032c36d807f0de60ad400b861f0d760b9412a886506ea27244b0937f143501fe0f6839b06d60a5499580cb06aa150c04690151fda282c6a2887710ea21cc43c87ef10023fbc39a807f0bda23a482e80ad0d92114c8f784f1135d02b65288a7514b2444c533407f9b6a0a5414d932b03da0dcc2f58db91c62030c0f3877917de01fc030889507f2106482e8f071b1501fe0a681a3015a1c4403f8deb016629449b78a74811b1e74045c763193e40fa02dc01b03da0e6c1b5805705360a64076932b01ea017402d808b18c604842cb81650119048614a932b0196314414d829900ba0d5402b81ed003603b41b98907202a162c5c889330692202c55d89a11416046c7fc834b147d022e076801b03da0a6c14c8057052a03d402d805d07360dac1aa828d26561a74305841d0d361a544558891284604ac11585ef08f6241c10c846303b243d40ab8db50b162e440908ee11f3e3e3c794808b029d016e14d829900ba07b41cd932b0d123b4ca458045029a016c34e84b718f6047e8c8859680b74cac769836b052a1fec433805b01dd03d64878756811b0a3414d808d0de631ec2bb94231911023614a829b03da1a4c34c85ef011a12540d140ef920e336a02dc689051a0a5414d805b0f3a03bc23080a327a616d458a826681df1a2414a82830879015e0f6829b0532006c0768295265603bc02e805707360d5408f8a5f00b61e7407a8c33034e055c3da836b280e07346fc8b91024231fc2f18ee082433144499855d141503d614d829900ba0a540a6934901ea34e208fc01b00ae0a6c14c80ef00ba0a3414a86cf12e6053444a8c7b0cb903f607e85e30bbe3b6a07ecedf0bd63e5202bc0ef003603b414a829b00ae03f40a380f51a7204a207ec29b052a015c00d81ed07123c4414c80ef00ba03f47cd81d681fb047c63880fc823f0b7c07e810b8cda0d1419a828d0d124f4c10088fb097103f691f81d681eb19b414c80610192038e20c935302ed01762a785510089016e81f9015003a241c056405780ae0e2407781ed003603b49958373034a14ac07a80790aa2017412090150c12241c31583cd021635640d2811f00b603f485c8ed517ea3524722405b9b4235e46c98d9b01c60af402d40fd9b7e42640908f7f01fa3cf2090c77d0fca189c2038f7101fa3cca08fcde51bee35bc7018e251c5e00fc063814e80bb03bc02b801b03da03b40d2852b068a0cd41c4829526560dcc08f805d20ba32447b58ee91e5636844638e20823f03bc076805703da06942958389023e4d949db81650b85047e07780f50aa2015c0f681a52656042e0b28cd881ef15449cc40f581da03bc02b81ed034a14ac1a2833507120c9c14d829900364cac0308895019230f42a78419038a31ec6448763202a03d43e58cd881eb017407a8c910c59015e1c4832701de07b414d8299003603b49958373050a05343408061112a032461e83f90a9e31ec6448763030a066c9478575202a33646e1805d066a0d1402b80f5954e27445118a81157623d42d1889280af01744a08e090bd636ac02b8ea681df07b44b6801b853600643198d0701ea0a6c00c8305071a0e4c076829503da03bc08580f71d9e02b47cd801b0252075a07bc63307b6322414685a70cda48fc07b86e70832196c239818b03ad03de08f806a81df006431983db19120c1417e828d265604642a380230042006c077903f0f3a04842d380bd01ed048603585970796011c21185b707ed042e1c981ed035a0a6c00c863301ea0f6c644839301da0a3499581ed0216169c33684770832047e17a87568217165c0b281a281eb0a6c00c8633060a0e341c980ed051a0a6414a932b03da182c25d869b0d2a116c2f786731a0e03dc08580f481ef01ac0c3828503ad03b61468299052a0a6c99581ed107a18c4076839300320c1431986a32602222407b869b0d2a116c20886732012251c822810b83463abc0d640f785360a6431880ed060a1a8c359801907ca40543199301071a0e4c14a883d06064cac0f683db063a080c07b87170c46435462880cb06160da41ba40f78a720f7c0af8161004d03b614c829b0c6207b4379869d01da03dc1cd818d12e103de14c829b0c62)))) (q (q (q (ReplayFast.packedGroup 6 0x4eac0638061131503ae01b80e70d964284800932b288a16344c58b270f02317c59a40e7a6562b445a9403780c61b2c02990a120024cac073895f16862ca412c85810cd2515c59b89f30b3a3f9c40c881d1aae42ac01b8b5a81cf018c15186fb0d96014c8509001265617c40738b2101d609641968667040e00d443e83550cee212a075c98513121f9c4c340e780c61b2c02990a120024cac66880c70b320d5401a8985058e2622031c6cb00a64284800932b047a018c4af898513121f9c3619483130d021e15781fa80c71b2c850932b01d64cac4688add10722b5a029c053265607d40318b590b1a4e94a08836f02ca2cbc5a88b3d281228bc5a44063a7f2021c073830900a60adc9958d0500c60874320408783ea4cac0438ad11695021e07381f505461bec99586d90b4651142ca858d06821e04263854522b6021a0fad3f903ea039c15194450b2a0af41219001265626144c4859f058d0af6a22859526562ca42cf808684871b1c2f880e704b2481419394450b2a018c68281f50612014c15b932b0c8208746c483410452090c549421da40a19ac365932b012e38e470786ea83eb0adc99594450b260af2073d32b01ce234457140e781ce08f42cf81f520024cac1624053a0024cac029821d058b23444bc421d80a6087411ed32b11a22b4456d421d8b32039c0fac20703ea234499593f915ad07d6365932b163a4284075c8d115a9039e99588d115b9014e404859920024cac029895f130a51149fc858d13120b1c4c5405385460b7c2cc932b00a62ca4043d32b288a22cc9fc858d16b62d0c5a985f30dae295c40b883480a70cb412c82df0b324cac07382c106321b5c33c82070cce1b1c2f8832d04b20a8c37b886f1052401c42587430abe18449988311074203ac2ac808702ba1dd43dd872d03ea087486287970fbe1ea430287ed058a188409b80530f79039e16f932b01ce22cc59540e7840e1b1c2f8832d04b20a8c37b823d05a20d9438d82cf0f561d143f682c501ce04dc86287970fbe18148a6823f020a46f417c42d1865a096416891ee847b199c2f8832d04b21bdc17091ef0f8e19543cc823d10590b8633385f1065a096415186f706ca0c64425842b08520b8412682a3065a0964803831101ca05743ba87bb143a08fc09b82f885c3081c33386c7058a31743d5844717bd0b7e99582b705bb2d7c9fc8b49057a2d64a08836f16a22cf48898809165d0b6630c861685a31f1c167c799218900de01b91ee8597190c3e28b38858f1b2c36142bd80722d7a157d20f23ea31ea14dd32307990a2614483951de6139c6f74299a002257a14ac6dd0f050a4e0c881990a210a261ca84e509d637d2143c05d113d0a0e08b913b0066143a13cc1a7035241149d8405581562c3a029c05300aa0dec17c4277869a0d1414e42018d9e0b1c2354185830a0802131cfd30bca3f4212ac95f007226e2123c4c70019090e2f883b50852199412c84c90df6089c10382d910562c7438c884a847b3fac2238ddc847702ec43f42379626167457b4225846e2ae4112884f15990896112932b159508de56588b315921b742f994450cd64fe4369858d0b2a23445598a2915822a8c54586c905464412112c727153108362a78e5a808f083400d82250556077490380d90e06058c19191dd0ca2198413293e507b6035c0fc82d70d2e011c0d4422b9fa217ac78442258d9e0aac0b1829e843f035c0d44047808e03ca106c2ab2062406c10681f907490836155901b02c626cc0d14201830e01aa06cc0d90602044c50141ff953a2d2c2cf8b5082af055c2d18a0e81b3036436780df0d4507be2e189270de90746330826504c6187206cc41d0556058c0f781d101b207ac0d141ef829a045c251855283bb093c30a41d18d1640c20e4c14d00d506c6263885707a615143fa419b890a12046ea418d9d0a3d8c1728f7c8317058c0d441839c5a0aec7be40e38cda038a0b4c66d08ed057ea558b84802b1bfc00a41579432166c509402980522e020a7c66f050d04ee2f886c705421e8208fc5f10be62df2045c08b2029042e34f866f11cd03de63d857681df0d9436040eda00e311a023c563008d03266bb8da90a3e369a063c5c10e4502367478727171501861aa803480b70ebc013405780ae3ecc2e78fae80af17942e98fb8803f136c1d7401ba89e018400f866d0276015c07681ed00360a54146805b071206840c6819f0b16031c37988950d26055404685c30bde0772046c0ef03a20232063c29503da007c09d805b0712015c0c6858b0b220684076829b018e10c408593a0818f170c69e406182760cd402d401f80ae0a6c14c801b2656007c34e80c918f61bcc2b6805d023d007e0a7813b00ae07b414d829900360a549958373003e018444a83f918f6322437983db1e1e017461e84190b2e1d8c11782190076080c0b4857701ee0cd41c481a101c245dc0af9061018e07446af8dcb02ae3d642f58e0082af1dfc5e08628818f45dc6ac80c681ef04ec02d403b8d661bb200fc1ed05360a6400d932b00ae00ec2cb812b00f2053c09d80ed052a0dcc02d8165066a0e240d080f70d3208641e68c7b0de645dc8c8814703ae02f400f801d07de410c0c140f780ae07b414c801b265600ec09d805b03420e2419a859702ca04ac0a780ed052a0a341b9920b045e13bc0ab81ef03b6) (ReplayFast.packedGroup 6 0x7de00e802103ed02361da8628805300a404640d5805203520b9c02902e511f60148ac288df00a431c4465805228da22ec02908b9115e0148d5288ab00a46ad4453805232f2070c02901c111360148a0a889300a44cd444780522e2a220c02913010e5e0148396887b00a47294439805237620afc02902bd10de0148ee2885700a46e6442380523922079c02901e5107e01494be866f00a419b441b80524fba20ac02919b1103e014916e881700a485e440980524302203c029204d100e0148c84880300a445b43fd80522d721fbc02912b10fce0148bd287e300a44aa43ef805226421f3c02916590f960148ace87bf00a454d43dd80522b121ecc02915790f5e0148a1687ab00a450f43d1805227da1e6c02914210f2e0148b8e878b00a452c43bb80522c221dcc02916210ede0148bb4875f00a45e543a580522ec21d0c02916c10e6e01489d6872b00a4557438d80522b4a1c5c02915c10e260148b9a86f700a459d436f805228121b5c02914410d960148bbe86bf00a45e1435980522d3a1a9c029163d0d160148bd4868300a45b2433d80522e7219cc02917090cce01489c4865b00a45c9432b80522f3218ec02916ad0c6e0148352863300a45164311805229f2186c02914dd0c160148a46860700a42cb42f980522da217bc02914010bd60148b7885cf00a455242e380522942170c02915dd0b7e0148b8285a300a44db42cb805226ba163c02913810b160148bc6858700a45cc42bd80522dfa151c02917750a6e0148bce853300a45a3428f80522e8a135c90129c6130a133c8a515b1095612a82671f46139c70c426789d213947104255851e3eda032c06528ee0e2c192843f08820acc013424d8cc6099a10ec029204e2f0a0e4c1490391047e01489b706562d5a07cc02912e903b60f2858f004e10949f540878052269c5a340378cda1a2401b40538052288456987db17a900e601488ee806f0504186403593161c9c4dc4029806a213c014900100722b444d580350cd61b444d1880912be1efc4494035805240049958035006e014a01ac7270069014e9e68964806b00a4800803509c22b449e68254806b40049fc89a8805300a40298035010e421c15b82e0810f00a4029803527f20b0a030c8151fb500d69fc8029007223444278af90d961bd49e68ba106aa00d452d405380521c9c01b932b27f24f3451e4029901200a401c88d115a2138433586d300c24004995829b240a34140298a63109e1c9c538405380c20c9c365808700a616fc12688930c3e1e6a029cad100a61c9c5e440878d96400456886fd15d22c1458683b5012e081c0438f310bd23ac2030cad1265600dc520405f8d9e0aac0bf90fc80534f3402f821d00be00a438a932b00c213249fd88171002206485387ef0b3e1c4c2be86c5076a03e49bb826b08aa22cc457406194860d7c112405f80524cac02f8037057a1efc521405f805200e402f84e105f21efc4278a6480bf00a426486f90d9220e403088d11166089458c8bd11206459c3e2402981da017c393802926564f3451d40ed8072031e427889280bf00a49e68a528053234401b82b709c2017c06387270051031e1518037065e1bd41aa91ef0d9603b4030405f8072224c01b805f00c21c9c578405f8d9600dc90280970dd6187c02f8a8080730b7c17182c50df2132c08f82990072202436588b311a21bd41aa80c705a200d454090ed05ea2062063c8d111660b7c17182c5023e0a6440493f90d8e40041638339134a031c4be42c785be0b8c08f80390dea0d54a22857911a222cc16282991012132c2cd9001058e26644bd86dd05461c34165403985320adc16293f900710a66173829910122e0214cc06105310b9e80082e712bd031e15180c685cf018417342f58cd22b7c479837485cf0b14876881d21562b3446882f485a317c4168411f85be0b8c40482e7279a0b1427084cb200222cc46882f905ee259c08f8a31149e1b149ba8a2285f300e453b42f78a8a166c8818a731222515c52a42f592062c62173d3f905be0b8c162880906724f34876881d2156234480089691466240c51242e1a79a2982162c809058a2b4445988d1279a4fe45368a6b149a28d43c086dd0df615142638a2722b50b16173900115a21b2c45988d1288a1bd49fc857906aa1e041628ae9132e00d45bb42c5898e151436582e10df60a8c16284c70a8a4004568895f136a1b748ad42e795a24f345388ad116f62b4480089b9065e0adc5e488d127f22c4c2df888485c71c9c16f42e191a24004568897f0e162c32168c6e105a10b7e4048ad1265600dc9e68a410b364fe451e85451476440c52142dd8cd223ca168c6c70d550b3e19e8874858b00d403042bda6560b72157c74f06e2095e45d943f1dd5094e0a3865a8487131c36280c2847b1c9c4b7421d8e4e00da0cdcd550336375c2438fa683f71c845898ac716b107d67fd888904a62fda075c2210cfa415a073c50b279205bc2b28360818f17cca56406382ca4b52030c053101223448479445116616645758adf0cd20dd49fc858d0be619f412b8afd161a181c9a6405384d20adc995830900a6361485d405384b200dc1979445211e1bd4459859906aa2ce42c9858d0f92206c11282ef00a628345be8bab106a2f12029c9ff141220d450a4037a7f2014c36590012656018c01b80e701d6)) (q (ReplayFast.packedGroup 6 0x5bc24240e7867e039a11bc01b2759007e21f801e800300045d6422d8d9a13e20e1c2a5046d04362c3815a81a300347c340b98b22056a008c011151d013e2658526809b106c38e4043a33e40bc23b404185560b5a008d1592272004200ec5912719000e48383f48003000400180d1017a007481f4003821a06dc020810d1d8e073c1be8041000248fc6cb80431ebe0434026804f0386073c74c8f570006079c184877b180a226c222836311421c148208f6112ee3d72000c04101720da47ab800128ae0d8a05cc10d039e0904a2b822d000202e412280bb021a06dc02183631f5a3bac2498fb305661e7c2f38fb885670fa41f684251a2109160868043048a44e43dc836307c63eb2116c0b9021a08b412291391a5a1ee2116c10d036e0004021822d06c63eb47b68f2d1dd6124c7d982b31f160ae420042b3833e159a116c00106c621ec200400186d20004381830906ce04340208043036e08b47ab8f5f1d323b1c001837306f23d14068865326b908b61b39477207d000e026804f000642540f3400186ce010402191dd0002124c24c8f5f06d21e9418f400186ce47743818309021a0004027804106d20c7c19086b305661964132876d004e0a14357865b024201dc1168e0b1d323d147a582bb09210da60e7810c86cf070c0864363911e0d8c45f836711990d8e447836906c6239205bc0b728150dde39380d486db1acc32583a68593385c73487f110210b0e06883ea84fb1c9c21e4273860a0fbc10383fc842b0fcc19982070621082e171857d061907d61f9833306220ce419e8c5f074907461ac872706bd06ae0b2831c8217025c37940c584e607d2010c6890976209a008cc45045d0036003800d0a96019a006c1ed0dd20034324810a801b1b9c06d83ad083205441278c3d0ec6153c146836d071e0854176854302ee33c49918fe906ee008406285790332065c0088205059211ac26285630e9e05f42268407001a3ecc25782c282fb0d141c6836b0f660d4a062c6e902ca0e3c10a8fe901b605441278c3d191205243e585730d7e06ec0df820b0aaa06ac13e901b08de00a47ca8f911d3a399c6e980c503a100865c885c30606113c0ca817d014200842dc436d8cda036c1d6817708320db21c7c2150de90db623a9352842b08541c7848306da0dc224bc11f0771120e99d88e6842b0e3c0a890fa835f1b3c09c86ed083a1a2a010c1bb03d60a3401082610d9a1ad20a1c74f1f1500860dc81af028607ac2d583db064206ec01087230e9e323a010c1430b56008410a86cf02721bb42a583ac842b43ec2208291016500860db81430b5632243fd8723051a1ad45c881290d9e008c010830b08fa26f49a88727042a1d3c4dd83fc88cf1c9c20f41858dee168c33a89ac82f705ec0c242378dc21d120f8c7e303e21caa115d00b0905088e067853a83eb24ac115402f805e118c1e0830282bb26c4a2b819080df01bc11b415b83ea254209ac1a308ce069a061c135180a030c3bd8bae81871d2c3af822325661b24074874b0e8e1dac3b980b513b2056c0ae86e109960a8406186432145125646e869e890726f414e42438be2090a03cc07900e2153444144218c5e1bb2202c59f0b460eda04dc58302da026a1f5d07d07b50e6619d8046872719a44e342cd859a415219ac7630d9a15242a78d372596045c43641b3a8ee0c8418f865904ca0acc1f54191a11e2e420a4c0db03661bd40a48ccf005605ec0d983350726064414281e08727104c2108398832306440a48ccf084200ac0c985c318f6322497f4335832205240f681930d02063c0bd81bf199e104c210802b08e20ddc19a8a8704972e4422741918292333c21081ed031e00ac4de819107b6092c0a7829c86ef0f9c393833882930524283854f0b6107f6285846e8367064400d836d0366045c4de933d0539074624186b683670db40a4801b036606f40e0868103fa4eb43ce837700f626f4127850702220dc40e8856f0f450c8e4d88a69065e07fa0e8ce5d03a20224191437780360a740fec5bb0292063c331829106ee053c2a781fc86ef10741ed436d8382423a19ad4090ae2302c667405386be014c19e42898e06058c12981d8843f053430540598bd201644b581c78c66046631a851680b3046402c811b0a321bcc37586cf128e3f9442289710822037c3a88df7051234ca08cc059023607b44b881190de61bac4a3841101be006208cc1ed12d5038637286ac80b304640f688f10232450c0f6941900b204940e381d306da41143668ffb1112443c307821f066a0384661436d80b2071c08c81ed024a0ddc1b6897086ef1bcc1c981a682330164092840521f60ddc4788059024a049c2028ffb02321bcc1bb81c70b56035c0d2440586ee016420281c711e1101642784a300b20ddc3a78cc303a623c21bbc37703d604e21bbc059024a07ac185c5ab21f61bca0dac6ef11021baa02cce8300b217a472240599d0601644a88de5036a467c24a84051ce506d628c8da5128e14fc29e8e770dd606d40df888111f638dc6dd8e7d1a4e39ca02cc1ed0292125c0bd81eb032238dc29d8e67038239b418583770d4616ac35989471fca1bcc18f824b00b1125e7fd8889184a07ac66e44958a3204044a88e83233e39cc27485cf1d0a06d42d68e36892303943fb9378890f12ec44e448586761362240c16500a1) (ReplayFast.packedGroup 6 0x3de3d6879c803b02240978037018e036471580ff05ae058c1aa80f7006a0c9c0ca91dd042e057479d83030a060074366828882bb02241398215010500d60ae80c7011208cc1038215006908ce0638089042a0c32103c089040e0b1410ac1d10ac208520aec0c705ae02240ae8233047a09143cb87950f321ea440987d104aa0a8417791850fda0e1c35082c50bc6424212ac0c703a243b4186423d818e022412a823d066e461212ac0890f4e204c0e890ed05a10916334826e84670c1415083fd0d8e17c4119832b16062d42119c1d10447158418e415d81f219a40ae879904dd057640c815d065643ac55f415d8e4e0f7a07bc15d064629a45d981ff040e1b1c99b87970f52461407b40ff85ae058c7158355025e1a242a1808903c607a40f581c1037200340a481bd0b561c7c6fc84dd018e01ec11989bd09c21b342108c7b00760a2c79187a310c603fc28a84ad0af206648ee8217046221841e7822302ba0c8c5348bb3040e37ec6c8883b2351088e2f6882510462084853907110de0914111863d0852351419542459c2e389c6b88c931c09088e1118e691cc20e046f04223a35234cc453884900722d520b3c5ab007504be0f7808902c61c0c9b1822b0d9a153c2d88ee70cb6221a096c08902c61c0c11586cd10a611aa044d439267604b404a8088825b04bc0b1866f28724cec8c7923f025a1e7435f86b30572097c381816703b207bc11183a70dd614f4a7183a90d75059e14b81671dca04a435182238a920c0c11142378992167c2bd87368447058c19f816726764d240d3421d8d7e16a42ba41f786b243b418e413b86b2151414c40c783ee0ce406381f7067204ec71582e0827707dc19c945705f207dc19c8aff05ea132c37c851900360f9c37f82e706ae1b8484782bd05ee1a0c16f87630f3a18ac10d812d02760b8c367889908d61bac26892ca81b30d8c19d80d884171b342c384cf0e0218ac19a86ea83ef1c9c00d83e683e334b48ae85528107020c18641e586220cbc1994195841610f41978448831719b422c847a830719b423c406d8e0201b2057c425015d05fe20b851282671a1c198403186e21d3c01840f7871a168c1ec4025804a07da06ec4db004d033e64480f6816b1b3c38082fd0d5e190204ac1ed1089024e2c8939c806f19b4159803681070cbc168406f91260a3c1da82a280af24041358057202901b62fd865f08f5015e3ce920b0cde08da01fc35907420dec42b83e6805f34cc6d74013805600bc019940909c2076c0cb81930062004c5c881e103d207ac01f8e6b1c3e34cc3668b630a461c2461f8fa8807f16ac01f401389c239bc7dc8e230d9a2d8c00987091a9900fe4e5803f1c6a35d46f18e71010646b45ca840d0eb6203c3b992d0807f14746998de70b9a03a470e806d0926386a017c1db00ae03740f481e1005600bc18185ab260202542bb402f8056162c015859103b607840678445006200ac0cb806f172234bc017803f1f5900be0188b911cde3a8c07481db0056065c6d181931f724a7403687690e8230140178871196d01be89685b4807f19b405880930f3900c601581db0062152c28b8193012e003428c803f1c26398c408824900e500fe0ed81eb0062152c0f68097001a05442d5803b0d4e0c7c3318440806300fc0ed402b83b607840188fbb005607b481c944904460e5c00680971eda0e047c5402b83b600c47dd806f0056177c7d9402b8292388c0068e6f0056107427091a9027a3272037c0311f76176c7dc406d82664a741ff851f101900fe11181e08063060c01881db03c2033ca3b803f012e05ac0b8823b017900fe727917502fe0c92018c1832892076c0f08519043a39b4750806d08fe02ec0c582451f4600c46d0818f032a38847c48d331022095415d800d1ed500c60188e6d01d200fc28c8083016a3ec43828fab0a8212841cf81f103c901b60c181db03c2033c0f69039275208747508e6d0a3236b403783151b4201b41228fa3016a3ec4a1187050a7d02d604185cd25ba3edc3a5800d0ed63dac09880b480db060c33681db03c2033ca24806c862b063c0ca8e2106523e2210ec18303c2512481c841503b6033c0c5866d00db01b405e418b8b6a31c45f283e10791060e37a81db03c2060c0c592c326864e1420384468317062c10e83151c6908760f48b910a3a0eac249821d0b8e3eba1d5c5231d3e0c562ab85a3065508760a4800d019e08720c1c1db03c2033c736818303d2062c28e85231f6e3eac0068149043b104c66786cd08420eaa0c5c3b70b3e0d7a0c1c3c1270a087428e85231f6e4b2c7d5414b83061fc2088c31b08823e2a04ac095091e4be200cc4bb097a006424384bb00ce12dc1f1812f02c607647cd84b707c604bc0b181d90176483c249876322720ac4446870328ae052c181837d0d9a0444433831508d50446284811110c1052e1f184bb02c61c0c0c581a5062a23c40a586e709f6281a1f1d45706e10eee7fa8414871f3ce42f48eb886fb00cc18143798776103c1ac437388764b521b4c6f916622cfc6c48a3d15262d0c392943286cf0c3418e82ef07b907f6193858703f90d8e99d90fd073207ac1f542d785ae006c1e842d78e4e38ac1b5429382c6214c149416b82d643da15cd33b11f106c62d081b08567006c8ff40e3883a038a097c66f025d0916a2488fe8483))) (q (q (ReplayFast.packedGroup 6 0xe6487d4049860e08042b180b4807b402c00d828d001a068c01e814f26b9005600a86f4805f0124027802f009200541b8404f81c63c7a024c50b003900be017804900a2013c2188061088202ac9b381c5005a297a030cb910b8631fc0308f8a809f00bc024804f039205440d680ab00af11043a7805680c307ec1cb857b1509015e7c485e31db101460248435009e07240a894048093015c37a402f939a26f40179031055a01240278151035a02ac4b9404f937a154c22d8419019900be4de866d02261a04219845b191211ca00bc4bf0785005684780570d9e04cc0e981d5039a005c00a81170aa2153c01780c70b2208e40d2402fa8ae00540998e2b15fe1bfc053802f0d9e153c027801180221eb44cf8762809f029c2a1908f0b322bfc37f879d00e2013c2f1806101f2089402883e5084e0a5442b867b151242bc323406180e22bfc0308389010a2cd44c3839313d9021657f838302e61a3c2114061810a2b7c15283a10706102c14d83d5075e19940304085859a0884211407186b205cc20583cd07b20b2c1b283cb0cfa33ca027c79d1cba154408b84e10d9e0adc027805100e2041c6f883d307c901c62b78e40809f045c2708543056e1b84038804f1c66377c6d980e50212021497e40718a9e154408b86cf00e216c42b780d71da205740d284f7040101c617682e523921a74760402f888a153c2a8811709c21b3c25685eb095e022c2d880d70f3a05740d284f7168a08041d988fd005e01441728ebf08963602028c0f9155a274c1c98aaa805f00bc55440158266515c343900b002a111407d86330b5604149b14015a11e2264008900b137a031c13b8014802f423c0e681d30266515c02b86cf056e2bfc09c87090dd61bbc03a8071017e2a840478051088a130405484330e2e005c0528843020620443b0874d25b60322028c30312e248b4028408f80ae1b3c37782ed0dd6187c3848139211e073409994571c5616641aa809d018e029c047809f01860f5406f90ed06c9037e12d8819103a0d0c855803f058e138c1f240c386aa423c2cc8e2b28ae015c36787090dd6187c37782ed026604e404e81cd011e027c05380c701860e6c1e690ed122220744ae942513d9030e67680f907260f6204fc0c706ea2b7c54191410f821aa42ff8836811f04e404e80c70d9e1bac30f8709211e166457f808f15e62b7c5828427095e183204ec4c10b2225c2047c6cf0dde0bb43848aff014e047c047832d07ae0f741d78683076d023e4f88a97141a2d5202bd457211e1a1c57f86ff03de04cc0e68057011e424c06f84bf013e1bcc3a8809d26b9027e00391c9137a08ac10f809d885604d413a818a811f015c8478aff039a04cc0f786330d3a023c2158971029a1a04371823908e1023e8478aff03a607540e680570d3a04cc0f786870dfe164404780f3013a067c07090d507020ad204ec355211e2bfc0e981d5039a015c34e81330dfe1a1c0f78599011e03cc00b8717013a15e448386330c3e111442181a3064e0c6c134866302aa0bb404f83870f9e3fbc0b984650f860dbc1ea83d7077a0f3204fcd5f0bd2329c20582090186027a079c09d1abe16442bc89072386187c0088db5088a1b8c374864b045635640d1826904ea09ec0c480f302ce17ac7b78f731e4236647a083fb046a21a2079cc691ab20e14777846506ce37cc17982ef0ffa0f641de83e4811f02742c88579120e470c31a8011088a0b0407e808e813b0684055819d01e5023e00b87170582470c6af808f026202740f3877b180a226c2f48ca6813b04c41768d5f01d236d477b812d1a1602743a5876b0e7e04741788304811f357c38b91c3056a2404912910926ba04ac0d18269064e023c653809f0e921d1c77c8dc511623bf207ec5911b6a111437186e90c9608ac6ac82690156357c0d1827504f6062407e81670e9217ac6cc41679dde216c7688dc109663a2a07ecd5901fa3bbc0968ea910d104b668f8d81184e35ca07ec1e70e921de43b385eb1b2a35fc4fc8d76811f099c18e83690a8a2a545a68a0d13dd015e57f81330d0e04b402b86cd0dc60c0c4b5405795fe1a1c847813300ae04b48e186350c66073404786ef0d3a03f20aec1a3109a06a207ed08f15fe04cc0f781050636110407e8303109a017406b81a2820b2bfc331814d0aa20c0c13f408f8c6a423c0e681d503a604cc3438aff0dfe1ba4480922504d6442409589710e2e210c00b830301ca13840828d330ec21d3414e826902ba0284348808f19aa110a0aecd5f24e2032665385e5019104b609686cd2392341c3758901075904b618180fb0de609ac4b840fba8a626f4805869f0cde0a7202bc1ef0f3a18ac078866f063611041a886cd00ae0c0c379945301f903c6315876324161044a344015826638ac34386ff002a03cc08b80f081e7068c0d3813501520fac23040f18cda1a1c08980f11b9e10cc09640f18d9e02941158138814b1bfc078866d15fe130480580f305a61bba00ac66d0d9e1bfc05580a5267e068c07d80490226009c00a83bf049904b60d7869e814f0d3408b81a3014e04e407fc5510a9e198a01bc1992931007600e80890e06058c09686b304a608ac35985510a9e00d477381d6806b07ac0068166803b38ac1aa812f0112036401b80c7003a166401a80ff010607942b081d081ff0c740e885610681) (ReplayFast.packedGroup 6 0x11f2070c01508ad037e00a845481af005422940cf802a134a035c01500d5033600a815e8193005453440c5802a26c2061c0150e0d00ce00a8032817f005420f40bd802a2eca05dc015081102d600a8402816300541fb40a9802a0fca053c01507e1029600a85c2814700541d2409f802a0e32048c01506d5022e00a835e810b00541a94083802a0d1203fc0150681016e00a833c808f0054199403b802a0caa01ac0150621004601d805b0d9a153c01a80110f3900d600a8035007600745c88007008d016e00a8035007600745c8800700020c0c48380479cba00541b8874f1f5a0c5c21c403b8a9615343318015000e025c01d80470d9e00d40008549060619b414683710e9e0acc02d846b055a01fca4380831e860584076846318c6066c233837a810700ec367854d0a963b9a03fc5410162077a02dc52d276d00ee01a80010a920c0c336854d012e152c00386630076058c8ee82b308d2016c35886bf053d016e03f8127290e41140d180a308da016a03fc1d90162150201dc54b0a9a198c2208015006a152404b83771b5a0dc40a14035800e00041468165238e00d4189854b012e222c26a807f09b211bc25c86e918c60db445581a2806b00548e393a502ca031c2a18007000215e4805800b28a6033c30f86330b561b8c0a3814d282e076c042801106e202f419f82412796131401a84d3006f005439381f4806b00544d0806105f60892003c015000206640f481eb0b5600ec00686a7030200dc01a83db0642023c64492bb0af201dc647844108fa19bc1488727241618c402e800680ef00543a7403b83d207ac2d586f3027243ea01ac01503d207ac2d5808f000206040c98035006e1bcc0cc809f063e01bc01d84c3082240243b191c7082e0bb43a780770e82018203bc015080e05f2037c4bf00cd00d600a803703d207ac2d58001032e06040cc841d001a00d495c85170d4e0c7c22293a50b2226f43a78031036e0354331811108821694187403b8606130c366817e806f005401b80010302066426c8370806f00540dc81e903d616ac00081930332078c2bc8069011203641c888e70de600ec2a1812f006e14642a483eb0122035425680830bda0ddc411831d20e21172034c01506e1015e00a8377000f10e4003400f801e393c3848f1a805f098c2ef85db1f9d001e00a813b06b20c741bd83410db201a2001c01500c20e5c2bd80388003005400093a501160294071800700ee07a40a98147029a15345c8890700060074017806f00ae0c6c66380610e4e00e42bd818d0719015e00a8e5f276d001e0528057001a001c0624057802a000405280e30cda198c15990150116154c28c8a0708664e94376803b0d9e417406a8057014e058c158831f08d206e4109928f031e0244041806106ee10dc0a58304810700546d6859f0105024600a8090814f00541b8874f088202742e48f8880af005413c816306e2015a037c01500024e945c8808b072e01ba048c09105910296045800111e207a421986f300ce12fc64491212645027e35986a2813b005404e408b8d9a022c478808d83d207ac351408b802a00049d285490aa2038c00e81910116116c1b8874f1f76178c77580350292198c6a78110811700542a88549018a00d40a4809f0a2d000600a8001238e022c06281e903d609842d58b91011e023401a805d003a052404fc2911a9e02761b8874f0221023689b830a8117000436693150c66153c20b93010a1901be3b184391f9500060458001262a005420a86330822107420b930120122e447e28fd300c215140374001818a07a40f585ab00021bcc033813929c5000600a80c503d207ac2d5808b082a00d400680010c62042c148824903ba0234048c3771b59023600a8f3b06ee09ca000c015018a003420a80c70322154c0a48fd11fae3df403083f9082610646918d2b096208fc09b8001011a3f12047cc7b001a4c02045c165278247142b986b10c9e195c0458177018a0464644408ba8a606d44784085a47e068a038c3b1076a4d04063406d8a9247a2027c6cd0a923c5463c815903a614f2002c1650b6e0012025c66f0d0a1d8c3ce920b21ea104403686628093039c25540438cde33c433140158036213c00a403d8d1200544de803d087616dc8c8816529161ac435f80050aa6333c0a3941701762234320817921fa08641018351045d00f602184150606031c00e80150e9e4e6401e83b506e23e8a021c431096e19b44de8689009216d46fc948b20fe02ac0214049937a402c21884b70092467c61e816901564d8a024c9bd086212dc00e80150d12002c3b180b7281606fc0e5822b0e9e09a405581690d02068c140827b19d232d463b8c370122012a01ec3fd0e4e0fca005c153003643ec374807102a604fc92a900b1e3e006c00a8c89010a0c0c1278c3d003e022c1ed804f051a003400580490079002e2b4816d0015022e0a9801b033a0684992808b014218fc87d408b80364d72042c01b02d202ac991407180e20a340428f1f001a12040b285fd0349021692a828d000e1ba4644807107b6054c2a9801b002a001c0c180c700ea02142f0935c810b170c125407180e2013e0a9800d009d01c6003800d01ae093c0a9804501c6031c00d801500c216040388e5f0e9e3ba42f58fb080e3006c06b935c80c30a6439383a480a306c41ac404f8036)) (q (ReplayFast.packedGroup 6 0x1afc0569089096e0cd4029402d815217c404f80470026022c03f80270076132c011801d05da00a404293750d8a028c48187c9103643b406385910f8e1e6412c80bf0cce081481982710f3a026404193651ef6016a014c33b008207e487e40138046004c02f80848027009c01d801d05da01fc01186cf0152011c333809f12060a943e387c50f92195440d8013014613342a4811708be03ec288834f18f2187c1d88579018e166430186a12121004e01d80bb0d8a004a013c01d05da01fc01186cf008e02a404f81651116022c013808512061f1412180a3022e47a42678587041a4b52013d43506760104451848d014608142bc8028803b01fc01180a9008e199c2f8809f005a022c01880a30d8a131c9ba808501ea0cec00e848d04820d6c8c880c72226016a00ec08506760aac04584c700fe027c05880a7017600ec00e816321fa477404880df04ca51e401385450f3a0e740418f7504424d5c2178e97054e0aa43974031805a008c0238031010a0aaca1a833b05fe1b540b193388063027c04586e100fe240c06b87c70f8a41243d882e904361e740418807012100b603f8023008e027c01684cd0a9215ac89d834f010a01dc0ac8903054a1d8c29e87c50106046c3d880b505d5004e04f93930992016c89f8012805b02a405186c500fe008c3678047013e017c04280bf0df6240c15287c5005a1af404b803b0e12132489f8082805b017c03b80a3015201a43678f65005a0dfc7c285eb0bca034476c402d818e3fdc7c04029818e15141234023815200d404f82a1008e006c03f82ef105e024200fc0a50001004e8528082801715e41dd40038036002c2bc8013018e000c00bc0ab069a045c02a801701b60a44033807d201a0a1a009c00b088a09f4066400b802615e49e0866f021e0d340b2800b00d6063c12e848909ae06fc2ba930301b9002e087811300220d340a486810aa6002c0d48413041e028400f8026802715e4009834d0d9e008c046806a8047006c2bc801300221b3c375802900f210ca009c34d004a122400881650b660874005903080231b3c08b84cf0e6614548f68062801f07b400781c1037a004403783028023003c0c081ed03d207ac2d581bd03720704000868900221252007c0310606040c0168061032606040cc81ed03d607a42d5800f16c6003402e80231a6a0b541088012804700c41818103001e2d8c2a78061018e06640cb8023257200c418181eb0206003c5b1805d03da07a4030802d00e6064c0cc8043006e0272011c1ed03d2198c22080772009003e0f681e903d616ac016803102b2003c28b8417150e0002007c03100f60c0c28083c7004600b4039818103da07ac0f48129001d01ce0c98c78806301cc0168061030207b403a8df9036e00c203ac02d03da0002039c1ed005a065c0f581e9000216d49d08cdb0ce23502037cdf9000100b60cb81bf00ea164401680a50d1212dc21893a1233e1292016c1eb03d216ac04781ed0b7a07a40f585ab00ea06ec0df8061032606640cb809500de11446448169208214f4006854b005a1a9c331813d00e61104378831880df16ac22281930332065c0d784bf00de198c3798441018637447098d9d1f1a3d947c180c109fa4bd204ac1ed00ed01d60f581e9060601d42d5888881031c9c111835880eb065c0cc8181032606fc0dd830309c2029423f81ed00c201dc03a8103018e020433787ff017a02bc12e80e30ac2025418e83b907ba486418640bd86b21c9c04540af80ee02f401d8091013e021407190ed015e2064090904901d6020a05ec0770167158401cc0390639020605f83790ac2125a03acdd11c2636747318e9b018245e48d991b080c3064c0c08199032e07b40f581e9011216ac03a913d063e05d402b8061037e06ec040801d26ba4e02040d1dd061215e428c81b3046202041818549184a0e8c94940819b6a0e7422282170b1202cc6e88e131b3a3a6c7a38f250102039405e40b3816638d46be8de71d2a09b474940b39b6a02cc6f18db11ada381c6fe80e9010202f60f9872e816702cc6c78d75057e2042059c0e511ee1dd43bb876b0e9a215497a8db680c307b40cc806100eb07b40e08001037a06e40e08181033237e418180110ff62374330812280c3060418f86b30e06018435a81b701960002030c18103320c8432c831f02e205ac0f481eb0b5647740cb81e10b720b6411d801d19b6003c181405781be00ae39380e0802701dc0ed9449281200ac0cc8193002607ac02e80371ac2044201bc0f901da02f406280f30e723584064401180225124a04801d00d100460f484bd0b56003c00c86f2801f07a42d586cd002601dc149913d063e43ec9c040078a06064c0ed8019030e076406980010de640348c884b70b56045418140018002001c0088757006e003c0928057020a058c06c90fb0de63fec47086350c56116c42c830280af01d403d91cb016500de03080d9000215e401b81070b22241c02b410780c2036400380110eae09ac487403780c203640b1800700221d5c9d291c706c209aca1c86f323ea00dc0678273071d018600380110209005600a8060820b00541574031802a00c2009c0150025040e00a837c80a700540294039802a00e207ec01502f503ee00a828281f300540ab40f3802a2c2a076c01503fd00a600a802881ab005406a40e3802a) (q (ReplayFast.packedGroup 5 0x21d408b8ffb0f6247c472640118006001418e859f001a0e641c58011214a01e41d0804307be17cc36b855f07de0ff415280ef10ea21cc6808087002f1ec42ec40118d120c7400183491016206c2cf828d0d9e0d640fb86d909961a9406383a10cda4f4c25b84310b4e33c40a082510c3e07e4022886b00220b0a006c1c70d9e07ac0f486a3001a1bb2004c7270005001600187270036001418280170532002421d835d007a16dc42881388013005c14c8009018e0014182800300020dec44c83a10dae0d74028401780120014182800300da161c1ac88a300ee005c1bd820b007e1fe49f940178b0e133c24f4009800a0c1436787010012133c04d846a801315540d58299000a0c14246838b0b16000c7de932d06b204ec1e8939d0b32226436c863b06f60b3c1d040058036001413482b7002e11bc1c5831b0012008c14c801d0d920f7c12c80030452131439e40238036005c1c582b708de001400186cd0b0e056c1ac85a307be03bc1a883a0803b031c00d800504d20adc00b831b08de00241c58299003a13541fe8c5f23220dea00ec2990d9209640018359098e08a41ef401780360f7c00d801d002e0ff200ec2a102de000c8f38583120e0d640708299030a0e8200bc01b000a031c00e882b10621fcc402801705323f7c62f8359286e0dea00bc16f021a0dcc96a864f002d007615080030db605bc00d8005056e1814113861f0532222436681fd099e161c1b980cf091601941aa804c802f005c01f40058036000c1f7800500020dec2d9835907be0f440258ab70741005e34280f08027144c019850e80230c04089834d05a9000e00d8013013e01fc0018035002202242fc804901ce016c342907b0122020c65f808a8023000c071808500fe027c01a82ef0026004406a809f0122012c50680828023000c071808500fe027c01a82ef002603fc366809f0e12020c50680908007004c00180110b0e005c14b8138802f152400e4011802e045c008815b045a007600f85510085005e2c88016800702a405186c500264cec1a686cf0cde000c01d84c9003a4cfc12e8025202a02ac08986850c561c240f880f0803b027c04282a50df601dc03f809100d21eb407b808304424d5c1c08f468007004c99d80a300ee021400186cf0152027c038801d055a024403487ad01ee020c1108f551e9e162c7fb401d8152004c03886c5013e0a9437d834d00061b3c2f8863701161b8426384f3038604048539031004a0c0402180f700a5004e00d8023008e02a42f8809f00fe007417680270076004c04584cb0052021448193750f8e1f2436290a71036028c08b90ed018e164401682db0d72) (ReplayFast.packedGroup 4 0xd8009000a000c00b800d0016004400280030012005c006800b080a150c366800111e206d40174001801a00242a18005001e1d5c00080210d9a005c005805704ae001c0098015039e0a2a00ac4bd00321bcc0aa85aa800f0a1407e800680170004005815b109a31e2005c54300160c0c02c400d8012150c002801d003e015c00b800d002a056c2668ffb001e2134135804f0c45007600b80c7000a015c2de80810005005e0048543000a000c336801d002e007c9e984b719e218d428b89710b22004200ec66d00024f4c25b8cf10c6a145c3ab4017817216f400ac057001a001400a803880231c9c09d40098022007402b800d000a000c004831d060a0f7c2cf834b05420a6485283a10abe005c43a4011802202f200ec057001a001400f8039002a056c7fd8889109a48940a28e4c802b005400183490af608dc40d842d08ba0f145f183948023000c01580050a32007c00880c7086212dc34480030b461b64004831d0692132c4058525079e16d425280b7012606fc311803d053100460028003016600140018727063a000c00287270b461b6487684cb1032205c8588525079e1d8c1d0807701120b5c16e83ee801b00341cc80030e4e0d1c0018005063a167c006839907160d2440d8011003e0dec33f939307be414414c86db054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30782 : (runProg 6 (evenMask 217) (s30782,get4 s30782 0) p30782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h62 h64 h78 h79 h87 h88 h91 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u24 := (R u88 Z1182 88)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30782 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R (R Z5256 u62 62) u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),Z6034,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z7089,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z4128,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u88 Z1117 88),(R Z5419 u91 91),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨Z1982,Z6294,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7281,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R Z4461 u62 62),Z440,Z440⟩,⟨(R u124 Z1436 124),(R Z5549 u62 62),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2173,Z6540,Z2173,Z2173⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7476,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z5113 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u64 Z1619 64),(R Z5697 u114 114),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2359 48),Z6780,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3477,Z7733,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5312 u62 62) u87 87),Z935,Z935⟩,⟨(R u68 Z1864 68),Z6094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,Z7141,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z262 78),(R Z4251 u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1239 57),(R Z5445 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2024,Z6338,Z2024,Z2024⟩,⟨(R u57 Z2917 57),Z7366,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,(R Z4546 u62 62),Z517,Z517⟩,⟨Z1497,Z5587,Z1497,Z1497⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨(R (R Z3259 u123 123) u128 128),Z7516,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5146 u62 62),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u1 Z1677 1),(R Z5755 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2406 48),Z6852,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3540,Z7771,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3793,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z5344,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6150,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z7196,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4320 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1309,(R (R Z5482 u91 91) u114 114),Z1309,Z1309⟩,⟨(R u120 Z2072 120),Z6386,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7417,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4674 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1536 78),Z5609,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2241 u123 123),Z6634,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z741 79),(R Z5185 u62 62),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1743,Z5810,Z1743,Z1743⟩,⟨(R u79 Z2447 79),Z6935,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3589,Z7799,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z5381,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z6212,Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z7245,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,(R Z4414 u62 62),Z387,Z387⟩,⟨Z1346,(R Z5519 u62 62),Z1346,Z1346⟩,⟨Z2136,Z6493,Z2136,Z2136⟩,⟨(R u57 Z3015 57),Z7450,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5071 u62 62) u87 87),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1562,(R Z5645 u62 62),Z1562,Z1562⟩,⟨Z2321,Z6716,Z2321,Z2321⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R Z5225 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u48 Z2469 48),Z7042,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R (R Z5271 u87 87) u114 114),Z885,Z885⟩,⟨(R u4 Z1836 4),Z6050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7099,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),(R Z4182 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z5423 u91 91),Z1146,Z1146⟩,⟨Z1998,Z6308,Z1998,Z1998⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7290,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z465 u14 14),Z4468,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1447,(R Z5557 u62 62),Z1447,Z1447⟩,⟨Z2180,Z6545,Z2180,Z2180⟩,⟨(R Z3205 u128 128),Z7483,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z5117,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u88 Z1634 88),Z5712,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2382,Z6788,Z2382,Z2382⟩,⟨Z3493,Z7737,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5321 u91 91) u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7158,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z269 78),Z4272,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1251 57),(R Z5455 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2028,Z6351,Z2028,Z2028⟩,⟨(R u57 Z2928 57),Z7398,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4568 u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1501,(R Z5592 u114 114),Z1501,Z1501⟩,⟨Z2216,Z6582,Z2216,Z2216⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z702 78),Z5156,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1698 65),Z5767,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z6869,Z2413,Z2413⟩,⟨Z3566,Z7777,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 (R u68 Z1008 68) 88),Z5351,(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1935,Z6170,Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z7204,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4364 u62 62) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5494 u91 91) u114 114),Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z6409,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),Z7434,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4688 u62 62) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1540 78),Z5616,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u124 Z2271 124),Z6654,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5206 u62 62) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u114 114),(R Z5827 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6962,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3595,Z7823,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,Z5389,Z1076,Z1076⟩,⟨Z1966,Z6224,Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z7254,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4421,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,Z5524,Z1363,Z1363⟩,⟨Z2151,Z6500,Z2151,Z2151⟩,⟨(R u124 Z3098 124),Z7457,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z632 78),Z5078,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1571,(R Z5661 u62 62),Z1571,Z1571⟩,⟨Z2328,Z6733,Z2328,Z2328⟩,⟨Z3424,Z7694,Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5233 u62 62) u87 87),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1803,Z5989,Z1803,Z1803⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7069,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,(R (R Z5283 u62 62) u87 87),Z901,Z901⟩,⟨(R u68 Z1851 68),Z6066,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z7122,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4196 u87 87) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 (R u88 Z1221 88) 120),(R Z5431 u91 91),(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z2008,Z6316,Z2008,Z2008⟩,⟨(R u120 Z2891 120),Z7303,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4506 u62 62),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1472,(R Z5564 u62 62),Z1472,Z1472⟩,⟨Z2185,Z6550,Z2185,Z2185⟩,⟨Z3209,Z7492,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z690 78),(R Z5125 u62 62),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u88 Z1640 88),Z5724,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u78 Z2392 78),Z6798,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3505,Z7750,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),Z5328,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1900 117),Z6130,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2701 124),Z7170,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z302 u15 15),Z4296,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5465 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2045 48),Z6364,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2933 121),Z7403,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4592,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1527,Z5598,Z1527,Z1527⟩,⟨Z2222,Z6594,Z2222,Z2222⟩,⟨Z3327,Z7541,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z733 79),Z5164,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,(R Z5788 u62 62),Z1712,Z1712⟩,⟨Z2439,Z6892,Z2439,Z2439⟩,⟨Z3575,Z7783,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3806,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u88 (R u68 Z1015 68) 88),(R Z5361 u62 62),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨Z1945,Z6182,Z1945,Z1945⟩,⟨(R u117 Z2741 117),Z7217,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z4372,(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨Z1328,(R Z5502 u91 91),Z1328,Z1328⟩,⟨(R u121 Z2117 121),Z6416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2978 121),Z7438,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1546 78),Z5624,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2284 124),Z6666,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3382,Z7598,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5210 u87 87) u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,(R Z5856 u114 114),Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6992,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3617,Z7837,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,Z5396,Z1101,Z1101⟩,⟨Z1970,Z6242,Z1970,Z1970⟩,⟨(R u117 Z2787 117),Z7263,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4430,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1396,Z5531,Z1396,Z1396⟩,⟨Z2159,Z6512,Z2159,Z2159⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7462,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z5089 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5675,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2344,Z6745,Z2344,Z2344⟩,⟨Z3430,Z7708,Z3430,Z3430⟩⟩,⟨⟨Z811,(R Z5239 u87 87),Z811,Z811⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7075,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u114 114),(R Z5291 u87 87),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1859 68),Z6078,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2661 u123 123),Z7137,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z228,(R Z4220 u87 87),Z228,Z228⟩,⟨(R u120 (R u88 Z1226 88) 120),(R (R Z5437 u91 91) u114 114),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z2013,Z6326,Z2013,Z2013⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7329,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨Z490,Z4520,Z490,Z490⟩,⟨Z1476,(R Z5576 u114 114),Z1476,Z1476⟩,⟨Z2189,Z6561,Z2189,Z2189⟩,⟨Z3228,Z7496,Z3228,Z3228⟩⟩,⟨⟨(R u78 Z694 78),Z5133,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u88 Z1649 88),(R (R Z5741 u62 62) u114 114),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,⟨Z3531,Z7759,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z5339,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6138,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z7191,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4308 u62 62),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1299,(R (R Z5475 u91 91) u114 114),Z1299,Z1299⟩,⟨Z2060,Z6374,Z2060,Z2060⟩,⟨(R u121 Z2941 121),Z7408,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4616 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,Z5603,Z1531,Z1531⟩,⟨(R Z2236 u123 123),Z6614,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3341,Z7558,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z737 79),Z5171,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1735,(R Z5802 u114 114),Z1735,Z1735⟩,⟨(R u79 Z2443 79),Z6911,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3582,Z7788,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5371 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z6200,Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z7224,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4388,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1337,Z5512,Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6428,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7444,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z619,(R Z4731 u62 62),Z619,Z619⟩,⟨Z1555,Z5631,Z1555,Z1555⟩,⟨Z2313,Z6682,Z2313,Z2313⟩,⟨Z3390,Z7605,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5221 u87 87) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨(R u48 Z2465 48),Z7006,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3885,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R Z5410 u62 62),Z1108,Z1108⟩,⟨Z1974,Z6262,Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z7275,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1419 u60 60),Z5542,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2164,Z6534,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7469,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z5102,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1612,(R Z5685 u62 62),Z1612,Z1612⟩,⟨Z2348,Z6760,Z2348,Z2348⟩,⟨Z3469,Z7720,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z5246 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7082,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R Z5263 u87 87),Z859,Z859⟩,⟨(R u4 Z1831 4),Z6042,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z7091,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z4148,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u88 Z1118 88),(R Z5420 u91 91),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1984,Z6298,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7283,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4462 u62 62),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1438 124),Z5550,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2175,Z6541,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7479,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z5114,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u64 Z1622 64),(R Z5700 u62 62),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2379,Z6782,Z2379,Z2379⟩,⟨Z3488,Z7734,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5315 u91 91),Z940,Z940⟩,⟨Z1865,Z6102,Z1865,Z1865⟩,⟨Z2670,Z7142,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z263 78),(R Z4252 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1242 57),(R (R Z5448 u91 91) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2025,Z6340,Z2025,Z2025⟩,⟨(R u57 Z2921 57),Z7367,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4548 u62 62),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1498,Z5588,Z1498,Z1498⟩,⟨Z2207,Z6574,Z2207,Z2207⟩,⟨(R (R Z3260 u123 123) u128 128),Z7518,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z699 78),Z5148,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1689 65),(R Z5759 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2407 48),Z6853,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3542,Z7772,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u88 (R u68 Z1002 68) 88),(R Z5346 u114 114),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨Z1919,Z6154,Z1919,Z1919⟩,⟨(R u53 Z2732 53),Z7197,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4328 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,(R Z5483 u91 91),Z1310,Z1310⟩,⟨(R Z2078 u112 112),Z6390,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),(R Z4676 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1537,(R Z5611 u114 114),Z1537,Z1537⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),Z5186,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1749,(R Z5816 u62 62),Z1749,Z1749⟩,⟨(R Z2448 u112 112),Z6940,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3591,Z7805,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z5382,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z7248,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,Z5520,Z1347,Z1347⟩,⟨Z2145,Z6494,Z2145,Z2145⟩,⟨(R u124 Z3092 124),Z7453,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5072 u87 87),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1564,Z5646,Z1564,Z1564⟩,⟨Z2322,Z6725,Z2322,Z2322⟩,⟨Z3418,Z7627,Z3418,Z3418⟩⟩,⟨⟨Z758,(R Z5226 u87 87),Z758,Z758⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7044,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z5275 u62 62) u87 87),Z887,Z887⟩,⟨(R u4 Z1837 4),Z6058,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z7104,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),(R Z4184 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1151 u24 24),(R (R Z5425 u91 91) u114 114),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2004,Z6309,Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z7296,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4472,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1450,Z5558,Z1450,Z1450⟩,⟨Z2182,Z6546,Z2182,Z2182⟩,⟨(R Z3206 u128 128),Z7484,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z5119,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1635,(R Z5715 u62 62),Z1635,Z1635⟩,⟨(R u78 Z2383 78),Z6789,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3495,Z7738,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u87 87),(R Z5322 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1881 53),Z6118,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7159,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u78 Z274 78),Z4276,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1268 121),(R Z5456 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2029,Z6358,Z2029,Z2029⟩,⟨(R u57 Z2929 57),Z7400,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4582 u62 62),Z546,Z546⟩,⟨Z1502,Z5593,Z1502,Z1502⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨Z3319,Z7535,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z703 78),Z5157,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1700 65),(R Z5774 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,Z6870,Z2415,Z2415⟩,⟨Z3568,Z7778,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z5353,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z7205,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4366 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R (R Z5497 u62 62) u91 91) u114 114),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7435,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4692 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1542 78),Z5617,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u124 Z2276 124),Z6658,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3375,Z7594,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z5207 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u114 114),(R Z5830 u62 62),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2458 48),Z6964,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3596,Z7827,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1082,(R Z5391 u114 114),Z1082,Z1082⟩,⟨Z1967,Z6226,Z1967,Z1967⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7260,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4424,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1364,(R Z5526 u114 114),Z1364,Z1364⟩,⟨Z2154,Z6502,Z2154,Z2154⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7458,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z633 78),Z5080,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u79 Z1582 79),Z5667,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2334,Z6734,Z2334,Z2334⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5234 u87 87),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1805,Z5990,Z1805,Z1805⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7071,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u114 114),(R Z5284 u87 87),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1853 68),Z6068,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z7128,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),(R Z4199 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u88 Z1222 88),(R Z5433 u91 91),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2010,Z6318,Z2010,Z2010⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7311,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4508 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1473,Z5565,Z1473,Z1473⟩,⟨Z2186,Z6553,Z2186,Z2186⟩,⟨Z3211,Z7493,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z691 78),Z5126,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u88 Z1643 88),(R Z5730 u62 62),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u78 Z2393 78),Z6802,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3506,Z7754,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z5330,Z970,Z970⟩,⟨(R u117 Z1903 117),Z6132,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7173,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4305 u62 62),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z5467 u91 91) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2053 u56 56),Z6366,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2934 121),Z7405,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4600 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1528,Z5599,Z1528,Z1528⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,⟨Z3331,Z7542,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z734 79),(R Z5166 u114 114),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1726,(R Z5790 u114 114),Z1726,Z1726⟩,⟨(R u79 Z2440 79),Z6902,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3577,Z7784,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z5362,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1948,Z6193,Z1948,Z1948⟩,⟨(R u117 Z2742 117),Z7220,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4376,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5508 u62 62) u91 91),Z1330,Z1330⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2979 121),Z7439,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1548,(R Z5626 u114 114),Z1548,Z1548⟩,⟨(R Z2290 u112 112),Z6674,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3384,Z7599,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5211 u87 87) u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,(R (R Z5862 u62 62) u114 114),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6997,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3620,Z7843,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3882,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u88 Z1103 88),(R Z5403 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1971,Z6253,Z1971,Z1971⟩,⟨(R u117 Z2788 117),Z7268,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4432,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1405,Z5534,Z1405,Z1405⟩,⟨Z2161,Z6518,Z2161,Z2161⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7463,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5096 u91 91) u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1606,(R Z5678 u62 62),Z1606,Z1606⟩,⟨Z2345,Z6749,Z2345,Z2345⟩,⟨Z3441,Z7712,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5241 u87 87) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7076,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5301 u62 62) u87 87) u114 114),Z917,Z917⟩,⟨(R u68 Z1860 68),Z6082,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2663 u123 123),Z7138,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4246 u62 62) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5441 u62 62) u91 91),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2016,Z6330,Z2016,Z2016⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7353,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨Z1484,(R Z5579 u62 62),Z1484,Z1484⟩,⟨Z2194,Z6562,Z2194,Z2194⟩,⟨Z3229,Z7512,Z3229,Z3229⟩⟩,⟨⟨(R u78 Z695 78),(R Z5136 u62 62),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1655 u128 128),(R Z5745 u62 62),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u48 Z2402 48),Z6835,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3534,Z7760,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u4 Z984 4),Z5340,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6142,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2726 53),Z7192,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4311,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1300,(R Z5476 u91 91),Z1300,Z1300⟩,⟨(R u120 Z2062 120),Z6378,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2942 121),Z7413,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4642 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1532 78),(R Z5606 u62 62),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2238 u123 123),Z6618,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3351,Z7561,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z738 79),(R Z5178 u114 114),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1736,(R (R Z5805 u62 62) u114 114),Z1736,Z1736⟩,⟨Z2444,Z6913,Z2444,Z2444⟩,⟨Z3583,Z7791,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z5373,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z7238,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),Z4392,(R u88 (R u68 Z377 68) 88),(R u88 (R u68 Z377 68) 88)⟩,⟨Z1338,Z5513,Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z7447,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4732 u62 62),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1557,(R Z5638 u114 114),Z1557,Z1557⟩,⟨Z2316,Z6690,Z2316,Z2316⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R Z5222 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1790,Z5958,Z1790,Z1790⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7019,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3886,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u88 Z1113 88),Z5411,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1975,Z6266,Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z7278,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4445 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1420 u60 60),Z5543,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2166,Z6536,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7470,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z5103,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u64 Z1613 64),Z5686,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2349 48),Z6761,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3470,Z7721,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z5248 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z6018,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7085,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5266 u62 62) u87 87),Z864,Z864⟩,⟨(R u4 Z1833 4),Z6044,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z7092,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z4156,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,(R Z5421 u91 91),Z1119,Z1119⟩,⟨Z1986,Z6300,Z1986,Z1986⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7287,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4464 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1439 124),Z5551,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2177,Z6542,Z2177,Z2177⟩,⟨Z3203,Z7480,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z684 78),Z5115,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u64 Z1625 64),(R Z5707 u62 62),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2380,Z6785,Z2380,Z2380⟩,⟨Z3489,Z7735,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5317 u91 91),Z941,Z941⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R Z2690 u60 60),Z7148,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z264,Z4260,Z264,Z264⟩,⟨(R u57 Z1248 57),(R (R Z5452 u62 62) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2026,Z6342,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7383,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4552,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1499,Z5589,Z1499,Z1499⟩,⟨Z2210,Z6578,Z2210,Z2210⟩,⟨(R Z3263 u123 123),Z7522,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z700 78),Z5152,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1692 65),Z5763,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2409 48),Z6860,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3543,Z7773,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3795,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z5347,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z7198,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4336 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,(R (R Z5486 u62 62) u91 91),Z1313,Z1313⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z7419,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4685 u62 62) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1538 78),Z5612,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u48 Z2243 48),Z6642,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z7585,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R Z5192 u62 62),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1760,(R Z5823 u114 114),Z1760,Z1760⟩,⟨(R u48 Z2455 48),Z6941,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3593,Z7812,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5384 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6218,Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z7251,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4419,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,Z5522,Z1349,Z1349⟩,⟨Z2147,Z6496,Z2147,Z2147⟩,⟨(R u124 Z3093 124),Z7455,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5075,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1566,(R Z5652 u62 62),Z1566,Z1566⟩,⟨Z2323,Z6726,Z2323,Z2323⟩,⟨Z3420,Z7688,Z3420,Z3420⟩⟩,⟨⟨(R u48 Z778 48),(R Z5227 u87 87),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7049,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,(R Z5276 u87 87),Z888,Z888⟩,⟨(R u4 Z1838 4),Z6061,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z7105,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z4188,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1153 u24 24),(R (R Z5429 u62 62) u91 91),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2005,Z6310,Z2005,Z2005⟩,⟨(R u117 Z2844 117),Z7301,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4480,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1469,(R Z5560 u114 114),Z1469,Z1469⟩,⟨Z2183,Z6548,Z2183,Z2183⟩,⟨(R Z3207 u128 128),Z7490,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5121 u114 114),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u88 Z1637 88),Z5717,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u78 Z2384 78),Z6791,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3498,Z7739,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5325 u62 62) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),Z6126,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2698 120),Z7167,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z277,Z4280,Z277,Z277⟩,⟨(R u121 Z1270 121),(R Z5459 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6361,Z2030,Z2030⟩,⟨(R u121 Z2931 121),Z7401,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4584 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,(R Z5596 u62 62),Z1505,Z1505⟩,⟨Z2219,Z6590,Z2219,Z2219⟩,⟨Z3321,Z7536,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z704 78),(R Z5159 u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1703 65),(R Z5778 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z6871,Z2418,Z2418⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z5355,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6176,Z1939,Z1939⟩,⟨(R u117 Z2739 117),Z7211,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4367 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R (R Z5498 u91 91) u114 114),Z1325,Z1325⟩,⟨(R u121 Z2112 121),Z6412,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7436,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4702 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1543 78),Z5620,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u124 Z2278 124),Z6662,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3376,Z7595,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5208 u87 87) u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1764 u114 114),(R Z5837 u62 62),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u48 Z2459 48),Z6965,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,Z5392,Z1093,Z1093⟩,⟨Z1968,Z6234,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7261,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4428,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨Z2157,Z6506,Z2157,Z2157⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7459,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5086 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u79 Z1589 79),(R Z5670 u62 62),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2336,Z6739,Z2336,Z2336⟩,⟨Z3427,Z7702,Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5236 u87 87),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1808,Z5994,Z1808,Z1808⟩,⟨(R u48 Z2476 48),Z7073,(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u114 114),(R (R Z5286 u87 87) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1854 68),Z6070,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z7131,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),(R Z4200 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5434 u91 91),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2011,Z6320,Z2011,Z2011⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7323,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u78 Z479 78),Z4512,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1474,(R Z5572 u114 114),Z1474,Z1474⟩,⟨Z2187,Z6554,Z2187,Z2187⟩,⟨(R u64 Z3216 64),Z7494,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u78 Z692 78),Z5128,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1644,Z5731,Z1644,Z1644⟩,⟨(R u78 Z2394 78),Z6812,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3527,Z7755,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z5332,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z6134,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7179,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z304,(R Z4306 u62 62),Z304,Z304⟩,⟨(R Z1282 u91 91),(R (R Z5471 u62 62) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2057,Z6368,Z2057,Z2057⟩,⟨(R u121 Z2939 121),Z7406,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1529 78),Z5600,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2228,Z6606,Z2228,Z2228⟩,⟨Z3337,Z7553,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z735 79),Z5167,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1729,(R Z5794 u62 62),Z1729,Z1729⟩,⟨Z2441,Z6904,Z2441,Z2441⟩,⟨Z3578,Z7785,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z5367 u114 114),Z1023,Z1023⟩,⟨Z1949,Z6194,Z1949,Z1949⟩,⟨(R u117 Z2743 117),Z7221,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4380,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1335,Z5509,Z1335,Z1335⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2982 121),Z7440,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z595,(R Z4729 u62 62),Z595,Z595⟩,⟨Z1553,Z5627,Z1553,Z1553⟩,⟨Z2295,Z6676,Z2295,Z2295⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5217 u87 87) u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R Z5868 u62 62),Z1787,Z1787⟩,⟨(R u48 Z2463 48),Z7002,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3883,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u88 Z1104 88),(R (R Z5406 u62 62) u114 114),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1972,Z6258,Z1972,Z1972⟩,⟨(R u117 Z2789 117),Z7269,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4433,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1415,(R Z5540 u62 62),Z1415,Z1415⟩,⟨Z2162,Z6522,Z2162,Z2162⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z5100 u62 62) u91 91),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1609,Z5679,Z1609,Z1609⟩,⟨Z2346,Z6755,Z2346,Z2346⟩,⟨Z3445,Z7718,Z3445,Z3445⟩⟩,⟨⟨Z833,(R Z5242 u87 87),Z833,Z833⟩,⟨Z1816,Z6006,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7077,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R (R Z5302 u87 87) u114 114),Z921,Z921⟩,⟨(R u68 Z1862 68),Z6086,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u123 123),Z7139,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4248 u62 62) u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5442 u91 91),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2021,Z6334,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7358,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4532 u114 114),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1495,Z5580,Z1495,Z1495⟩,⟨Z2196,Z6564,Z2196,Z2196⟩,⟨Z3237,Z7513,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z696 78),Z5137,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,(R Z5752 u62 62),Z1659,Z1659⟩,⟨(R u48 Z2403 48),Z6839,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3538,Z7763,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3791,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z5342,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6146,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2728 53),Z7193,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z330 u87 87),Z4312,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1302,(R (R Z5479 u62 62) u91 91),Z1302,Z1302⟩,⟨(R u120 Z2066 120),Z6380,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2943 121),Z7414,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4644 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,Z5607,Z1533,Z1533⟩,⟨(R Z2239 u123 123),Z6622,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3352,Z7562,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z5181 u62 62) u114 114),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1738,(R Z5806 u114 114),Z1738,Z1738⟩,⟨(R u79 Z2445 79),Z6914,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3585,Z7794,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z5376 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z6206,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z7242,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4400 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1339,(R Z5515 u114 114),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7448,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5062 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1558,(R (R Z5641 u62 62) u114 114),Z1558,Z1558⟩,⟨Z2318,Z6694,Z2318,Z2318⟩,⟨Z3413,Z7609,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z755 79),(R Z5223 u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,Z5962,Z1791,Z1791⟩,⟨(R u48 Z2467 48),Z7027,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3967 u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u88 Z1114 88),(R Z5417 u62 62),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1976,Z6278,Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z7279,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4448 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1433 124),(R Z5545 u114 114),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2169,Z6537,Z2169,Z2169⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7474,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z5105,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u64 Z1616 64),(R Z5693 u114 114),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2350 48),Z6770,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3471,Z7727,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R Z5249 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7086,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5269 u87 87),Z882,Z882⟩,⟨(R u4 Z1834 4),Z6046,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,Z7098,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z193 1),(R Z4181 u62 62),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1127,(R Z5422 u91 91),Z1127,Z1127⟩,⟨Z1995,Z6306,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7288,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z464,Z4466,Z464,Z464⟩,⟨(R Z1441 u91 91),Z5554,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2178,Z6544,Z2178,Z2178⟩,⟨Z3204,Z7481,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z685 78),Z5116,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1627 u24 24),Z5709,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u78 Z2381 78),Z6787,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3491,Z7736,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5319 u91 91),Z942,Z942⟩,⟨(R u53 Z1874 53),Z6112,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7149,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z268 78),Z4261,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1250 57),(R Z5453 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2027,Z6350,Z2027,Z2027⟩,⟨(R u57 Z2927 57),Z7384,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4556,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,Z5590,Z1500,Z1500⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7525,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨(R u78 Z701 78),(R Z5155 u62 62),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1694 65),(R Z5766 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,Z6863,Z2412,Z2412⟩,⟨Z3563,Z7776,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5350 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6162,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z7199,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4362 u62 62) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R Z5487 u91 91),Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7420,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4686 u62 62) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1539,(R Z5615 u62 62),Z1539,Z1539⟩,⟨(R Z2266 u60 60),Z6646,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3372,Z7588,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5202 u87 87) u114 114),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1761 u114 114),(R (R Z5826 u62 62) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2456 48),Z6942,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3594,Z7813,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),(R Z5388 u62 62),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1965,Z6222,Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z7253,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4420,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨Z2149,Z6498,Z2149,Z2149⟩,⟨(R u124 Z3094 124),Z7456,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z631 78),Z5076,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1568,Z5653,Z1568,Z1568⟩,⟨Z2325,Z6728,Z2325,Z2325⟩,⟨Z3422,Z7691,Z3422,Z3422⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R Z5229 u87 87) u114 114),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1802,Z5986,Z1802,Z1802⟩,⟨(R u48 Z2472 48),Z7059,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z5277 u87 87),Z895,Z895⟩,⟨(R u68 Z1848 68),Z6062,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z7119,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4195 u87 87) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u88 Z1219 88),(R Z5430 u91 91),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2007,Z6314,Z2007,Z2007⟩,⟨(R u117 Z2846 117),Z7302,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4491 u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1471,Z5561,Z1471,Z1471⟩,⟨Z2184,Z6549,Z2184,Z2184⟩,⟨(R Z3208 u128 128),Z7491,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z5122,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1638,(R Z5723 u62 62),Z1638,Z1638⟩,⟨Z2391,Z6797,Z2391,Z2391⟩,⟨Z3500,Z7745,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5326 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1891 53),Z6129,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2700 124),Z7168,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z281,Z4295,Z281,Z281⟩,⟨(R u121 Z1271 121),(R (R Z5462 u62 62) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2032 48),Z6362,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2932 121),Z7402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4588,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1511,Z5597,Z1511,Z1511⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨Z3323,Z7540,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z732 79),(R Z5163 u62 62),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,(R Z5781 u62 62),Z1706,Z1706⟩,⟨Z2438,Z6878,Z2438,Z2438⟩,⟨Z3574,Z7782,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3805,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u88 (R u68 Z1013 68) 88),(R Z5357 u114 114),(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨Z1942,Z6178,Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z7212,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4368 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R (R Z5501 u62 62) u91 91),Z1326,Z1326⟩,⟨(R u121 Z2115 121),Z6414,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7437,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4704 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1545 78),(R Z5623 u62 62),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 Z2282 124),Z6664,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3380,Z7597,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5209 u87 87) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5855 u62 62) u114 114),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6986,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3880,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1098 u24 24),(R Z5395 u62 62),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1969,Z6238,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7262,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4429,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1395,(R Z5530 u62 62),Z1395,Z1395⟩,⟨Z2158,Z6510,Z2158,Z2158⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7461,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z5087,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u79 Z1595 79),Z5671,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨Z3428,Z7706,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z790 79),(R Z5238 u87 87),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1813,Z5996,Z1813,Z1813⟩,⟨Z2507,Z7074,Z2507,Z2507⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),(R (R Z5290 u62 62) u87 87),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1857 68),Z6074,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2660 u123 123),Z7134,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z225,(R Z4204 u87 87),Z225,Z225⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5435 u91 91),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2012,Z6322,Z2012,Z2012⟩,⟨(R u120 Z2897 120),Z7327,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z485 78),Z4516,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1475,(R (R Z5575 u62 62) u114 114),Z1475,Z1475⟩,⟨Z2188,Z6557,Z2188,Z2188⟩,⟨(R u64 Z3221 64),Z7495,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u78 Z693 78),Z5130,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u88 Z1646 88),(R Z5738 u114 114),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2395 u112 112),Z6815,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3530,Z7756,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5338 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6136,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z7184,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4307 u62 62),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1288,(R Z5472 u91 91),Z1288,Z1288⟩,⟨(R u120 Z2059 120),Z6370,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2940 121),Z7407,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4614 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1530,(R Z5602 u114 114),Z1530,Z1530⟩,⟨Z2233,Z6610,Z2233,Z2233⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z736 79),(R Z5170 u62 62),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1734,Z5795,Z1734,Z1734⟩,⟨(R u79 Z2442 79),Z6908,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3579,Z7787,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z5368,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,Z6198,Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z7223,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),Z4384,(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1336,Z5511,Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z7441,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4730 u62 62),Z599,Z599⟩,⟨Z1554,(R Z5630 u62 62),Z1554,Z1554⟩,⟨Z2299,Z6678,Z2299,Z2299⟩,⟨Z3386,Z7602,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5220 u62 62) u87 87) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,Z5914,Z1788,Z1788⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7003,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3633,Z7849,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3884,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u88 Z1105 88),(R Z5407 u114 114),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1973,Z6260,Z1973,Z1973⟩,⟨Z2806,Z7274,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z4437,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1417 u60 60),Z5541,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2163,Z6533,Z2163,Z2163⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7468,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z5101 u91 91),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u64 Z1610 64),(R Z5681 u114 114),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2347,Z6758,Z2347,Z2347⟩,⟨Z3446,Z7719,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5245 u62 62) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z6010,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7078,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5305 u62 62) u87 87),Z922,Z922⟩,⟨(R u68 Z1863 68),Z6090,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z7140,Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),(R Z4250 u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R Z5444 u91 91),Z1235,Z1235⟩,⟨Z2022,Z6336,Z2022,Z2022⟩,⟨(R (R u120 Z2906 120) u128 128),Z7363,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4536,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1496,(R Z5586 u62 62),Z1496,Z1496⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R (R Z3258 u123 123) u128 128),Z7515,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z697 78),(R Z5142 u114 114),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u1 Z1663 1),Z5753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2404 48),Z6850,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3539,Z7766,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z5343,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6148,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z7194,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R Z4315 u91 91),Z334,Z334⟩,⟨Z1305,(R Z5480 u91 91),Z1305,Z1305⟩,⟨(R u120 Z2068 120),Z6382,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2944 121),Z7415,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4648,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1534 78),Z5608,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2240 u123 123),Z6630,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3353,Z7578,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z740 79),(R Z5182 u114 114),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1739,(R Z5809 u62 62),Z1739,Z1739⟩,⟨(R u79 Z2446 79),Z6917,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3586,Z7797,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3839,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R Z5380 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6210,Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z7244,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),(R Z4413 u62 62),(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨Z1340,Z5516,Z1340,Z1340⟩,⟨Z2131,Z6442,Z2131,Z2131⟩,⟨(R u57 Z3014 57),Z7449,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5067 u87 87) u114 114),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1560,(R Z5642 u114 114),Z1560,Z1560⟩,⟨Z2320,Z6702,Z2320,Z2320⟩,⟨Z3415,Z7615,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z756 79),(R Z5224 u87 87),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1793,Z5966,Z1793,Z1793⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7038,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3641⟩⟩,⟨⟨⟨Z175,Z4126,Z175,Z175⟩,⟨(R u88 Z1116 88),(R Z5418 u91 91),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1977,Z6282,Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7280,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,Z4452,Z436,Z436⟩,⟨(R u124 Z1435 124),Z5546,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2171,Z6538,Z2171,Z2171⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7475,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z5107,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1618,(R (R Z5696 u62 62) u114 114),Z1618,Z1618⟩,⟨Z2353,Z6773,Z2353,Z2353⟩,⟨Z3472,Z7728,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5252 u87 87) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z6030,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2572,Z7087,Z2572,Z2572⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30782 ok30782)
