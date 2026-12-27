import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s30770 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 783720896249823260) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416069) (lf 1135024762163740748) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 5903651739295679725588) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 95666437472284) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 1135033558256893980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396716465226405969936) (lf 124809334915092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 104466222333974) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1080958476085460997) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 7895990184446622285868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068102) (lf 124809335406672) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1139548161054703836) (lf 882808891795603488) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 102815008776331) (lf 125351037075461) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 9298194936729743179822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 107761535320076) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 14765457464) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 963865983540641820) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 9298185947122674466894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 6789140490831622602772) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 117656804573212) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 124804905287706) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 6493974574551758274586) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1135002771930857479) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568007182266614972436) (lf 9297996777246626889772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384921) (lf 639588119208902668) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 855780697229885476) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454287) (lf 1135020364117164037) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825606689) (lf 7896161325630509187124) (lf 3825606689) (lf 3825606689)) (node (lf 135805189808295) (lf 7231799294908138962958) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522871) (lf 127555966140510) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 954865381221548060) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 9298240002412830916708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 120959030951956) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 8855274911780210950174) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530389) (lf 1022425978204897318) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 101165404979226) (lf 16980549845) (lf 16980549845))) (node (node (lf 963857191877664902) (lf 1080962875541815348) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002839869819446395028) (lf 8855392013067104190508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054815) (lf 990876589812301836) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 104466222465062) (lf 3326223) (lf 3326223))) (node (node (lf 87421577519247) (lf 1026938371845161046) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412128323) (lf 7822347331036307374138) (lf 46734412128323) (lf 46734412128323)) (node (lf 16175145191) (lf 90169483231246) (lf 16175145191) (lf 16175145191)) (node (lf 3260741) (lf 891820484667686980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3539325) (lf 1187973) (lf 1187973)) (node (lf 3020251147) (lf 1035941170838618140) (lf 3020251147) (lf 3020251147)) (node (lf 131405666967695) (lf 1022413881966198798) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 855768601662275606) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 9731956877) (lf 9731956877)) (node (lf 3288703017) (lf 8412670147600688250910) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 16845881438) (lf 52232775720983) (lf 52232775720983)) (node (lf 135256306679992) (lf 118757591285786) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14563877015) (lf 1035930175722176517) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 9297996778346138517550) (lf 101716906541208) (lf 101716906541208)) (node (lf 120960776274080) (lf 7305703363693911605260) (lf 120960776274080) (lf 120960776274080)) (node (lf 3490077) (lf 104465416568880) (lf 3490077) (lf 3490077))) (node (node (lf 10805829785) (lf 1135033558256893957) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 9298194943326812946490) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 108861181181966) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 14765719640) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 927836086473162780) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 1135039055815114828) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 7969687075554907602964) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 98964972404764) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 774706002426953758) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448465) (lf 1022401787874983958) (lf 14027448465) (lf 14027448465)) (node (lf 2023669) (lf 120959030968342) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 810743599364210734) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 7896017206044386557996) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270018969750) (lf 124809066037336) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9335178535360133824700) (lf 12617777184) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102265185853578) (lf 131948912148485) (lf 102265185853578) (lf 102265185853578)) (node (lf 139100905971885) (lf 8486340042399976734772) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074083391570215076) (lf 14765096972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 1556668) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 1135002771930857500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 647243) (lf 8486466160781729382484) (lf 647243) (lf 647243)) (node (lf 16175177901) (lf 91269397528596) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 126450682527749) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7822230222052832739358) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 124807321747488) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7969714100451206758426) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 98961147199493) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 1026915279751970860) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777865) (lf 855765302456254476) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 101166076067876) (lf 3211529) (lf 3211529))) (node (node (lf 52229017165839) (lf 963886877416013908) (lf 52229017165839) (lf 52229017165839)) (node (lf 21475229728) (lf 8412679166894570913844) (lf 21475229728) (lf 21475229728)) (node (lf 9076870067985174806694) (lf 5903651735997144842254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 13154893892) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 1022405085738827788) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574514024582) (lf 954849991481524254) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 963857187447865374) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510599237781) (lf 96763667791920) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 972880883940524058) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797335) (lf 102263507484730) (lf 2214797335) (lf 2214797335)) (node (lf 3422871575) (lf 9298122878036193493036) (lf 3422871575) (lf 3422871575)) (node (lf 6376054863) (lf 6493974566855176880140) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 12752044070) (lf 3277077) (lf 3277077))) (node (node (lf 720663361889681550) (lf 1135024762768031830) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926681079912863791333380) (lf 9298086856935755857978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 101164599672846) (lf 15638257833) (lf 15638257833)) (node (lf 3260743) (lf 13154107460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 11745468587) (lf 1026937269984591900) (lf 11745468587) (lf 11745468587)) (node (lf 8781587041621250719886) (lf 124804099981326) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856689) (lf 6493974572352735019030) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 7583703057) (lf 8412679154799943008286) (lf 7583703057) (lf 7583703057)) (node (lf 52232641372183) (lf 1022425980218163268) (lf 52232641372183) (lf 52232641372183)) (node (lf 134155989614776) (lf 127553684439066) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12416458905) (lf 1080966172666970117) (lf 12416458905) (lf 12416458905)) (node (lf 172627285327898) (lf 1080959575597350958) (lf 172627285327898) (lf 172627285327898)) (node (lf 1876195) (lf 101164465455116) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 108863462883376) (lf 3522847) (lf 3522847))) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1026933971449659468) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 118756785979406) (lf 811083) (lf 811083)) (node (lf 3375445) (lf 15571058792) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1035922479140667420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 8855392031758801862734) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 6051252713483388846100) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 102263641554972) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 8412490003615593103390) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 1022435872735952918) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007219) (lf 891795195900248086) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 954858787440328750) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9297969755648862617644) (lf 12148170915) (lf 12148170915)) (node (lf 12691760790363645214744) (lf 1859804) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 25636487262) (lf 107762877497376) (lf 25636487262) (lf 25636487262))) (node (node (lf 15944730714125) (lf 138547525812300) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 963869282075770932) (lf 138551150198956) (lf 138551150198956)) (node (lf 13208364209916567371814) (lf 5682263785514463297550) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424565) (lf 120959568150598) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 954862082686615580) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8855473099850629562452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399366828) (lf 828743701605318676) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 81605370723245044590043142) (lf 131950455947292) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11142328842871013457934) (lf 8855247890182446678046) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327403610133) (lf 15235022880) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564565) (lf 846766900234190874) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838725143) (lf 954862085975212084) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 7896134299634698403884) (lf 103916265447573) (lf 103916265447573)) (node (lf 190221820510234) (lf 666609716973174796) (lf 190221820510234) (lf 190221820510234)) (node (lf 3326217) (lf 12617809956) (lf 3326217) (lf 3326217))) (node (node (lf 52228882882575) (lf 1035944469373550597) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 9298239976024551850036) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 7231817309306648477710) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375425) (lf 118760007254104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 204807) (lf 3187075) (lf 204807) (lf 204807)) (node (lf 15637749925) (lf 117653516156956) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 124809334849548) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 1026907585519583262) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1134993975838081054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470204565) (lf 103366441852984) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798361) (lf 12617728026) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410069) (lf 954865384510095418) (lf 3825410069) (lf 3825410069)) (node (lf 170427658059798) (lf 9298239971626505338924) (lf 170427658059798) (lf 170427658059798)) (node (lf 14832836769) (lf 720652912501719052) (lf 14832836769) (lf 14832836769)) (node (lf 3227927) (lf 990893084902883376) (lf 3227927) (lf 3227927))) (node (node (lf 855771350710796430) (lf 1035953267547095140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954873085387358340) (lf 8855392020763685584954) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241481) (lf 104463134867470) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 120959567380550) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646745) (lf 95666437472263) (lf 1646745) (lf 1646745)) (node (lf 12550791339) (lf 1026938369496236060) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 7305631311597431685142) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027071633) (lf 954857684640038917) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849681) (lf 8486529181489698734110) (lf 132503030849681) (lf 132503030849681)) (node (lf 12617996332616565440534) (lf 16845930564) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 208915598835820) (lf 91270202834976) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 32437673631771) (lf 1135009369739460666) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 9298086850338686091310) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 120958896668684) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 14765391920) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 86866519113756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 963886874261880908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 127552879132686) (lf 1958125) (lf 1958125)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1138823) (lf 1138823)) (node (lf 6912548903) (lf 837765192095219740) (lf 6912548903) (lf 6912548903)) (node (lf 15638012101) (lf 8855401038958056620110) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 7969714097152671875092) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 116553869918213) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 6641611579735509680158) (lf 103915460010125) (lf 103915460010125)) (node (lf 712787) (lf 1022405086678351898) (lf 712787) (lf 712787)) (node (lf 2023603) (lf 14765178902) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 1035923580733145134) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 7896044227642150830124) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 15571116136) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 14765260832) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 1026933971449659397) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819316910) (lf 7822347327737772490804) (lf 12819316910) (lf 12819316910)) (node (lf 135805324288199) (lf 5903633721598635327502) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 120960776110168) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 1080962874132037660) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 9298185951520720978006) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 972880883537870868) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198713999) (lf 138547525812252) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510351) (lf 7822257243650597011486) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974708232082422267924) (lf 124805576376356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007269) (lf 990888685379911706) (lf 2007269) (lf 2007269))) (node (node (lf 118208171532435) (lf 1026919677798285319) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 9298086849239174463532) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353237) (lf 6493947545257412608012) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 14765293604) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282395) (lf 1135023662652096517) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 1026922976333365306) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 7231844330904412749838) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522881) (lf 1556574) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 138546787221532) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 16845471756) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 127553281785876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1134993975837704197) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8486430102297896402974) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1540195) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580601) (lf 972881983452151834) (lf 16443580601) (lf 16443580601))) (node (node (lf 5973155865) (lf 963872580610506759) (lf 5973155865) (lf 5973155865)) (node (lf 466985) (lf 837765193303277614) (lf 466985) (lf 466985)) (node (lf 120960776274080) (lf 6494001588452941152268) (lf 120960776274080) (lf 120960776274080)) (node (lf 3277083) (lf 103365904941104) (lf 3277083) (lf 3277083))) (node (node (lf 2214846481) (lf 1135032458745249797) (lf 2214846481) (lf 2214846481)) (node (lf 1026937276696404100) (lf 9298122885732774887482) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8855486620552901755048) (lf 990899679691046926) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440975) (lf 120960238469200) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1812045835) (lf 86870478536732) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 1035953265466703900) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 1022424877485293588) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085497268139327664) (lf 87970996813846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 9298194927933650157598) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 124807858077766) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598835820) (lf 96767761055776) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3959660571) (lf 116557158711372) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 8855401021365870575662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 120959030886412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 12617973816) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1026907583170199580) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 1135023662652096588) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 855766402504769556) (lf 1941675) (lf 1941675)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 810742494416699420) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 1035953265466703948) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 6493947549655459119124) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 95660598853639) (lf 10403029131) (lf 10403029131)) (node (lf 11068532859376786292748) (lf 1135039055815114780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448521) (lf 124804502634516) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 120958896750614) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1080958477495304236) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8412499018511429255212) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 124808529166416) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548161054703804) (lf 972880884343177248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 837756402512576650) (lf 125353251864652) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 9298239972726016966702) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 114358605185036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 12348801080) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3506535) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 1026916379263352860) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 9298194954321929224270) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7231862348601457147924) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174300680324) (lf 125351036682245) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707709976289488486540) (lf 6862999530218191224862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 15234973722) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 846764701210902554) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1135002772669693998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716796102272647188) (lf 927836086473424940) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777877) (lf 78074720927756) (lf 1777877) (lf 1777877)) (node (lf 3547567) (lf 990888686051000356) (lf 3547567) (lf 3547567))) (node (node (lf 52229017165851) (lf 1135020364721520718) (lf 52229017165851) (lf 52229017165851)) (node (lf 175925618933792) (lf 8412670159695316156468) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394310) (lf 990874390923231246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 1540190) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 963872580610506780) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 9298240003512342544486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909391) (lf 104463537520660) (lf 909391) (lf 909391))) (node (node (lf 7600770206283894702214) (lf 86870478913566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 9297996769550045495326) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 16845684774) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 104466222366746) (lf 16980549813) (lf 16980549813))) (node (node (lf 963857191810515078) (lf 1135006070465789957) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 8412679162496524402732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778319) (lf 693631314737446924) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 103365233852454) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031895) (lf 1080981567239487574) (lf 105014032031895) (lf 105014032031895)) (node (lf 55531042054213) (lf 7896134307331279798330) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404873) (lf 91268994875406) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 936856480941473860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 3154468899) (lf 1080977167783411740) (lf 3154468899) (lf 3154468899)) (node (lf 113813078204559) (lf 138001461133326) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 7231817313704694988822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 810742494416699397) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 8486457123895660675102) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1556579) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306548920) (lf 120956614590490) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10805780629) (lf 1035930177802911802) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 927837185985052718) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 990888684440387596) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 12752126000) (lf 3522845) (lf 3522845))) (node (node (lf 10805829777) (lf 1135033558861054054) (lf 10805829777) (lf 10805829777)) (node (lf 118211393167559) (lf 9298239979323086733370) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 990906276760911886) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 14496284760) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 125906229469349) (lf 954857684640038940) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 7896161339924160348238) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 990876590349172756) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 98965106622492) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 7600833264370896437278) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595473) (lf 1022405086409916438) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056437) (lf 104463671738390) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 12013723795) (lf 12013723795)) (node (lf 483379) (lf 8412526040109193527340) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 15235481688) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 25636487262) (lf 120959031050272) (lf 25636487262) (lf 25636487262))) (node (node (lf 102264984453258) (lf 131950321729612) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916332548268) (lf 8855274923874838855732) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892455) (lf 9396011020) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 120959433932868) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487942) (lf 837768490630152220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 8855401042256591503444) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 846773496901402644) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863667727) (lf 126452763508764) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 7896017198347805163550) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369429) (lf 138001461280800) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 990879889286758426) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250813060) (lf 98964972601396) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 1080958476085723180) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777817) (lf 7231790286609372577804) (lf 1777817) (lf 1777817)) (node (lf 3227913) (lf 104466222448676) (lf 3227913) (lf 3227913))) (node (node (lf 17044242358287) (lf 963886877550231636) (lf 17044242358287) (lf 17044242358287)) (node (lf 175925618933792) (lf 8855401024664405458996) (lf 175925618933792) (lf 175925618933792)) (node (lf 1908841) (lf 6493947546356924235790) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 108864402604102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 1135009369000722460) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 891794096388620308) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 963857190602063902) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 1026907583170576414) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 11811971120) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 120958896783386) (lf 2023655) (lf 2023655))) (node (node (lf 3825410071) (lf 102263641702458) (lf 3825410071) (lf 3825410071)) (node (lf 170428060811302) (lf 8486529189186280128556) (lf 170428060811302) (lf 170428060811302)) (node (lf 6376054815) (lf 846764700271378444) (lf 6376054815) (lf 6376054815)) (node (lf 3326229) (lf 107763280150566) (lf 3326229) (lf 3326229))) (node (node (lf 855771900802187414) (lf 1135024762163740679) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926681115941660810297348) (lf 7896161328929044070458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 103363623239694) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 990906280519008326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 11611234467) (lf 1035944469373550620) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074416656526) (lf 15234875406) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057660081) (lf 846764700942467094) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 94563100622853) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 8486466131094915432478) (lf 97318524526737) (lf 97318524526737)) (node (lf 12617996333166656897094) (lf 1022431477776384068) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2072827) (lf 990882088712699936) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 14563942553) (lf 14563942553)) (node (lf 1414162721943142426) (lf 1135002771931103278) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892579) (lf 104466222252044) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 114361021104176) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 774706000279355420) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1035941170838618188) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 120955809284110) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 15570108510) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1080958476085461020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 9298113889528636407886) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 6493974571253223391252) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 5100503045) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 8486276979910565527582) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 124809334931478) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 936831192174034966) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 963865986695086126) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 837764093791649836) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854838808) (lf 2056412) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 25636487262) (lf 114359947362336) (lf 25636487262) (lf 25636487262))) (node (node (lf 18143888187405) (lf 954876379626373198) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135011022429913260) (lf 1035926877187440692) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13208364209366475784230) (lf 5903624714399380570126) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3473717) (lf 13289095238) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 963869282075574300) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 9298239993616737894484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 138546786828293) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328842871013425166) (lf 9297969747952281223198) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12544308436063486623812) (lf 16845635616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 738675007592628250) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 954862082686615559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8412643133699505373228) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221820444698) (lf 81373255860236) (lf 190221820444698) (lf 190221820444698)) (node (lf 3195149) (lf 12752027684) (lf 3195149) (lf 3195149))) (node (node (lf 10551960966121102983190) (lf 1035944471454072916) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 13624713411) (lf 927843783054819386) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 84671925010446) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 14497071192) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598023) (lf 3219847) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 125351037075484) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 124803965763596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 120956211937300) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 1035914784640122910) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 7822347315643144585246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406084) (lf 15235219512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798329) (lf 882809990904578074) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893717) (lf 954865384644313146) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 810743595539005486) (lf 1515577) (lf 1515577)) (node (lf 14832771233) (lf 87970325725196) (lf 14832771233) (lf 14832771233)) (node (lf 3277079) (lf 101166881374256) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 9298113878533520130106) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 12751847438) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 14765572166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646761) (lf 138547525812229) (lf 1646761) (lf 1646761)) (node (lf 11745452171) (lf 1035945568885194780) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 103364025933844) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 7969714098252183502870) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202705) (lf 954857687928700972) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 8855464062964560855070) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 1022431477910601798) (lf 119311441748167) (lf 119311441748167)) (node (lf 208915598835820) (lf 846773497706709024) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2080612379) (lf 113254932774917) (lf 2080612379) (lf 2080612379)) (node (lf 105016045559963) (lf 7896161322331974303790) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328477483045) (lf 103363489021964) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326241) (lf 11811930160) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 927828389891653660) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1026937269984591948) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 5682272796012252938260) (lf 1941731) (lf 1941731)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 95662612267036) (lf 6912598055) (lf 6912598055)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 990879888884105236) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 116557158711324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 6862972508620426952734) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 124807187480602) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 10067099670) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 1080959577006932014) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 8412553061706957799468) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 16846225512) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 10738188320) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305586188) (lf 1026933973664432206) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819316894) (lf 7896134304032744914996) (lf 12819316894) (lf 12819316894)) (node (lf 135805324288167) (lf 6493929531958414721038) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 118759873036376) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 1135006070465789980) (lf 3825541157) (lf 3825541157)) (node (lf 12248998395249496195084) (lf 8855473100950141190230) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584210991) (lf 120958896734228) (lf 7584210991) (lf 7584210991))) (node (node (lf 113810124955787) (lf 774706006386376734) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 7896044219945569435678) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308434414017740820) (lf 15235055652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007253) (lf 96767358402586) (lf 2007253) (lf 2007253))) (node (node (lf 711652314142883974) (lf 1035926877187244037) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16913244372) (lf 846761401736445964) (lf 16913244372) (lf 16913244372)) (node (lf 3211535) (lf 11006623780) (lf 3211535) (lf 3211535))) (node (node (lf 88521357582479) (lf 1135023663256404052) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161633475) (lf 1035930175722324026) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960214593576) (lf 990879888481452046) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3547567) (lf 15570813032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3441021) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 954876376337989660) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300559) (lf 1022399588314824718) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 5903651740395191353366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1134993976442454046) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 8855364983772758523934) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834291348) (lf 2056380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443449529) (lf 104463940173850) (lf 16443449529) (lf 16443449529))) (node (node (lf 10268893333) (lf 963872583899070522) (lf 10268893333) (lf 10268893333)) (node (lf 466969) (lf 7896044228741662457902) (lf 466969) (lf 466969)) (node (lf 14765719712) (lf 846767998806310924) (lf 14765719712) (lf 14765719712)) (node (lf 3375389) (lf 12617908272) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 1135032459349426276) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 8486529196882861523002) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 882783598598979598) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 14765654096) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812062219) (lf 94560953008133) (lf 1812062219) (lf 1812062219)) (node (lf 26941055082509) (lf 1080989262411497500) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1022425976996937748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 7305658333195195957270) (lf 958563) (lf 958563))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 5570207763) (lf 5570207763)) (node (lf 8855234388183685070992) (lf 9298239963929923944478) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 15235334214) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598835820) (lf 990893083829141536) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3959676955) (lf 116553870311431) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029082) (lf 9298122879135705120814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598382910851810972958756) (lf 104463000649740) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162407) (lf 12752191544) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 1035914782559158300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1026938369496236108) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 7305586274501646270484) (lf 1958115) (lf 1958115)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 837764092583575580) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 1135032458745249868) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 846761402273316884) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 95666571690012) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 6641602572536254922782) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178595529) (lf 15234924564) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 103364160110614) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1135001672419213317) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 9297942734051098345516) (lf 434227) (lf 434227)) (node (lf 1108004270019068054) (lf 15235416144) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548161054572732) (lf 120958896832544) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86871821664394) (lf 126450682920965) (lf 86871821664394) (lf 86871821664394)) (node (lf 139100906021045) (lf 837768491838160948) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 118756651761676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 127555697705016) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3539303) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 1035923578652311580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302231115) (lf 9298239990318203011150) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 90169885884436) (lf 16175177957) (lf 16175177957))) (node (node (lf 94567463469188) (lf 125353251864604) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 810734799445983262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 963886882651390098) (lf 16845586458) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 855771900465643546) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 837768490630152197) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716797751741415444) (lf 954857684640301100) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564368585) (lf 6493920523659648335884) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 18144022421519) (lf 1135020364855738446) (lf 18144022421519) (lf 18144022421519)) (node (lf 21475295280) (lf 8855392017465150701620) (lf 21475295280) (lf 21475295280)) (node (lf 9076870068535266394278) (lf 675618015739559950) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 15570796648) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 1026922976333217820) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1022398488668962828) (lf 1695823) (lf 1695823)) (node (lf 909359) (lf 12751896596) (lf 909359) (lf 909359))) (node (node (lf 7600842263877932630150) (lf 927828393717252126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 927828389892030494) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 104465416609840) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 882808891392950298) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1135006071070359604) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 8486466138791496826924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6375989279) (lf 84671790792716) (lf 6375989279) (lf 6375989279)) (node (lf 3195157) (lf 12617826342) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 1080981567373705302) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042086981) (lf 8486430117691059191866) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 855780695753490446) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162439) (lf 120959433162820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 3383707) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416656582) (lf 1022431474152505358) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507191877809) (lf 7305604289999667413014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 11879456911) (lf 11879456911)) (node (lf 3288702993) (lf 8855392005370522796062) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 1859774) (lf 52232641470487) (lf 52232641470487)) (node (lf 1108019664322756792) (lf 14765211674) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12416393365) (lf 1035930175722176519) (lf 12416393365) (lf 12416393365)) (node (lf 172627285393450) (lf 954858784151928878) (lf 172627285393450) (lf 172627285393450)) (node (lf 827491) (lf 96766418878476) (lf 827491) (lf 827491)) (node (lf 3408159) (lf 107763951239216) (lf 3408159) (lf 3408159))) (node (node (lf 88521290481808) (lf 1135033558995271782) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 954876376337989708) (lf 127007486189767) (lf 127007486189767)) (node (lf 909387) (lf 114358739402766) (lf 909387) (lf 909387)) (node (lf 3260753) (lf 127558113624158) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 963864884028997660) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 8412670173988967317582) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 693635712783958036) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 102258473926661) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 7822194193255813709854) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948553) (lf 138001461198870) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 12751912982) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 95666437718062) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 8486313016404165951532) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 3129454) (lf 104464342827040) (lf 3129454) (lf 3129454))) (node (node (lf 18143888236565) (lf 138546787221509) (lf 18143888236565) (lf 18143888236565)) (node (lf 1135011022429913260) (lf 927840484519936052) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 127552744914956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 107764756758596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 98961147199516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 9298122900026426048596) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 990888684977258516) (lf 15906676909) (lf 15906676909))) (node (node (lf 81604190059559036492267526) (lf 126452897726492) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142049619144025096206) (lf 8412526032412612132894) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 46734814781461) (lf 124809335013408) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 720660609083113498) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 927840488210939956) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1135001672419475500) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376022043) (lf 7969660049559096819724) (lf 6376022043) (lf 6376022043)) (node (lf 3260681) (lf 120958896865316) (lf 3260681) (lf 3260681))) (node (node (lf 52228882915351) (lf 1026937272199315540) (lf 52228882915351) (lf 52228882915351)) (node (lf 1597507) (lf 9298122882434240004148) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 846761401870663694) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 114361960742992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 113254932774940) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 124807187365900) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194287) (lf 936830092662407188) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 963857190736281630) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1035914782559535134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330671253) (lf 15235153968) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 103364428546074) (lf 2023639) (lf 2023639))) (node (node (lf 5972893719) (lf 927843786880041018) (lf 5972893719) (lf 5972893719)) (node (lf 170428060811286) (lf 8855464070661142249516) (lf 170428060811286) (lf 170428060811286)) (node (lf 6375989279) (lf 855771899526119436) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 120957419896870) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802187406) (lf 1135024762902249558) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125908377182403) (lf 8412670162993851039802) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789388489) (lf 12617629710) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 114362497499206) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 1080980466318344220) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416623758) (lf 16845488142) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132506789224625) (lf 855771900197208086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940557) (lf 94566926090284) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8855401012569777553438) (lf 132503030849709) (lf 132503030849709)) (node (lf 12617996333166656897046) (lf 124807723860036) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2056379) (lf 90170691190816) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 1080966174210916410) (lf 14564139161) (lf 14564139161)) (node (lf 1414162721943142426) (lf 7822347324439237607470) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859779) (lf 882808890453426188) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 118759067680816) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 810734797835190300) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1080977167783411788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 14765113358) (lf 614443) (lf 614443)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1135001672419213340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 8412679181188222074958) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 846764700808249364) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 9060319260) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 8855211861385427648542) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 124804636852246) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 963865986829303854) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 7600896322462261133356) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205720621080) (lf 1859678) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3195139) (lf 118757993938976) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 963883575726948357) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 138551150149804) (lf 1080962874132234292) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407277777095) (lf 666610816484802574) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 114361826525264) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 1026919677798285340) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 8486529212276024311894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 104466222317588) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938927759) (lf 138547391594524) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 837756397210255390) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544182333624451366932) (lf 1022408385884373028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 91269800181786) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 963869285229969460) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 8486430109994477797420) (lf 134702591025317) (lf 134702591025317)) (node (lf 190221015138330) (lf 855766401967898636) (lf 190221015138330) (lf 190221015138330)) (node (lf 3244301) (lf 990899681167441956) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615255) (lf 1080980466318344197) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161584323) (lf 954865381221695546) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 6493974567954688507918) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440961) (lf 14765506654) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 126450682920988) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465358) (lf 9396051980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 14765162516) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1035914782559158279) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 7896134291938117009438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117540287063797563540) (lf 16845832248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577667257) (lf 891817190159335450) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825475609) (lf 963872580610506757) (lf 3825475609) (lf 3825475609)) (node (lf 466997) (lf 7896017207143898185774) (lf 466997) (lf 466997)) (node (lf 14564335777) (lf 846766899294666764) (lf 14564335777) (lf 14564335777)) (node (lf 3326231) (lf 104466222546992) (lf 3326231) (lf 3326231))) (node (node (lf 2214846493) (lf 1080989262411497477) (lf 2214846493) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 8486466146488078221370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145161) (lf 7305793436785970806798) (lf 16175145161) (lf 16175145161)) (node (lf 3490125) (lf 13288325190) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379454317793767374980) (lf 86863432089605) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1080981565829988380) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 124807187431444) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 990879889018322966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 963864887183458348) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 9298185920734395400222) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502392436) (lf 855780696961450016) (lf 25502392436) (lf 25502392436))) (node (node (lf 1946378259) (lf 113258623778892) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 8855392014166615818286) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 12617613324) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 104466222612536) (lf 3178789) (lf 3178789))) (node (node (lf 29140078338083) (lf 954849988058529820) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466157489704943750) (lf 1035944469373550668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 5903633724897170210836) (lf 2056429) (lf 2056429)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 927837185984806940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 8486529207877977800782) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 720657310548230164) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 116553869918215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 783713201681711134) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 138001461231642) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 127553416003606) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 1135002771930857477) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530148) (lf 8486340038001930223660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777879) (lf 5903597691702104670220) (lf 1777879) (lf 1777879)) (node (lf 3416479) (lf 127554087092256) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1026933973798649934) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 8412643138097551884340) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 846759202847375374) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 14497054808) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 102259682131996) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 9298194958719975735382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909415) (lf 103364025892884) (lf 909415) (lf 909415))) (node (node (lf 113811198697611) (lf 783713205641134110) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524477583) (lf 8412553054010376405022) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486509076) (lf 16845668388) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007221) (lf 990893083426488346) (lf 2007221) (lf 2007221))) (node (node (lf 7895918115861830975622) (lf 1035926879268028468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 8412670155297269645356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054863) (lf 855768600991186956) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 846773498109362214) (lf 3244303) (lf 3244303))) (node (node (lf 105014166282391) (lf 1135023663390621780) (lf 105014166282391) (lf 105014166282391)) (node (lf 8338874188302428700867) (lf 1080966172667117626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 720654012013346830) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384583) (lf 3473789) (lf 1384583) (lf 1384583)) (node (lf 3020251171) (lf 963883575726948380) (lf 3020251171) (lf 3020251171)) (node (lf 131405666967751) (lf 1022401787338113038) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225344864161882050265136) (lf 6493947550754970746902) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436088337) (lf 1134993975837704199) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 9298086841542593069086) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 12751495262) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 12751945754) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805780631) (lf 1026922976333217797) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 8486340039101441851438) (lf 12416622761) (lf 12416622761)) (node (lf 14765654176) (lf 91268860657676) (lf 14765654176) (lf 14765654176)) (node (lf 3440925) (lf 882809992380973104) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 1080990361923141637) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 9298185936127558189114) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 107761669537806) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 13959413840) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033287691) (lf 94567060045852) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 1135032458745249820) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901283135817486237712) (lf 1022431474555158548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 855780696290361366) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 1035922479140667397) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 783720898263105580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 16845946950) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 101165807632416) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85231410240267290920763402) (lf 117656670355532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150619963546) (lf 9298185929530488422446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 12751831052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 107764488110136) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 1080950779503951900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1035945568885194828) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7969669061156398088212) (lf 2056431) (lf 2056431)) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 94563100622876) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1135033558256894028) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 855768601528057876) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 98959536390149) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 6862963501421172195358) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16174948559) (lf 16845537300) (lf 16174948559) (lf 16174948559)) (node (lf 1666395640378834994) (lf 12617695254) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 14161191059) (lf 1135001673023848492) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 810742496027377708) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 16846028880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548160517701820) (lf 103364831199264) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102265185853586) (lf 126452763508812) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021037) (lf 7896044232040197341236) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003056068993060733092) (lf 120955675066380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 14765506748) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1080959575597105180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 630859) (lf 8412679184486756958292) (lf 630859) (lf 630859)) (node (lf 16980517101) (lf 846767999343181844) (lf 16980517101) (lf 16980517101))) (node (node (lf 94567664820356) (lf 125353386082332) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707709976289488437388) (lf 7600869293167915466782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 124807187529760) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 7231844337501482516506) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230218758660702340) (lf 837768495663366196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 963864884029259820) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564368537) (lf 846758103201513484) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 7231952429390097743908) (lf 3178761) (lf 3178761))) (node (node (lf 52229017165847) (lf 963886874261880837) (lf 52229017165847) (lf 52229017165847)) (node (lf 21475295264) (lf 9298113875234985246772) (lf 21475295264) (lf 21475295264)) (node (lf 9076843046387410583718) (lf 82472901722126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 107764890976324) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1035930175722176540) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 1022401787203895308) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449731119) (lf 990899680093700116) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574581174406) (lf 954849991347306526) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 954849988058906654) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510599237829) (lf 1022431476434206768) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443547829) (lf 936852086921494554) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 102259682131973) (lf 1677910037) (lf 1677910037)) (node (lf 3825524759) (lf 8855401020266358947884) (lf 3825524759) (lf 3825524759)) (node (lf 778271) (lf 6051252709085342334988) (lf 778271) (lf 778271)) (node (lf 3227925) (lf 120959031099430) (lf 3227925) (lf 3227925))) (node (node (lf 105014031999119) (lf 1135024762163740677) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 8855364999165921312826) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 96766553096206) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 14765555780) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 3154468875) (lf 963886874261880860) (lf 3154468875) (lf 3154468875)) (node (lf 936862535504150670) (lf 124809334865934) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856721) (lf 84672461881366) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 837764092583575557) (lf 14026940559) (lf 14026940559)) (node (lf 7583703085) (lf 9298113863140357341214) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 2056382) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255501242552) (lf 10335535130) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14563877013) (lf 1035930177937129530) (lf 14563877013) (lf 14563877013)) (node (lf 172627285393434) (lf 963865983540887598) (lf 172627285393434) (lf 172627285393434)) (node (lf 843875) (lf 7231952416195958210572) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 891809489551409200) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 1135039055815114757) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 963883575726948428) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 972855591146553358) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 1802334) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1026915279751708700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 8486457150283939741774) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 102263507337244) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 7895981169550786134046) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948497) (lf 1022425977131155478) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 990899680227917846) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 927837189676056622) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8855247897879028072492) (lf 12550840499) (lf 12550840499)) (node (lf 12691760790363645214744) (lf 15235514462) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3129438) (lf 12751994912) (lf 3129438) (lf 3129438))) (node (node (lf 18143888236557) (lf 138547391594572) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150198964) (lf 954862082686812212) (lf 138551150198964) (lf 138551150198964)) (node (lf 13208364209916567371846) (lf 5534689832924518449166) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375413) (lf 13154877508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 927840484519739420) (lf 1384489) (lf 1384489)) (node (lf 113263322349706) (lf 8486529211176512684116) (lf 113263322349706) (lf 113263322349706)) (node (lf 16980484269) (lf 96766955749396) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370651179753903570950) (lf 131950321729564) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11142328842871013457958) (lf 8486313008707584557086) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48933972254741) (lf 124805307940896) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 954862082686615557) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447589) (lf 7822347323339725979692) (lf 103916265447589) (lf 103916265447589)) (node (lf 190221820510282) (lf 990873291277369356) (lf 190221820510282) (lf 190221820510282)) (node (lf 3293449) (lf 103365099634724) (lf 3293449) (lf 3293449))) (node (node (lf 52228882915343) (lf 1026937269984591879) (lf 52228882915343) (lf 52228882915343)) (node (lf 4765294659) (lf 9298194940028278063156) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 855768601125404686) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 13960200272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 116553870311452) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 124807321583628) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040911055) (lf 114359142055956) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 1026907585385365534) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1080950779504328734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206549) (lf 16845766704) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 1044938477978583066) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 954865381221548037) (lf 2214797333) (lf 2214797333)) (node (lf 170428060712982) (lf 9298185928430976794668) (lf 170428060712982) (lf 170428060712982)) (node (lf 14832836817) (lf 7969714092754625363980) (lf 14832836817) (lf 14832836817)) (node (lf 3211543) (lf 14765309990) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802154638) (lf 1035953265466703877) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125908377215173) (lf 8486457139288823463994) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 120959030902798) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 972886377472131142) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 1135023662652096540) (lf 11611234443) (lf 11611234443)) (node (lf 1071970524325265550) (lf 1022401787740766228) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919587536) (lf 7231844335302459260950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879587985) (lf 927836090164428844) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 9298122870339612098590) (lf 132503030849705) (lf 132503030849705)) (node (lf 12617969311018801217558) (lf 15235317828) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 846768000148488224) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1135009369605242938) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 7896134300734210031662) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 972880883000999948) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 120958090985520) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 837756396002066460) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1135020364117164108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164704931299370) (lf 9530228750) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 810743593928343580) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 8486466157483194499150) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 855771900062990356) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 113258757996572) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 9297933719155262193694) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 16845553686) (lf 696403) (lf 696403)) (node (lf 2023635) (lf 120956346155030) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 1026916381478387758) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 7822257251347178405932) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 2056286) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 120957017243680) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635340) (lf 963883579015348302) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911243935) (lf 1135006070465986612) (lf 105015911243935) (lf 105015911243935)) (node (lf 131407277777063) (lf 81373390077966) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 13960183888) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 1035926877187244060) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162573) (lf 8855464093750886432854) (lf 59928820162573) (lf 59928820162573)) (node (lf 925807) (lf 882808890990297108) (lf 925807) (lf 925807))) (node (node (lf 113810124972175) (lf 138546786828295) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155307) (lf 7600896314765679738910) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308436063486623764) (lf 1022424878559035428) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072821) (lf 855780696558796826) (lf 2072821) (lf 2072821))) (node (node (lf 118208171548823) (lf 1026919680013271092) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 8855364991469339918380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558297153620230170) (lf 82472767504396) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326221) (lf 120957285679140) (lf 3326221) (lf 3326221))) (node (node (lf 88521357615247) (lf 1080980467727859796) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 963872580610654266) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 855771899660337166) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473729) (lf 1802430) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 131948912148508) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 15234859020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 9932881940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1080950781048127518) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 8412643126002923978782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406036) (lf 15235514556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580633) (lf 936853186433122330) (lf 16443580633) (lf 16443580633))) (node (node (lf 5972959257) (lf 963872583764852794) (lf 5972959257) (lf 5972959257)) (node (lf 3825639465) (lf 9297969756748374245422) (lf 3825639465) (lf 3825639465)) (node (lf 14765719760) (lf 90169349013516) (lf 14765719760) (lf 14765719760)) (node (lf 3195163) (lf 120958896963632) (lf 3195163) (lf 3195163))) (node (node (lf 2214846489) (lf 1080989263820882020) (lf 2214846489) (lf 2214846489)) (node (lf 1026937276495052932) (lf 8855401027962940342330) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145129) (lf 7674728318260832927758) (lf 16175145129) (lf 16175145129)) (node (lf 3539277) (lf 972891875030270032) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1006739467) (lf 86863432089607) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 1135024762163740700) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418185) (lf 124807321649172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367650955440) (lf 720658410059857942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 1026915279751708677) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 8855473070163815612446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 124809335324742) (lf 135804250415303) (lf 135804250415303)) (node (lf 25502392428) (lf 990888685782564896) (lf 25502392428) (lf 25502392428))) (node (node (lf 1946378251) (lf 116553870311429) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 8486466139891008454702) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 972881982512627724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 120958897029176) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 963857187447488540) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1080980466318344268) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 6789077440436839301140) (lf 1941707) (lf 1941707)) (lf 3178841)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 954858784151683100) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 8855464089352839921742) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 87970862596116) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136398098436) (lf 116557292929052) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 7600842271570151194654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 124809334964250) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 6051252716781923729434) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237060) (lf 1135002772535476270) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716797751741530132) (lf 8855274919476792344620) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 6493893502061884063756) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251))) (node (node (lf 18144022454295) (lf 1035941170838618117) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819218590) (lf 8855364995867386429492) (lf 12819218590) (lf 12819218590)) (node (lf 131407143297191) (lf 855766402102116366) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 1802428) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3506545) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 927843783054671900) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 9298239994716249522262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 12617678868) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198828687) (lf 810734803405406238) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 8486340030305348829214) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530437) (lf 138001461329958) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549861) (lf 828747000140202010) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 1080962874132037637) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 8486457131592242069548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778327) (lf 7969687071156861091852) (lf 778327) (lf 778327)) (node (lf 3260687) (lf 101166210285606) (lf 3260687) (lf 3260687))) (node (node (lf 105014166282383) (lf 1026938371710943318) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 1135009369000869946) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 87970459942926) (lf 15638257893) (lf 15638257893)) (node (lf 3227973) (lf 990900782826569796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 3506557) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 1026933971449659420) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 1022405085873045518) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 846761402407534614) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1134993976576671774) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 7896161313535881281566) (lf 7583703087) (lf 7583703087)) (node (lf 52232775721031) (lf 15235268702) (lf 52232775721031) (lf 52232775721031)) (node (lf 135256306680024) (lf 114359544709146) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12416393367) (lf 1026922978548154426) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 8855274920576303972398) (lf 12416622745) (lf 12416622745)) (node (lf 14497218720) (lf 846773496364531724) (lf 14497218720) (lf 14497218720)) (node (lf 3473693) (lf 120959031181360) (lf 3473693) (lf 3473693))) (node (node (lf 10625473221738958618640) (lf 1080990363332509798) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98530627489893313900199942) (lf 8855473085556978401338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 990900779202691086) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 120960775340120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2885902347) (lf 95660598853637) (lf 2885902347) (lf 2885902347)) (node (lf 11068262641749675245580) (lf 1080990361923141660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396716465226540187664) (lf 1022435872601735188) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 96767089967126) (lf 958515) (lf 958515))) (node (node (lf 5570224147) (lf 1035922481221517356) (lf 5570224147) (lf 5570224147)) (node (lf 1080961229026295952) (lf 7822203208151649861676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 1022435876628267088) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 104466222415904) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008776339) (lf 117656804573260) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224218816401005428890) (lf 8855473078959908634670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 990899679556829196) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 120958627856440) (lf 3391789) (lf 3391789))) (node (node (lf 88255274414894044227608580) (lf 1134993975837704220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 1080981565829988428) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 82473304375316) (lf 1958091) (lf 1958091)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p30770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c25383b119fa011c68984cd190e054c601c0550e5a20cc3fe8514904f31646838cf1086a300c8b290fe8eef341c01f803919e2316421a898283ff1a4c2fe868b0caa19c433786df04a603cc20d816d1a3645b413c8295051e316465e8031047a45bc2dd882710a61ddc0ff831906c145be1ff840519fa33c4027803f00e945b63768390a2d718242fe907900ea45a602482d6a2cf01040188077019a02b40fe873d0ef321343bc51598d3617f4376868b0b9645643388585051e0e328b2cff70749458e435914322612f760b6807483131bb45ee8a7d02f232943768bdd14fa05e40c38ce7038620240c48c38901314fc24c85311012203c8b0c7ab10da0da48afc5e70e25062634e869322bd061e0c48021030d457e28e8504a2bb150c60d515b852a0e428acc69b0d261af42e586e1065e16128abc3eb0a3e140c0ae855ea0af0bb432682d28297052c0ac84ec89b7400c356905689ab135434784daa2ab0ee41d884d2a2a7188437b5025861605ec812853122a31eb43dd880aa1471bac851514f909e1fc28a6c80f0fb9452e0b6825301e601d28a4c17920a9451e3dd87aca28b1e7c8a1c83d104142b62f790ad0f51450616d82b0a27f0fac2d1513d90c61c3289dd04110a944e637687030d220de289bc617218542c62b390b0a26b18f4385513382620d42898c3dd0b1d44be04b83c5088140de20c80748e0f1bb438287070d2240da849d09300a944b624c84eca237145c88d511d8c6e4472895c7250e1544a63268674a24f20bc2f7471d8e3a215a855c4730cbd1c9643188670e4a1c7442a8803215644962ef86f6a18f109c30f90c6a2471aac82d512184e2183288fc0bf08d5447682c870aa20f441c3f8511b89361412400c8651001446629991178bca1c2a88ac85710b21eca82cc86310ce1c9438e885510064162889c1090285444631b870aa21f1b0426b510d893a127c016510b816e0bda17ec25505ed0be617e806b05f1142630f91028a07142434b8502a21319143865107909e21a2882c42d085600b2881c6f1220342e487fc63d0e1943f62b38592a1f715ac32783eb0d9e16a287cc61f0df71ab437d50f7849609142c2482b900220ac29786810bdd43d6392882b0bdd43ce37c85ef10aa219441550f18faa203c3c24ff19fe21c4a390c721101143be30f90ed8a8643ac37888550e4a218c81650eb8a8610a4321867d0e1643a681e852ea1cf216440150e58e1640f681e8802a1c700a40c250e181220eec088802ca1bf0e1c317829ea1bb0b9c32d50dba16a21a286cc56d0ade00b286bc5490e15435642e87d3907a1f4a869c61708e6109404b843ea1a311c423550cf90ae216441b50cd86b60d3c0a483aaa1973fd441a50c9884e431e433871d1006218c39288550de219f429750c58c6e1c32861c2e70cbd43062b486bf0c56161285fcf0f1c8a064c6be50bd817e09c41cb82d2a17715a4316907aa173426c43150af84b642ba85bc78b216b213c40f50b384b60b74157482d905a17ba858c3dd0b251fce410883d0fe542be16d871321320aba856c83d105d42ae297867d0de942a61858364a14f0994185836ca14b125427550a38a721b0438050a18a5e427e21f880110ca1f3284ec8012137219442a478d907a1e3284cc78d107a21aa84bc2250ca208a284ac04d044a1944830509390661cb22cbc3b107dd0afe0268597057e089a1a2c03d048a07a4109433b86761a441a250918e8a214c3b6508f820e0414353508d861e0de2845c03b0d761af40955089881e117424850878076059403a50858b3a104c83950838ad6167c306508183d2084283fc6bd067d41f62b4856d07a541ee376826d0c1941be134906ea0e701348395079809a092403a50778206048a83ac10302ca048a839c22900560fc2838c16903c941be32882d09e3b013c20980749e273c7432b8f12a0db0a54180506b8dda0e6a834c32f06c1419e0818333024541961b98182814300e4050506390a61dda82fc04d20bd4186122804d03d208a282fc229002a01d282ec04d048e08aa3e2c8510f89416e39288550df1416629885330cfa415e2ef86f8a0ab0dac3428534a0a703ac051505183f21c7a827c6eb0c561afc381504d883a01d2825c68706ca211442787a6a093148c2ad5047820204a238fc3c50d62025c2b2857d102a1c7c822c7810fa240642f68440a087194c237504190ca1e8a81fd01d0e1940f638e8866a047218c43387250e3a21543d286f50cfe408a81dc3911f1140663119018a02b1594359861d202940e61aa83a6a06f17e41bc5035861e0d0a819c1cb05820722818c5690b0540be3a8884d0e7940b6321870aa05705c4814c25f06d11ee643783a90e471c8c3dc5027882e1b7a812c17b06d906ce09881b2a0471bdc2f08364a0431abc80fc6210de5404e1b3867f20254076433901b90b21e9280cc0970509405e1838364a02b07e42be4f8b878a3e2a809c3690bc21bca808c80110061c9438e885510ce1bc42ed870aa01f1ce442887dea01b1c3c433871d1006109c311900b0d0214ba805c64504b6402638690078bde219c416c8591059401618a8228a007125c29750018762103435c86bb07a93ffe0bd83689ffb0b6c3228ffb874a3fe63868ff78f623fd643288629fe71b043844ff18e4221b27f7c097032d3fb6034806f0601) (ReplayFast.packedGroup 6 0x164c36f851d0ee620aa2c9c7d90436164a3bbc6430cde11c44c784250eee114c3eecff10fb920ae286851d0a46272485289ba8eef0f6c3ec86df0b4614743bb47d98d961b343bbc9e30ee70f744e445158ad21452345c81f109e1f6228ac6b90b96160a0c4c60903121ddc28a803d007220ac3458039007e1dcc4c7482b8a2a00e401f87770b82062430c86ab10561dcc88189869057062428a8039007a1ddc304868b8cda0a8401d803f0b82159434e86ed0d1620ac30d89c112de278c483842704be18f42f7882f107a201c2438915134626ec2a1900293a7146428049c18c3600ec01f85ab0aca1a74376868b0d56248c48a89c092eb20f440b482b930e25244c788ed0c7a097c30c86ab090e25d42a1842920b620aa4e0c95111e625e44d9825f0c7a109c87949238d5618642b283c51949245629184d88ee7341c678843518b11cb637682c107391cae31e858e8de3213439580548d3f1f9c0ef87af0ee51a4e23f916f00a9145664b868b13821ddc2eb85fd0e5a19d40c48923122a17042d5869f0caa145436e869300ea059c37885fd0cea45ac17689d28de31aac30c8565068207cc37885788ff72054427885a8d270bd4376839119b51456683868b0d26461465980dd0dc63434203815708fe1f8c42687fb0a2a144c25384dd19aa0fc401483b119e212bc64381650249335667e84df1a2d325e345869313821ddc2eb85fd0e5a19d448a91850b8219542228d07196603748c386e31a1a101c0ab905307e6418c67e80e5008e112403a908702be321c64b8cd52305414e6838d0d080e111434e869309ba144c3fd884d0fc6120482990630a0e03948c4c15f00e9414e1f78597004a33c421a905318b1461e68391870a4201d40728c6d089a345a8c3c44507e6418c0728cbea30b2f344de86e2a30703dc271851302661fde3fb874d90a21d3266ac6ed033a0e6c6704cbf8a5601d24dec169137924562fe86070092013c2348cbf0dba24548318cd4908721644218686a0c7341c67e844b18d9335634e804b009e1a4c28389971a1a138c67e49158096325a396c18912461ddc2eb85ab138219b466a848f0e5a2454349868b0dc61aac30c85650d3a421c26c83bf194b15dc378c815109e216c378472d8d261a2c66a86e30cda17042eb8571199e343448a8075210e05141af816902be321c6598c970066036c02189d3194a08a41a2802b197a0f5411c8cf1080612bc02a872d10661ff48be4ca58086333c06d86090bfa1bb416882cf073606740e28ca51a2e063427089911987077c8318750922b3434667869d0d2618242fe804b009201340278c9718da330c1688cfd0a0e0aac2718914a30345f408d917f8ff21d164298744a2fb100c28a517b80aa02648bcc7330e51335633686dd22f603c466a9179199d45ee36e866d0bae33546678cbf00ea05ac8bcc3a1196532fe026804b19aa325c1a38cc2932303dc09949238eee175c0c489c10d2617f43458cbf0cea248c371899122e545de0b0813aa2eb0fc423751738a5645b62478074a0d30d34434905d909e1e72491c777197e17042eb89c120ba41a4491835f22d71bb41c68cdaa0d317f465f848f0ce941763bb86dd0bfa32fc33a85c10bae2704304905d124603b415190690541248e30485fd00ea41e402482d11245458e359915d909e2114343505d8c121bb402d835f02be274c82e822903d20e3c14f515b909a1fea8acc76b0e73214439c5063909a1dba82ec69d0d2618242fe86ed05a20b3c1cd80bf0a0a345c68dc53f22b932fe3bb818913821a4c345866d20ba1b8c65f81690abd339e12f90a8997f175c2e086930d161b8c33685ab0aca1a7430385fd13a60bc48b580751e3a0b0402589e50a0e11a431e8cbf1a3627324e9c6ed0732339a491c6ed073227944e989228fe713ac3f9858ea0bb1ddc33685d71382181c2fe852b0a3a32fc68b4d1b8e26458c4d247e18fc21cce4298732997f14fc2a189cd183601d4072846a979b05ac4dec0ef00e91dde0c489c10d361a4c2fe868b0ce219bc370877704a603cc65f8d1b00ea41e402785a5179a27924c8c01f0ae2121c2a7852313220f4c4d289bd078a150c7e24d1b807a00fc68d8cbd0aea33c265fc2d90d261aac30c868b0dc20d4c1d28c2fa22a1bca5e6cd1b1986163467e49d3843632fa4e0c6930bfa1a2c2ea866f133b106c36f482781e201d20c4c18919b51dde349868b0dbe05b437041898d161a4c0c486e10b8217542eb86e322b217f45e68c2f0cea14743bb86070bfa209c03a8f1d0092274c4e08cfd08d20f744ce48278c0e17f40728d1708d6209a617c54f1a252f363458693031214ac37148278a7e150c60a41ff80aa07ec8318728831307fc2e085d522b21bb40c48827199e19b43bb8bcd071a0bb41478cbd046241746614bcd86be0cbc65e8231198641e4178905c904f08cc11c8cc3197a0cbc1a2418983fe1b742e085d522b206242fe88270cea2f3465985531a252f366868bcd094e1bb48ad8c87095e33c41ecc03f07b12f3666780db1a1a055c376915b22da2f346179023a04643fa8b6cc8700661a7434584d9007e34341e983b119fa011c1fe8c02a2b70cc41c748278dda456c8ac81ff0cda1ddc36e8d0d1a0e0b642e085d506a631648b68826a2df45bc39551718ff645be42687e2a2db0364018840707b2)) (q (ReplayFast.packedGroup 6 0x1864379885710b21ecc01c803d007e3ccc6be9103074a236c13d8d16905f00f418786bd00760d041a98e11007e14541cb882f06e6218c4678cfd1149218e30c86ab0de6440c42b88590f660e9c1d282d918ee234c0ea88aa8f3b0adc714803f0a2a24dc30c86ab0f3a1b2c881893c8f3b0adc0c487d91c5209c401f8515126e1aac30c86f310aa2194431881f1de21e7403180650d220d8437090ff0b8224f2778d0ff127a15ac74f4783907a1e0a714c7d900c60c640328361103e0e547144e9f8c9a17042d282bb18ed38a601d803d1e6238fc18d8f789c27148c26a4d178b8223fa3eccd170fb20e646724d0d8852400a3eccd170ad60adc01f85151a1a1f626a9c1911931343668b856b056e00fc28a8d0c9a2f0adc01f85151a2e384c02b801500ca08941cc8ca91e92354c322821b0e1a274443186192245384e01f851500ae0054032822519521f6602b8065002a08943ec8d53922e2464410c6190d56440a3ecc03b007a1f6449e86bd061e38441a0838306a63ff447f47d98c8a00ec01e90ff10c621ac432883d0f6220843ec86bd061e0d041a98d5303a60e9a3ecc93704361f62708c03b007a357635e90349aa743fc435883d1042191401d8039043638a46ae87d91de2064c4524d4b9d42384c0c88d489a2f0adc01f851500ae005403282251952343668681d31a2d351e325848708d9345e3578d170c8a0d543868d3b9fee0e9a686c063063201941b0805700ca005411286af1a1a345e48b89190c32440a686c03b00720d5477e8e331ad23cfc0c9821b1155341e132901699fb075401d8039190d32ce70f81911aa532a62e086cb130d0a2e145860c990f387c6a981911d5d31fe32584870ce931de2e086490ce1313e24c853f0a61268e379909b2279236e7dd85751f511f6e41e87da908b14fc385478b8f16352c0c88ea28f1706340c98d3a8b27416c3d144f390c21c8c1d244a9895e460219dc4f30d4d0ade15b85fb0d421a8c34685930b8216ac01f851513b6018c030803b007a019403381890f16207c483905f102e25141a086dd09b226ec254896f11b622d44d1833a89531ac430e856519ce0c2c3d187a710ca213c40888450aee1a1c25684a918fd236e34a86a100c6004c02b882f072e22d446d813b03aa322c28281311391205e0fc88168f4b07e43d2433b807600e463b8c4f032632a215bc03f0a2a276c3c5881f0c9a0adc2c985c100c6018401e806500ce06246438cb3128a1af419d905f13460e447954cb3920e16ac40b4c878f16207c483864d056e164c2e089e3007e14544ed806300c20194033818903f2251435e905f067633f44d1c061007600f4138830f05ae0d041c081b720e10cee3c5881f056e00ec01e882f06761e2c40f89070d7a0adc417896f19ce1e9c42788450f462194408830b0b2617044f1803f0a2a276c30e864d0b56159401d81890dba1b4c6438cb3137619d42a984d4905f018c030839703c9113e8a28ca4856f00f42278f33007e14544ed85930b561e2c40f8907089e205c4a28d0700c2019403185c100ce417c30e864d0aca00ec01e8189056e19d4417896f19ce1e8c43288110af21ac44dd89a306770e4419d49a38dba268a15bc03f0a2a276c2c985ab0f16207c483844f102e2514683861d0c9a17044f1856503120adc46d8cb3007600e401e830f06860dcc45a81d51a8e38440c88e9e902f18742b286b3060a0d542bc8793863a205c41e87929a0f18742b286a90d7a15e44a28817060a0d5441e879306391e761ca8378889f1e2c40f89070c9a164c2e089e3007e14544ed806300c200ec01e806500ce06240fc89450d7a417c22786750f3a0d041878cfd92de33c66738cd58f5a1eec43790fe8f3b241c0fc89450d7a16ac2b283530dba1b4c66a82cf04e225bc31e830b19ce1ea43d387ad107a213c3dd88210f3a21bc395834d0e260f6c09684e90a06272266ac90703f2251430e803b105e25bc1858ce70f461e9c432884f1022211464389a31375321e2b286b10aee1a1c24984ad09521a9c1938e38934700ec01e803f09b21a941c88342905f0184008805704e20e5c168860d08b6030a227c5930b82278c01f851513b61e2c40f890703f2251435e861d0c9a16ac2b2803b007a19b46438341061e25bc12f8ce70f521eb441e87bb104220bc437863d0e261cac2f783db0846113c23289a29967207c483864d056e0e6a643c6dd0abd0ade15b83970c1a25bc211825f19ce18f4856481f807200f4176826905411e9635985650c3a0b6c12d85790502205442787808f17164c2e089e3123e19042d5803f0a2a276c2b2821b0b22207440f882110b2213c41e87a50f161e7c65289451966321c483877785b61dda659c91f00c200e401e806505b20bdc157825904ca0a941c1896e994b0c141aa834a992f180433a4c87807200f4150825904da42a44b745938b2600f465d8593007e14544ed8cef0aea346262cd17900a9270615c82c1070120ae01c803d0ce2180415045938b2600fc28a882b13b5261e32485a490571af44a28063007a00fc032835506c23e1479485751ef9164e2c989a30fe3192c243866e8fb3159401e803f1e3e16442ba8f4a8eef096c15745938b2615244e487738d9a147436f45938c8600fc28a89db0aca1ddc324864d13c6247c389886b10d220f442788210fe2) (ReplayFast.packedGroup 6 0x219c8738990a3370f147e344dba1ce1c7426d51998e9a1c6a8cbc6bf2061465604480c2a327148c37351918a1a1b9a8c7c7ef1031463631590a2a317187c8c0909d0df1461e07380c6a3071f6c4035181893245e6213852ea2ef093410a51738d6e1b828a4c2550bb1449e214852ea19312cc859c7eb100942be014813aa0db042409d50678a061404251813aa00716ac2bb4f2b8a3a1b8a725c3c50aed390607280c69383096c41444678bfe119a4dec3b107e126462139002811b012404648658ad23caa42cc05b1c81214e00c8e4a8fe7159c3f94851891a45ca427c4272291160e2b48582909b1914857484b8c26432238fc6230e3d21262a1902c89eb1a5c27a48478dda2702420c04313211cae2b3872a907b094c4de483b82be0d82419c63b2165204e0b29066901f03ac83645778aca15da08cc0330231163e2b3858e83f700d40fd41fd806a07f21e4c03707910f1e01b83c6879700dc1e5409d8062027204cc0310131026e018809a813f00c404f4133808604ca08ec033023902b602080ac815f010405740b1808202c210ec0450439047e019811e823700cc08d43df808e0f7a1f0c04707c116462b385908eff21643bf47cf90b21f3a3f2c85910251cbe432872e8f3321943cc471990661c623e0c8330f811cfe419873e8f9320cc3f247c790661f2238bc84d0e2d1efe42687be8ea321343a84747909a1d1a3ddc84d0f8d1e863dd87a08f2f1eec3cb47878f761e1a3b4c7bb0ed11d8e3dd87628feb203c3fa47ef901e1fba3eac80f0fa91d9e40787668ec3203c3b04829907a449a40ac83d10751e4642787908fd7213c3f547c3909e20523d7c7af0f851ffe3d787fe8fcf1ebc3f347cb8f5e1f2a406c80d10511c5642987148f7b214c3de475790a61d5a3bdc8510ef51a1e4258686906321243434731908e1a1a397c8410d0d17be41885ee80ab1cc402a47298e5e0152393c72900a91c6e3938054801f1c6c00747198e32003a38bc717001d1c5638a800e8f5b1eb43dd917590de1c4a8b7c54702f60d9c342836922d717b42f387131007219c42c88030a6d15e62b285788af715942bd457d8aca15f2828c62320a1417e027905e9e5318a47945145809645da4c3c56b130d06263758188a0af09a482b42bf848e0afa84ac2452129425e02690969fe71bac7f950f78ad243da2cbc04f0b2d437e13690dea17b194c85e51138096444a86bc64321ad4236376908ca10309148405075807641d2842c24b210941de01d9076844b01341124227809a089a114c04d045108b6026822c87e3013c1f843f5809e0fd21f7c04f07dd0fb602783ec87e7013c1f9422b809a08aa108c03d04214016026900487031bb41c047058dd61c12052c0390149028e01c80a283e315bc0f843bd8ada0ef2094c03b0251049601d8124824700ec09140c580920312064c049019116a62b585a8a08f00ec823413d809604f209fc04b027d050e02581428283012c0a040c78092031a060c0490181030e02480c2814f00e405341278076049a09dc04b027504ae01d812a8b0b15a42c245878ad2161a2d3c56b0b4d16962b585a48b4715ac2d1420f807a083a10ac03d0429084e01e821287a700fc1e943d1807e0f421ebc03f07ad0f5601f83d486f31bb41bc437b8dda0dea1bec6ed06f90dfe376837e8b1315a42c447098dd61c22381c6eb0e051c063758700a0a7012482945158c4a145240fc629103d41f601f907ca00300fc800408d8182022c046860ca27f015408c87450e5144f689e82df05ce2c1289ecb8305b62d42891c3f10ada0ee435350f38c0a09dc13a86a7215b1284251802ca137181484d44a982a600dc254509b8c06024c86c50839e123de41d08f5aa0c70eec217802109491f7632187dd08a9414e073845b20a5417e22c83b707dd416e34686950dbd414e04680c29fef012402682d09fe31ae47ddc5690b0a1b841278cfc9f531ae42e586de9f0b18740fc82809efb1b34325856b0b8244fa714ce291e97013c2814f3f80ea3c74024846c9e5715bc30282130541149e35d85270dc53ca617a882e9e3f3e0c1d08f1a9dfb06fc2af4ef19ba60aac7a445838d72409c2c14ea79d76063c6b24e9f8d9a141434786e29cdf1b3435d85190dc5390609b85211c813936322863d1701392e012842d22e938a636685031c521412720c6cd0a0614142078e2987720fba48ac53b0dd31aec48a46e78dce1a243744d799af239040c98f0a997f14a465f4db9831a064c6a04d9582c2057c3714d178d321a4467ec6df0dc205b41b04ca98c9611b246dc52b0abd234e2908502915739346ca844b1c95218e6dc8e6f03563a9a42bc01900360612292c6bb0a4a1b7a417c64b091619d23ecc64b0baa121433747b38ace190410d85908f4700ec01f8e1289eb1a3c27a86e28f3b1aac30c86f2856f15ac65442b58fb2207c326803f0a2a06243ce82b712be23e412f90a90f5a1eec43790ff0e1a2744321856b0b821b2c2d28c77133619bc2d182b508b2420a15bc2b70fb2207c3ce86190d5620bc30c86ab0de6215443287a3007a00fc8818f330f66170446d482f903e1bcc42a88650f46440c3d9856b0d963a7a3d9c8ff19ce258a3cec7d9103e0adc01f8515007600f43ce86bd061e0d041a9882f0f6600e401e88f91e6635f413d83a5222a454a3d9c81f0d56))) (q (q (ReplayFast.packedGroup 6 0x28a4315930d144e428c8278a1f0d6a285c2e58515070a1fc42c28a1d065e45cc37386cd0d96105c51091d3144a0e642a183dd1f554c364258a290c561854851904f143e1ad450b8427070a0e2450c8a0104be18dc804530b8b7e1b92984c3dd21ae152443587db08a548e631285cb0b0a0ccc373484b9096289c31285cb0fe243bc50e484ba1de18dc50e884b0d5a287c291867f0d5214fc51086cd0936140428283db07d604b4512870d253a21a42d5905d24721b92983c3530a1a1b8a41fc7d5107d4bf62d5870d05ce4bf4435530583aa1ee43865303861e40d419e816502494c0630986f68fcb1f9441b484b90961c2a97fc5ad0aed4bf640a865aa583432c385523b8b1a3fa2915c62d24552096376923a8f4320943d08350a53f1b5c9604135804e008409a929ea5f7423c97152f982be1b6c36a92f7827e0436086810b0d4d4bd604080e101454bce0068009089602bc1ef92f18f961d02977c651059d4bb601381bb24054bae07181b703c94ba626492e2a5cf12bc07b811c8d3f037434f847aa5cb0c5413a837ea5c7058c09252e18c5a16122ccc59909ee0fc23d7c0270046062a330c6670cc218323bac0f9031a046a093c333024d11b62a7867488cf1b1c2c441ff88ce11b20fdc045006a079c0ff821d0ef61dd438d85b303f51cde1e387af0e6d4b7e20e841b00e601c41b086bd0dbd49d60379274a5bb0bfc12982550dcd4b6e344869709ad3fae32b8fea83ff00d42d785ad03fd4b660849144a5af4a6409286bd211d445681c911525ab184c91652d38c5e1b0c38444cb897e132c35352d181da0094051410f821e020c1ba818a8aff15fc1e952cf8b020f52966c10f0d4d4b2e07b811aa593091411252c780120262962c4f9027d4b0e35c8584a5831b4435352bf8206049295ec08301454aee03b80af01364ae6399873aa56f132409252b59fea1c32804d00925671a0c958c70d255f40741b252ad81da028a955c24f04214aa6182835506391d460d28149254603f439e8751026540de01f9036a54f0e6405f839aa54b176c38652a380f602ba711c033006e00d471152a181ca0b04396808c8b771ca440685baa53f42b4282529da1fe436c39549bd881a26f294dc2c101ca0bda8f9c37f23e60dea94ac26d252a498a94cc16702554a5e136837ca52b1a441bf4309a1721bda0cdc097033507d618481f506454a4e18b837ea52342e437a528f81d2029a946c15d02811d3e3a2874ea51702240c2528981c2029a943c1ab1b6d4a163618385061e1c0c2fc837ea5071e44940c6b524ff0d54182927d822e0c7a93dc305244949e61c08317028548f630d923ca4ef0c1c1b3527580d20bfa939c3b9094949c62138440a4df16fc53d526d822e12ea288d0930a2149ae400875aa4d3044425280250309499e098925c8a231ff428852658d6e1b7a931c62f070e1c0a3f0c6b70e0502763f0809ca4c3187c37b525f821204f292ec355060a0d32055c25b01550c960f98324a4b718bc38151dd8a1a477292cc6c90d4d495e0348124a4ab193c36783eb0b45494e0fc86b30af149462f6836ca49f1ab437a524d8d861c0a925c5ab0af1492635b86e2a48f09a4151524584d20b4a921c2690c19490624b8530a47f148c36f523d878a15f291dc30f21e6423291cc353069948de1ba86a6a46b3c3c1b98eaea46744143065231a1e60dfa8f6c64f23d9475635c91d48bd317a42974b7f8c8a2dfa917c179101148b635786f8a4330c2c90c516b82b604ea812c17b22d64092915c20d0b0948a610d82aea44f2014390915d10da178c38952258ace4572911c30f06f541660b990590e1d46ce03391b29383191c4e052218b56169290fc6af0de902ae055864705614876378873ca43745442995219860a2e2a90bc60b0545485624c8497185544b6098912ca4270c2c1b3521182c20502907c7970d0d08ae124822aa41b135c26a86c507a5482e0b88366a4130c3c19f52079e0e3c348fb8eaca40b1534816429b85361832901c15d027548063a28726a3ff08348fec62d0b1147ee329860ca3f3125425951f786e60e6a8fac30f0d4d47ce138839e81931c84436870e8117022c06451f184da4232886c27504ee443288bc497222d47be0b48074a3ab1b2c8ea51ed87d611928f5c3b507a14046808852f0bbe17948f4c6f921721c2a8f3c6b522b9445e35684db202214bc4339116a20f441c27651e58f761f8a8f1cff5222e14ba8f0c80712ea15da8efc1d51fdd47762d586dea3b716ac1ed85a2a3ab16fc2d3c5a30b4e17c432890f723aa08928ecc6510b45475e3f7885ea3ab07a42c251d387620fb28e8c7d30fd9473e29485c70dbd473624d84d2a397067c74640b384e602cc16951c9a2a245ba8e3c3d309a54716847832b0245470e2578e56a3831c844369134a37f0f1c3d78054a37b18ac35f8700a377104420986de8b0717442c151b38d9a14a4039807100da126c2928f1d0832141c8d986e8a37309c416b51978c56465a8dbc3c52191030604480c0a36b1adc8b9841f0dc546ce080813aa36304248d7c15f027546b6244855ea35700a41f751a984ae17628d3cfed229b094c1b048238852126440e882321ce45343fa853708ae06ac27851a58a72135a8d1c165024546861388378a33f423c0914f1f9e3e3dca725c61b1c9543268648990a33b) (ReplayFast.packedGroup 6 0xd9a66accd51a0d267634a868d083a26726f4c6950d1a46ea3bdc77b0e35377612782129b9332c466983a11999342667c8d0909c632526e1c2ed0ce1370612b836098db15a42b58c6b80e201bc2ec49af80d603bc07488649273132494c49339016451c1b347c18d8e48aa002c043000a369a364d1e508f50d162f885f905a500166368c6b008e01146f08dc3068a16742d080050dbe1b8427c92f88b3f18b48184345808a370c0238de118da31ac1a28229004e07bc00284fd20e604fa002c6bb000913fe0b092c4868b011c6f0807300de0d146f484f907e20f2e014813e868b01146e1824904964642029c1010245014636484fd065639ba002c4ff008e378400290011bb900163e08d97008e37842cf84f91bd2137427f80451b8612bc0028933079615c41a28dc10aea0c6c6f886d91b91001625784dd000a01440298319023a1d2e3a587ff0a1d1f0627f86bd208d1b6e1d883d48797001c02880530a1e0f2c3e087fc8b3f13fc0228dc3008e37848428df10db637a449c807100e604fc01381010b3e08a249cc6db1bd2011c6f080451b8642146f88939267604fa49cc4ff008e3784014802702020fc42cfcd97008e37840228dc30b3e1a2435e90010d72400c6ee8dc1095e15d44d746db808e37840228dc3210a37c427f8161027e040435e90010db61ae46cb8ddd1b920d146e0831b0aea24e227fc0451b86011c6f08c6d18d613fc0b084f9082204fc014810d0b420fc227fc4ff1b7e01146e180471bc24c6c0228dc3008e37846368c6b24e600a4013810b045213f403983f0a4e7057409d81bd1ba513fe0228dc3008e37846368c6b267e13f499c85a1021a49cc35344fd89fa13fc353533f808a370c99f80471bc207bc98d8228a67f091c1248dc70742372299ec76d0e8a046299cc0451b86011c99c8de0a0e701c40379072a673421499c933b82be1b9a99cc13f210a009c3739337849208a2990c10102b604fa98dc59d0b421b7a8abc1e9041d400e109834504a2169279fc31504ea0de2654c163024528a62c482512061288607180c09097012c02481d08b870b8c51485c31442212c9904a258c3e1bcc42a8ff5143b14fc3874a1b893214da2e2c3c52635170e8018a27266e2874243864b05c628a44408a1b2672187c99d8a2522ae49541f585c30b8a32a40718f3ea6770b8c514884b22054ce62af855d0a2e14ea99bc2e31452150c81690c714354cd6013821294470adc63b9331048e288a999c6b724c54cc632485c10cdd3eee31286b90b963eea925c1f324954cbe2d58816a65b189c995c3852499496624d92588cf307e444146778cf217c433b51318ace44c2994c15d02794c9e37c909d224d4c9640a8a16a647407c8678a16a64314fc8c58a1a83f708f40fd51e182be05028e1cff521fd43761f586cf0a01136e26d8866a19311c42d58658a0070b8c51486130c6e212c4d14f359f92470c7f142e38d6e0b8a511c0f305ed286638685e706c90a061738280942f185c86e4a018b7a1924337479783c2147c2af465da1ea1df223bc8290e610b8e4258a1b0f2e287c24b84271e6a1c0c17183bf078a288c8f08515206216242978a270b5616fc0f988070e4218545128783102a159c31a882908ee286412f8a010712285c183883088ef18549318a0105ce0a1c21a865c85c73cd43818a1b084e1e5c50f849710960b8c2ee86230c362804511838924c6478450b8a190a5e0c1c390883085c73cd43cb8a1f1436220444282e3144e11dc29f8a210d9a147437186df0baa150c50e848718fe20f42af4477884e125c425852f2192201c390850d12ea21b423b86cb226a289223bc84b1f521b7c8018a2285c73cd43818a1b084e1e5c50f849705c611dc51191e10a5e4c7e390886d2221478650f8497109614fc51086cd0a3a1b8c36f85d10b7e28942b3881b0b1207cc1978883142d46b60f191ac91074aa4182920e90ff1b3428e86df0dc6095c2828d9506c1206e8f583d10762140223bc497109615dc2d585ad144a1b2c36f850d0a3a432429f8a2085c7109c24b884b110621fc4088819103620043ea87ef0e4614bc29a8439088212ec259847108ee11e403c81530a1a157c0e9853f0a261fe43fe87332126026417183a89e6b286c2138797143e125c425860f0c56189c5118a27078a3cd436686cb1442289429f85ad23c214ba98ec975100d3cd63cb8a1f143618ac51183c51e6a1bfc8138f8ea63715dc21c93178faa2062813c3d90832409a79ac797143e286c42587010e0a17c4307862f0c56189c5008a23144e0f1479a83851432339c18587a90f4e25d482e85770b5616b451286cb0b4a1b8410b835306953cd650f8a1b14460f142b28a011096285c0fc857d102220643f793171e6a143428e91f914413cd636f8f35263310641ec531790961b34510849526270c143974f358dbe1b8c12b82151e691e5e29c85232146183c317862b1402288c9898a1703f21e5c98ac4d309aa1a5c24f91a30dc51e5e511884b077e4c442be84d71036044c3cb830506454c4e511870510960e149868a19077e4c4467384d70f520cc44ba90030dcd212e354884b14461aac35886b31452287c50b853921461c143178627070a28045138a1919ce451c43790c4a6231a5c24e86df261f10641e9530d89a6135434b83310dc5212e50d86a91096)) (q (ReplayFast.packedGroup 6 0xb5a81fd03f21514f662b3900721fd4eb616f84f325a90c4e18993aca7af0b7c67453d58f561c8429a474b82a61d2a9e9c1d5074d4f461c4924ca79f172c3e045a3a6ce168a9e6c5430a654f2e2e5866ea793176c2f092b097bb094c5ee53c790861e6c1a5433782ca04ac19b8334a78b03b405344d18d8a161a262c4c509a21a9a9e1cc7d06694f06039806d05ee193418053bf8c960bfa9dec64b0ce64eee2fb846aa773147428153b78ca611a29dac5810425001e01b87bf0de2001c1e34fcf81d63f3a807d00f08f54ece07692bca763059c092429f8be2180414f4c9b84aa326a9d7c091011e18322cac091085d11762ca845d07dd43de87b8228a75b0c4401653ab80560842964c1e925914ea630f84270871209e0ae8826a3eb1bb48fa53a786220c4c8824287850e4e96072808ca7470b9c80f90cfa19e197a9d0c2df0cb54e7e34786970dc513d628186cd09ea14029cec56d0ad61a8434a85012737103c1f7539982c6079216ac62721450b3616a860105994e5e31d82b0a72b1adc38253938bf21c229c8c8672036484a8bac1b30ed245d23b3c54b0ecd4e3e2b6856907a94bfe30892fe9faf038c8ca47678e1e06cc3b3886c9f9f020c0504de79bce3f5c2258fcea69f10041d78449269d4b2e0a392caa71b4d9c0ff538b87a24d9c1d98464a71318942c245b78e5216da966c11125994e1e03b80cd01354e161d79360a70711249b0538180de01ac0f25093806e10048494ffb80f63fea9bfc40f08be0fb23fed0930ffa144a9bec6cb0b454dee0ce81e48eab04cc3aa87ff0a254de684993778ee2077a9bac18d033e077a153c41f26e10a7614e85f9054d4dce36986a6a6e305ac23e536fa01e11fa9b6c59d04514cf699e81dea6d7104c1f8536981d2028a9b3c3b1081a0f429b2c0d9086a026a9b1c07901354d861fd83de998705240cf8cc302654d7e12b8074a6bb09241b0535b8bee11ba9acc0cd086a113495d525f836a497a9abc077019a02ba9aac5cb0c4a19c29a9c109027d4d460e08ceca69f13a41ef534d88f61f8c3ef87bf0e720f1c00580aea697040c66f53498026006c03a52f98022006403a52c7a58e049219ad08f02490ca619a83290d4d4b4e1d983d2903b210c40e90fca59f048c963d08b211d131e26383d0a56f1b3436583f0a4e73fb41349274a4570ec44de83ed236b193c2d251578662468a042c085010e183284fc44d035202ba848c419259d413612291569ff7112c05747498066054c2038748818307140604e238c5249ca6eec53919f71b043824ced82c2497a675c54313e511f601c80e900e9027620080d3086a01dc04e847c88b7116c230860c99d30d547fd43b587124b4a162c3b507ad0ae631287f0850f0ae4162860c84ff09fc2f082868e971d2c08d4cdf82ce4ada0fec23103ce07f2669c257049e161265cc49b0a321aec26c46678cce124265bc1df2122046a64dc0f32099325601b8403212531f619b84cf200531ee36186bf042503ee317868d01f61c0a63cc29f054a03ac0514751819e1d4263ac04900b20b5c17f4c65899226ba04fc43501b2027a3a4d0930e92046a626cc9b031e3132625c03d00720a925cec0df01a231924d7c15b0202049249ccc75031a326a44ec7270e8a047a43fc0e505820bfa406cc4d032631d23bac01900b2028a23ad345024907de3a9813281f7334c07d83890d1a18bc38090a30a9e24e46ee85690ada0f5c2b585290a3a1b741f88c850bf6180c2328569197633bc68c8cfb1a2a34142ba8449173903ee23a838919a61a54346862f2146400c36f8cb1190a342c0a785690ada0f5c6ee827903ee03ec65b8c4b095e45f406a87f903261ccc96384a881f703ec0fbc5690ada0f5c0a7880d257a33bc257917d0ff21d143ba8ca281f715a42b683d725f2377480185690ada0f5c71191b514d222745188a4f03ee186c6778427029e100c8be84a90ffa03e407d90930a6a035406e909e901b17ec036922b24e6203223ac62f0d1a4d2c1c489af19a605a40f293491bba17ec30185690ada428c1eb90031a1621fc63c846508ea340c6758c7d19e612bc26f8543181531e62b5856d1bd20fc243fc6a10d1a21fa23ac5690ada0f5c2fd86950c061a84232850118f211d467d844909be302a23ac5690ada0f5c7118c8319f232e40a9804708ea138c64a81bd19bd11d62038bf11742309c60581f708ea144263ccc7b18f233b42578c8298f3112426f8c7898f731ec2578ce898f315a45cd8be714ba31e460a4b9d973a303408b8a5ea697154438053498aa61c024d7c061135d4d1e0b1812aa0fb053427087f782661fdc2874cd3a0fa334a99cc103025141f683e86950d1a1b828dac19318ad014e0ad8052a0fb46d41c4868d0c5e1c0483e90a326721a542fd86030ad215ac2b6868d0dc6153c28e893907e211946778cbb19f634146428d15063611245c68b9d078a2e628dac695236937762b4856f1bb94d1601080a2a687052409953418d2a1a84282533f816e11aa99dc36b0bda14d299cc5690ade094410952f9895e33ba962ccef095e342a63cc117078a31e2939c2f50ce948ae030806b01da03cc432480d8ad215ac8d491491b911ca64068728889f1ecc10d844ea3cb22244458074910b22044428074a37710541e9507385e6095c338500382ca04aa6f8c8672036) (ReplayFast.packedGroup 6 0x539e3138700a9cb190ca6453fd8c464ff2a17d4ad285d48a612d82db2451538e7fa877ca7fb190c2129008a33b1884379415b82b64ff277ad19d0e1d39f69f785472339371677a8e7d034a3712a70c645134502ae16d80aa8b4719242d154df82de511a872d0e5132116f62de92548b4716f42d19030a9bb02fc16654dba6320f6420a866ea9b339547f084af1f8d535e2a18d0c8bd3457487385e8a9ab4f243795463a036518aa69c53f222d4f7e31b93de943340f48934687a5661a1c8ae914710d22862959c5eb2565534608b8e54818b073c0e580890189533e6e681a91e114a4632292910e1944863269120a99b3e74a65cf8f095e38faa64c6211345531e2a39116a7e319349f854c58826140aa61c5050a0612841f754c1848e0bdaa5fc1731d5d52f678c8e5503263622a5dc2550cdd52e67d18dcd03623a1aa51d4a3070152de1bb860ca8c7526c4214f0b8b7a19ca744cdcf1d1206947855199882a0f62099d199026549fe9d79462a41f0c14907927ea96b1e1c40552438c5e03ec921543585be50d2a59c41707b152c635f862b0b113ffe12f8ffea95f0b7c31d865ea95b00fc01e8588a85f50bc23351b7892e46da99ec18d267952ae326839ea953096c16d9456a94f021405254a5a13a1e72a51c26d072952860bc8534a93f05c4909549d8d5a1254912549b8bd61a0c1b2549985b20a821bec38106fa0c3c1ca549788124de2a08c6b9282106ce0ea81b2a92b100c3fe5493861e502aa48c15526f1523e02280410565523634886990dc9522e026804f0b5120ce30582a08ef7086c419430d83aa05cc0ca421d869a0d3c18680450ef60872a44c0f90231521e5ed87c117114cf607c814f2679521601980370975520e0cc83230f221d72a40c179242551fe31c865aa8fb01a49a2547ba11e04a2a3cc17b28ef511ca3ad15124ed1e563f787948fcb1ac430a87e51c95429e0bc90a6a62f4c5c938547384ca51baa38c7eb097551be0bc8f0122a20da2a36ccc3074d51ae873901b28d314d4a33c5ed06d13c060bc94469c6f3c040c98e36a6772004820933aa8cb06e40f25463a59a062aa30d44724d606627bbcf77200638ea3b0c283032e1d843c2545f841a516c0128c78a44318ec3c688151066488450b50b7855e42dc2c8545d8f1a2054157865b2443085c910426b862209aa9fcc41707a1208e1ee8823226109ae13593f8a8b30b9c1d453d5807a00e414e4fff892e05ec21393d51ffd1616218865e88cf119ca2c8584a8b7474c3e0945988320f42602c6150c223012868d0d10cbd515e04b862305055156037806905ed514e71d8d7103263c12a28c62310513c5e12982f69ceb2bec16f8aa09b7736ec73a81b11e2d513ea278e8503523672a27c1a7034a372aa26c165257d512e136830f07060dfa8f8c38323e142ae31c90aaa8932be410d8aa0a8771ac41e2943b288f125ca2154458d9a1412a21c4270a69510604280a2a87f31e404182a48fcb1f9432d543d8e5e2042a1dd31d0af950e6253853aa86f03ac05343b387660f5a9c9d39306fd50d631d865aa86716fca18c6cb0b4950be103802ca8335044a0c83d0a1c70094871542d87660f429ffc39727fd50ae02a87e708f550a6036942780e207922dbc4090b6d089e1248226a84b0934a095195859e0b343299194827b058409e54239fda508607781e4a83b5074353541f809601240e7541d87761292a0dc31527da0e02a0cd41100e610641078584a82f185c1415415892e210aa09c0e5060150462c48a29041d503e17690bca81b152c387511f8ca6447aa05c271072e0e02a04c5470e2117be21385ef1052451c403884ea1d3211424c853f21d1501e3908532a557020c052433f861e501c081903525560cfaa03c30f26060844037824f024a0cfaa02c6290ce9500e1a582af0f1a1e7aa00c5ab0cb54ffe138908c816f02dc0ff53fd820204f22bcc5ab03e615e29fdcff520821c342f390a88af318643558578a74318ec9d053f9840607c29fbd3ed25c94fd65e8817914d94fce31b82e719d13e1616d825b1f091bce3798855208242a42f389a2a7e309a4314860ca7df151c38753ed8046009c0c253eb8c3618445fb53e985ba096c32e82829aab025c6aa53e78c5e09b489c53e58f0e21829f1c6e70aaa19da8b6c48d22d944ee2a38ae49a0f48b489d8d06a7c316b43d9520b860e482a40ec567103948c63769230a7bf184c4d153c382ca4f0a65bc14f196d31d602e8c74a62312fc988530d8d7a4c32411c545104543ce37690f2a247013c89150a1884e42828fcc6ad23f14e8e30993a2a743184c9d04cc381fa330a8bac54b22e94dd60a49374a5e7034c97952398d7a48e29eec54b036504d60318134a2d704048b553098c864c22959c5e3256540962a39024a36f1ac48db48658be62192413c04b104d3fee0698ffaa13f034c84f522b881a48aa333c41d0ccd41ce3149072a577033495d52e7829a4b9a8e7c6cb239d4ed612893b48aff10742bf445d882611729b6c24b26d9131e20b84c6824f059409351318c7e44c22ccc41f0b3128063128a00a52b0e1c94a4841828e2102409c03b1025203e129880ea3ff058c95f40058082001236dc40d0db5474e36391fea0bf10348e945f5881e417a0c4c5f5031142560f490948b2f10342cb5081807a42029edc653017e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c02294f6a97710a485c53a190ba20549d054878a4651c635d86e2a78701c403785d90dcd4d7e3668fa8a45b172c33b472983f2452a2dcc7290b71452e4c8931d247942ae23290a188220fc25efc2df21552f6e36686e497ab18942e593551f52160c337914b0dc12f3e0778300957f18dc1739304948f10749af43b387662afc5238bbb830e1f3e2a381731dcd106e6f781a51d350ece3e783b3179e0b545ef841b17aa18dc5dd8bc5884e43a21d9cbbb094e106c5ea842721422f6c1e2853f21d23f2431986430c6e26f41ec83b3178a53bc5ef50a18f9e18ac213841b17aa42845ef85cb0fe22f1485cc64321d14286213841b17aa387e31b90e897c3188c04b90a096bb0b9c85547cf8f9e2f8258ec0bf223e410c24183f08f9f106c5ea853f09321f3c5ed86ab20211f3e20d8bd50ae22eec523853f084e187c8c088070e421f4c42f886d245a44445ef85150b960efca438441012e2c7220dc51d0d9a106c5ed8bbb1f521f3a20dce1f08360b54ab6441b88362f3c5ae8e1f27a22eec5238b1d084a186c1e2809708821f3440094d69c3f2f8430c90ed08352e2608b83c51c912d765c48bcf08361ac45dd83c5148e045c2a18991092e51c440249618b56494a20dc96117c2106c38688670e3a1bdc30f8bba92c3258416a956d12c117a635a85e892cf0c1435a884292c32eec5e287cf090e25844b344db89b61c424b3c48712cb14742af4963a17244224b0c51d1776106c4b08bc50a8643945e749618aae078c3cb896312ce25841f180750a7625943258627297654a24b2cbbb0f9f2f7c30a87ce92c3140c0dd81fe8f9f25843758bdf0836258c4b386cd2ada1adc28e8965179e1b7c3718bbb04ae291c3e7855f0f2e078c81b8f1d277206ec4d781ff1e6a150c5e247cf884e125c12b85ab08e2154c20e86591036176441b856921ce1f3c9e18535087e063c70f49658d9a1adc28e91bd0aae1b7c371841d235125865f08bdf0f0b0c24862476187c607fa20dc41b0c6e2f7a20dc41b0c8a2d7220dc41b0f5e190c5e2848729fa08a420d816f0c862f1405f8bbb0caa18cc2f285db0bce25944b1896112ce11ac0ff860b07c654b416c82f105da291c03a8b1d012e0514a2b87610f0a1e0c0ee87d50f6e10fcab2869306b20e92a7ec643178a18cca7e441b8c862f14319841b29fb121c17780bf08d64ef4305824b2a59106e3218bc5017e259c4b194fd0392106c1f1956f03c601d2ab7c0bf03c2072220dc50303fe106c0b5848b00e953f63218bc5017e258c4b381372ade07fc24594fcaadf04dc3218bc5017e259c4b1863307c655bc03a846b05e217dc33a556f8c86121c5e2556d8a2e126c29c86c10d9a46f473785570dbe140420791a8aad701dc05653bf852a3f3a9d2c0e5274a4efc0635569828204ec366810caacf1adc3804f159eda38bc2578f649c3f3c4478a84af1c3d55962138623012e10fc2009270aac7058c83b520182a603e4900556189ee07faaafc0eb0601557601280232831556e72583c5262d411604b8623208909de05292ab04ee0dfa3acc02100d2048a38cc7190eb205f28fdc27123f5556624c853d224d555e3fb80010a21555629e918a893b135424e83d2aaa7109c414429f85e60a7a890c6ed2241506e13a941aa5e70fec979413580b604d2785c6251e1548f6358923ca4871bac9214e4b8d62392a602c6131809494e30e9252a7cf0e1c9f355519e3a01d402481fe8f27187492981f90f25164e2c99212818b031407281ce86d72014405915d228e17ac1b5554b80e2552aaa7c62b2959553605f9042aa9701a424855498c6a1962aa3c3bf0b56465a1b2c26506c942ae30a90aaaa8b0ec41e95251a036439c9284dc38c5219346e155438c6e1962785c6491e15550630f861914a548ce32592328fef05343fb553f808a010c1a85251a4a214daa9ec64504ca20a2361c6c30e094c0e3759302aa77121c2ae4a199092150c50c5539809604dc8b655378b561fc29e8c62f27a154b6329952ca7df45bc80e93eeaa6b09a432682ed059d54ce8a3886f0f561c8424c853f0e26179429b55318c9a0b42a97c60b05a14806900811caa4f126ca93552d817e0b42a95c2ed2a53189c63f55278a2e4372a92c1792885548e3229522852709a4168428985120a4c30655238c862dc2a90cab724aa2afaa8fc26d05ed5476312942f8d8e50ba2eec4970bb950f6725849528794c0e32992428df305cc2a392408217042c0a145dd8df217742f189a287cf0c3c1a1810326050ef61f383bc8b4f40c49b385a6a0e7097c81f429f849e0a7c839551b90d21c4aa89c1170e5e544a8edc4250cb2476c2295519a5ea0a82a8bc15f027d43d613290f4aa2b0e1484685f92655544e3c7831ea8a3097c21294508df3210c8ae886710b61be2a88c6452a1f313c81ed03d1089209636183851049543631b8844aa174ebc0c545e98e1621a42f48866aa13020c9b452b18c8a0994958417182e237c438655078a8e4392a82d15d2a07201429750b3896e42cc2975501817e194c88f860b05a511de2b3863d08ed53fe2388676a9fb121403a50f58c8e109487a54fb8c020a8aa7cc62520614a9631482a08df34a9437c54f78c7a43f2a7ad4ad00e953ce07180c2a9e3091c17d54ef890a1192a76d3c5286e19d2a75c39b03aa3c3aa74d2b50ef9) (ReplayFast.packedGroup 6 0x7e4182831cac072154b00cff521893aa675488f8abff24c41c28950abfb00ec01f849b0a2e1362afdc03d007e1b14afcc6250b11458e2b29162a50f1c8442f92609d53207c4eb4e778c1e186430994ad13ad353e70c8d4f03223aa26dec1af035639da6cccdbd035a3662736cea5250e39b2499c9330a6157de0bc818b1c1d57d635c91fc9c2b025c1e28d809c0b0e147084d279a4e38540c78e04abe7257caa7896eabe30e1c62555ef870638424bec53f12f957b62a4899aabd70f1480a55e98c26440a465c5471195553e35f954e989709a43178c4aa9eb0134024860b0bfe0b5a465c53f119540de35e903723a60c0431285cd29e953c607294f0abc7039caf145d98496104c2ce85d8abcf1034aa255e582fe0c5ca0555e3881e117c24854cb8dd61bb41c753278a864c9a7e1d4d314813f0635e86b7071e1aec5208fa31f8214fc5214fc18d7a1a3c344851d0a0214147ce900100a6532a2e2c61b0b893ef67de8fc308963f027dec451089a3ef2663c0fb0a75318667783bf19110a5614a9436973b2e7463080d3198d57862b5856d2735452620e9148abbf0ebc1ef40c181ca0302ae2c7270e664d8e0c793629983571466055dd993e06346405171880e11ec8b8850e9983011c0228cc0ab6f095c8434cf999f256da8a4c5690ad619b48a4538f899a47fa677ccef271e56deaee905aa71f33e4677515781d24e6268ccd192b6e3412288c14d09c61442684c41707a5340e12b934922ad33e6291938e99eb343c67b84e9192533ce6798d03089633e2648cd09191f324426f84e1191d324667a84e91921497e0ae925eab1f012c084958eabbb15a42b6930e99e711342288cf2a5734ae404c4755829a1d52aedc4070a25576634a86a12baf012c0278506abab4364381558f8ade15b401c958eaba701e406b809881830b0406055d182d24532ae7c16928c957360719070a30b03740ef513f81ee44fa62fc7b921fd316e62f819f0342316a8b4c049009a0b5a302d185009a17ec302839722d2461635191849917038c9cc4c5f991606ac62f55cb86e60e3aae4c5f30d1a1c02ae3c07100e60d824adc16512b557162b5856f266d4b1627187fca30b354ca0550d98662400a6a9c17f0302436264cc2570d2a15a42b5868d2352461464c4c7198e231be0c9818f18dd32662fd85f30ce932269628c8498bb322462e81a5193131c66a98c70ab87019403082f6888710a422155c182ba0792adfc4f30f394f9680f93e51f0956f60a98510ab7715a42b5806d80da01ac2ec55b9848e0c029c7c417271d56de32b8cccab6b093410855b3883e1762ad8c49b0a2e469636091a4a4cb147493255af8bf21804338556f81de3c5aa7bc61321d91e2689a90db29ed1dfe3bf8788a9470b7c7b1437ba9460dea9ddc5f127753bb601d8039007a38946ab81931dd94d6e0fc81171c493f4616d82e7123525c628c86de92b70cc41b0494d8baa175c03a494b92960164027804900be147435b895b1fa225344b884910a9e539a7e8c6b703fe153c3808fcd8be24d6a4b8c53d2b5925b67ec8deb08963f424a5c971009e01244a5896d129a07fc2a78fe70092013c4a681ff0aaa153c025853f1bda3a6478c895b0ea2145cab7895292db56bc4b6894b00b2017c222847309223f7402780491bcb37942288fccab5f252c024804f1a8e43bc4a655ad9fba3f542258deea613109498455ab9b063b7c0c88e4eab5310a4874510ba23e442aad3c5c126f9569620884ff09f200a41f655a39fea44228a0c25b22815686310830986124422284c9b70d5a262c28489deab3f567c2a5854915b5567e576854d18315676a19862d0b7e4b24961559b89be138c74d52bb8146029c3148084a113113495d4459881e422424884590c19566635a927a861b045c18642b3884e14ca156c2b30bce0ab29e3c3050d6a0d549e347a18f4243f2a89c645255d4f6631e825f0c464f62928c2db1ec5460e24b86b52a25457e35a927c88af10a4aac918308ad35ae0c98d6a9ba306846e8436d8a7e1264a99925106da219c8af55978a961c4aacac4950d0d519e12f85eea3cf125c8f340bb885a02ec23745458a7e12640bc85372a66519a221c5450a6510ee22185df0875564e35586f2a55f268c386867f255d092635e92c9044a092419e559184a20842935c31504ea0e027f7c4271fdd44664008ff522313fbe299926b1fdd42c631f90b0a023126429f9010a79b10a49e6529382524ce4949511583aa4452ac7c083005956360648532ab17191438954d58d0a19f4a6a55898d7a00f401d834086871af419e8337068551be12f946eab0f05bca2155858d0a14daac1c5f108c94c9e30c9326a9833d942ba8f249faf039415e94c09c6f06dc7eb4d6d9c6e35b28fcc15d0a09475e1e290f923ae47e2abbc53b2aed56062a3853f15bd55fe3258464a3c720048f15325a64a21aaabec6370c8a2dd2151c187257a09b4151557b81d64af2abcd0ff076555de04b8d7e88c7182c23182d6aaeb125c1e284baa297190c212882910d61c4a2dcc427092e186c1e28565229626448db8807100a25d43e988290fd6392c22084390c7a12ec11e840901b2054c2dc5317878a4c5c91e504b8616412a993c497264d55ce0798490aae315048c055498b5a5522ab7d447213a43e2ab6c6690c1953f62008692a9df)) (q (ReplayFast.packedGroup 6 0x1f4c04b86ab0c3e5324adf83a70bca190c17282e103b610fca7e844092330c3cac4835312323ff447c49198c8a12ec30f86ab134523d631488f48c631924ad344bb8c62262c25d88f58dde0ad2476c2652a2518c600a8631131625e4afd811511da0c3cac48353121a260c16d95be91db2524310825f2a260454486488f922e242c355919c8c63005408a898b0c622444498881f8c8a0b6c6744631925657ec08a86af0c62245c80f81f910b61bce3c892a88c631abcafd93e5130515de49895fb126d134610d8ca4897718a4476401580ca045400a82250d5a1bd442a8ff5221243fc48d82b7123108761829162822b134401f8115043a207c8e995ef097615dc4f489db12de43142b286b10616462a2bbc115043a57bc40f86bd09a21ab473b89c90de625aa25dc21d022a0e24625421d8aee0454268821d0d621ab425d95f31c0a0c3c4f195890a130d4c45744bba0e64fec31b86430c7a20d44f18e11225e266c4eb89d10b821fc210ec577043a045426884bb116a553c70288a5111e159412f8508897715dc10e84bb0c6122be1739165218918c62bb81150d7a018c0308057007200f401f8065131e255c04b89db13c6161c81b82e71ac912ee26881150bba553c702895f097625222eec25f2566142624b904a897700e401f8e14843b407c42e881509762154400862109a2534ca6b821d137e266c9ef910313ae3df44e844bb822a1af401e803f0a2a142210ec4d129a6125c80f88610e462154400885b20ba1fac310811506320aa401789a30bba531c88185e5060614d4ac48353074a0e9c17282e1267a12ec25b83c302ae087402187fc8aef045435e84d10aee241c35693df1352240c410864d11fe4c9ca6995a711de0fac47a4577822a3814474830b09a2553c47c86b1092e1a1a08ac4d10c621594358892d022a23941828497282a4f1c4338217218a43fcaff44ada2ca1c4208ad577125a18c4031806506c222bc862886b10d2219c4ba879120ba406c031806100ca019c08a89452be24794a408926822b184431b84d10d6215941548039007a00fc1828355194a259c18f84ad022a3c9c2bb8d6703f6035c67448af903e134401d894106aa22bc08b8e32aaef24b426886310d621e7442d885520ba3fd4abb90c509a2250418285dcaaef195440f88e5194a208410b95fea64718dc32d518ba82a219a754c62f2acd24f63139566925b18c449681f909a21ac42b2806300ca0d8449e4e21807600f49ad493d89a200ec01e803f06aa220c71084ad1e4d24d67fa878e925b09e4318806100ca24b4180894105ce24ac268803f078a3d92496c92d128a1adc31395670c621344031806506c224d449e90ff10d625d475485ab1c9624aa754c64d0cde153c37349358d96170467e492d8c62187426886b100c60194754894106c2268c4108643127a24b42e09255125624d48c891d69d5313443589603203d18c6268803d007e18c449b954f0a2a1ae42c389ad128a25042d588e50d5a18dc9914631807200f4318918b11f23aa4134863725fa276c31782a128cf0b6467452fdac064b528c5c4d10d6a00f401f954f0d72161c2df89ad135223fcaf489068c6318c48c5954f27e6278a8c5c4d11306229401d8039022e025c699512f8c1e189c4c1827900c200e401f80650602275c31b82e70cbe3d9421a8d649c2300f401f954f0d72161c4f185ab142d18c601e803f2042217440a86311c221ae4284c5090b11384631893f313ad18c601f85151c211426377827909a2129c01e803f0c621ae42c385bf0b56142450bc637142d26b601e803f2be9255e268898f078a241c2538039007e55dc45a48cf8c4644ba2dcc6b10b71226e355918a89a3255c26887a38a721e8a268c9570d76226c4d689a913c613444eb8e11126e00fc01d8cb9137e233c4af90730c7a581c4e84e118c424084357885b220641744e88ca51aaf085c15b48cf861e56241a9915310aa21847fa8723281a1c3c1d288cf2bda277e16c90bc89a300fc01d8cb9007a134428a85bf1386262c4ef8a1d8c7a2f124f1c03f13b614544f449ad8d7600f401f89ad1392276c8fe89069393184c3c249ad935a26ee86288670e3a454a4d6c6170c6e00f401f89db25fa13424d4c03d007e3aa428a85890c5a240a4abc89b007a00fc4d685150d7226dc2c385890b5618b447988cb8c6e285c463d0cb2189226e463895700c61e744dd86b712f2226c21388cb21d226a4366851d24ca1b8c4e488f318960e246e049c98c36159401c803d012e355c0fc94671c2126ce36585c10dbd255e01d803f19721e8c37485390d2e1e744e4898f084e43a431b863d13d258144f148c7918e0d4c01d803f12ae148c4c9d39f0dd1255e42a8ff50e1a232e31986370c8618f44db899313660adc2e084870cde19dc2fb82bd08d5231e01d803f118e32e450e86e909261a9442a8ff50e1e21544be88cb0a7e410440084270a6a339c0b7940b12ad581e36596058b8248fe35d923eabff240c15b88fe943b00fc01d8cb910aa3fd4aff8a1d11e957fe01f803b197221547fa881f0e1e431429f89c2918f21547fa88c711e6207c86289b6918f215446386b30d5657fc4dd48c790c21c8c42a90412c0a57fc4dd8ce712a2226c9e994c92b7e231c32182d9217a264aaffd04119ce384649889512bfe3842b02c85b0f22) (ReplayFast.packedGroup 6 0x291a470c4e919851cfe01895c487bf1cfc3e380af00160f7a093c24f06664cd40934727880200dc06e81550e4d22d60d481de8187117c06148a5875a0f42447c9e70c5e2402345c49b0d9a274a2c7c58f0d16114a444c0110d2e1b7c9cf825723dd22160088c9b0cda3fb2285c0bf0ca60e5c8dc40bb8022194c36783eb0b52553405d8223220a42b409c850a91031aec26b487181aa4d8a260c16709824b5a416c639102a1f6c23991da90570aac7a347b78d9a1aec4b847a39c7e064c6ba4779804a00a40c544ff8d7a0e0c19e44bd9e1e0e847bd44bb82be12d641d86bd2ad109ce0e191b0812709cc05e809288673dc4a1b8d88878712f433e84b485f71eac8a3872110c2449429a42cf84e20b3a15ac01100ea2f7412a86e084fb18942e592c283fb52048a89442822b0edc9b540678022012c8c4406589f213fc01483f080c300dc21a8401237d00fe2f88601054900f642e86f680774e8496a4039886a3e9a017c4990a69005e0c9818d1a710056380862f0715004e7de8dd71bb611246ea4011822a0184032801705fe00bcaa780110c8a07f416f801500263fe41d483a50072019c49b40398022191408a806100ca005c17f92b5106a00f40fe82df007e1844a609434802b00541b1801103fa0b7c08a806100ca005c17f802f2a9e191401e803f07323c847ae8039106a00ec83988f8807718442ba94348073568c0084015802207f416f811500c2019400b82ff005e191400a803d007e00e470280132be623a41cc8f211eba44242ba9324807300440fe82df022a0184032801705fe191401c93d519d20bea01cc039002207f416f864519d2239201cc1fd00220b7c08a806100ca005c17f8f5b002207f416f811500c2019400b82ff005e553c00a803b00720bec13e95f3056a229217dc01103fa0b7c08a806100ca005c17f803b0072249c44482b59c5e3594a51819106e63aea13ec1fd00220b7c08a806100ca005c17f803d007e53043d241fd822a0184032801705fe00bcaa78011007a00fc4eb81fd12d6381486f894112061e947e894c083fb005c00881fd0aee25020fec02f002e0044322801320e6240a017c02f002e0454030803d00ca07f417f8f2483fb005400b89e905be0042017c015002e27a400882df002a005c4f4811500c200ec01e803f00ca0bfc71781fd128a00bc18d8907074a26b43db89db102a1844a60932283fb00e408a806100ca005c17f8d65007638bc008801513d2528c01e86bd073240d41b988b5023f064475d402f802a005c4f480110c8a04540308039007e019413c825b0c2e07e417d89db1eca359466586b9005e20dc4c78433105900be01e803f295a161c3079400802f004415a801704b6191416d910910d61e34157948f228221bc3918279022a570c01d8039005e00f401f8f251c5e3d946b28ccb1ffa0ea411d827d019a01dc0a88193201610cc04d87350e8e1de4378811f078607f215ac011002e09e408a95c305b6195400a8ffd221221ac43787830e463e141d489e32a9e019e03388a4802f005c00a8063120e18a415a40638c4e1f8200bc0110c8a005403189070c52005c0088645002a00e401e896f04da57bc15094671289019e01d81d307423bb418d8e2e80c7019c1c380630c4e004435b956705ca12ec1d989270f4616ac22747a38022189c3229467105512ee031954f0022191413284bb20124ac41838427125512ee00884bb0aef0c1c95844bb9256186c49b42e58b821b2c998854f0dbd019e31381152b86288c47f90ff10ce439c3d1952911e6535c4774063802219141c4838511d2005e132903e8023005408a891f0022005c033838900c62382033c6272499018e00a8115123e004400b82792b860e144859073002a045448f86432a52243a00bc011022a005448f891b0c6e004c4708063070a005a031c115002a247c008801311c2246c31b86bd007600f481a8017a0e6242a009c11500c201941c482ff27a9004608a82e51236242400a891f007600440098911002e38fa009c6270d821c0a008c11505ca246c4848015123e018c030806500ce0044470888500260b544884013822a553c710891680230454172891b002a247c1c3801109762442008c11500c2019c0328063110a242c484803b0026004408b95f68977005408a82d5123d0b9632a81151212005448f954f122e018401e806505fe0b9447081f905ce3c92172c11500c2019432a82ff002a247c31b8039007a18bc86f82a11216096481f4017822e220200ac4bb002e005417295ef061e56241a985770d5a22bc47942e585ca1abc2bbd3df002912ee00b8015022a12ec48689112c0643e225dc017002a12ec17089508977005430988ec85cb005c00a893105c31ab49ef40178d7657f400b80150c6e25f48954017802e4c0400a401790aa3fd435d95fd2212005431b8115178a244a00ac115002e246c3228015136e12ec01d803f19722f144e14017807e145400b88f509760454170890911c2245c0fc811511c21bbc01c803d11020e546aa42e191ea0b8402b88f885c3005c00a80570aee258c810401791ea045400b82e105ca223c47042e591ea12ec00b82e10c3e191402b88f912be096c957405792c61e7200bc0570026004400b95fb2a390b86187958906a612ec08a802f123221c4470891711021e74430872310ba))) (q (q (ReplayFast.packedGroup 6 0x26241f9c62324e10c8629683210a1a148c28e89b9138e250c4f383f3120a10f43ca89d9057218944d083dd0a9242943fa886d0b9619bcac5864d12391e5629189b9006a00dc358861d0afa463c3ca443d8a3a271c29189b90a1a00c401b8471090e26344d084250c460f7421e85490fa2453c85243f38a5a14744e385290a5621cc4ee89a107e60f743f98dc3123a31ec4c582f30cee11c44c684250a921f747b382ab12a131ee24782f50ced1fce439852b13ba268429189b90a3a271c24a850d0b561fca4eec6291e5225343f849438a4626e428e89c7092a1434296803719de00d401989dd120a31ec435886912ea1fac64c84b913b21ad44a187c1041a1b447128cbd126131ee87f852c93bb340c29649b185ce00c401a827e864314b4018803513620c844dc89dd120a354c4e3853f197e279c173913518f621aa65fc2b913b218740188037197d354e01b8cef0d9a446c34583e31a06279c0c48487247e39bc2af85d700ce078c25d4d03806200dc30b8cbf93c226324eec9b10a5a27744f38031006e263430a89e1a4e2470c3e6475f8c221d7a4eec63d10e63ca431482b90fe227642d5894d13c2271c29f871313ba21aa4f0c6bb0d9a365488d4321864227643588cbf13ce278440c87ef133d32fe01b8c9923862042190cd03138e129c018803521fe21ac43489750f061e444f0832113ce250c65f86cd0f82474c2e8881a9a7300c401b927123a2267a681d0ff10ce439c29f8991131932fe4828c9b85ce09fa64cc6b125fd278601a82b913c2276263ac6e71e2e19da4d8c9a1136252ec4e34c5990d6435a4f0d23d13190c8601a803306aa0c1435a8320936326c44d086e70ee60d4c35486bd128600d4019830506422f543c749dd806a00dc4ba89dc936326c44ec89a113c220445eacff5109127862d58035006e27762bd861b1319273e0f081e300e926c62d585cb1362279a4a4c949226126c629689a1218a4a7443383db07ba439c4e3868b29ae26e23f9c63d07ba15243f949858a9604c48839596927754bc9db42b98b960ae247ed14f092a52741a484f0915300c401b92708f2b00dc019850d0a3a12e424a89c686470c1c191475f806a00dc2d6857a8a5b14b44544323892e1ad4a428795064514b601880330a5a17842ef875f076605e40cc875b1002410482a475f8a5a1d7c47e862313091d7e296860f17aa27840188033070e4a54381816f0d521b040cc89b10ebb1d7424b87eb290914b65ea89e1006200d4019852d139e26c462583b30ebe1ad43ae8781127606641c2830f02de018c1bf944b13ba096414088fc8ebf14b44e789b10cfe19ec8f3893b0ebe2612625c67f0cfa00c4019817903324cec3ad475f939e26c401880370066109c22094610fae05bc0bc87870ebe0eca4e7c52d0cfa2f544f08031006e261421384410f9a1f5c40087870a6a54940b783b30ebe24ec359918d139d1d7e5ea89e1006a0e14a25830f11fa0dfc12c90188a5b00c401b80330a5a0664625875e933f125ca42452d98ea267c0bc83b3006200dc62c816f17aa27840188035218a2774387852d05aa54a44d8929505b2521447e87ed18f71e0c13f4c75806200dc4248c5990d6312e3e9927113092f76316826d0706512c106943e8ff718643ce87fb17b92f560188037130a187c5ea403d8fa600f25eec035006e1aac2be4bd5884e1bdc86a84408003002400080d3179b487405744b582be06f425a460581ae08cc62c95d2802300443024a478022354a510c01119312536008894c93d300445ea49e5802255424f1c0112465276e0089538904b004441249d7802245b2413c011104d274e00893a68627004418949d180222f724e1c011193526fe008910c936f004491849ad802242b24d4c01121e5219600888649337004484d498f802243824c5c011197d260e0088bcc907b004441e4851802221424bec011220925e6008907892e3004478e402d802200b203ac01100e925be2e182db140d25ae34c86e2904727344d2882313c9257e10d895092af35d413d8f3092a342c44a4d0db21ad251628e85569283159435983051085236e0f088da926f31ec38149038c76240a474c8e9259124c60b392d6925b059468144578a7a115a260c69d098124ae37691fa924f1864ac9491f8d6255d2231c65308c5208e31f88229237186caad49198c364c5a48bc54122591b1e35a86c69227186ca1d47358e6a0b12003c147000d030e07380c287f30fe4aef44ff861e13fa049c42d012501962088064857b0af4a7843bd89420ef2488c0cd2ad5243e35e9208921b1af48fa433d8d7a0cf2485c0431d3524260db8a20920f05940b386e6867f1af419f49038c2e4fa2480c62d28bd1e4e359879287cf1af41f346c7860e49f22d1c6250b450a0630b828088cf1b1c23348ff809a31d239ac68f2621107e008841f04aa2f3204dd09f22b222d2030c1b522d5001e07b8118800710d400387350136000c005806085230a447e74871886a21c20fbc1b1028e03dc27483df03ed23e636692588bd717b42f5849723ce540a47ac19f1d31220624d88f48a33126c28c888088d317c42fb846891eb013c02585190d9a141a479ce9108963a4a477c991263a392a474c0110c9a418436585c11b86413484086bd17a90d0635e8340899f1af42679046810302049b448e58022) (ReplayFast.packedGroup 6 0x25724dcc6b10d6a28d24dbce071d4a064c69e49b58a7e26420f7c1ef0451269e213859a934305e4560499f9d7e383418d8eb293333b4c76b84351a79265635b85390a464c5205bc0b713c926360c8818f1c2d26260728074930f361c77181911ca5260669993c51c9d25de72b818d1e3515ee183849702f24cec2bd49738d961b8a4b4c15f2ad1250e4a18e9e8b3705e4a03859a92bb51ec801812b0d964f0a4a8c499092e2cea4a7c489090601d24a3c5f70be20124027846e92871b34281888f0dbe0fac8d4493f8a8e33aa497c53f0a862972475c8eb1dfd24a66b98e3d03263c1a492c6cd22352476270875492332a1c0b98a04920b3aec76f86571dd1115e1ee84568bd318dc2f4488f8d9a531436f488d8bf217c48b4470582f2543a2f7c179279916ee97c93490315164e12f86230bdd10162ba84050b75158e1828b84858f0b1c829860c8a0f18f487443098a0e0c245a745078ac6164c58d888f1616141c1b986bd0e0a223c58585630b262c6c28383730a722cf4446833e911f141c0b78a0f111e2cf459488e3288d223e2b185931636141c1b98ddc8a0f283c1848b4f0b262c6c28392851615141e1848b4f0a0e2cf424b888f2502159c3c78b4b1fea43141728b4c91471af418783852725141e1848b4f0b262c6c2b182d50a722d3431b850715220e5c58182df19d22c2c187838506fe17e47f94507941e06741848b4f03aa05cc283876716850c2659485931636158c30f88a315220e5c1848b029147151c47b45939146164c5a748eb9ad638d22c9c593141d22a629c90488ac723ac5a688a90ac60e547c4456391d6158c5a648a991520c3c3768563120a14ec7db490599ca158c5a788f916862ca447dc53f11ef431c38748a9963622a481d48eba18a219c38e88eb26022d3a475d0c510d2338c4518b1b2a2a2c2c18291e7167a14e47db48a391d6228a478c4870abd164e0bc92130f561c84594861f2a4a19f42c948eb941e05e416a88931699158e03188a91636283c1c28b0b05aa2ca459e8563168614fc473c99111c74a0c402456385aa2cf44548b1b141e1b342b148a985aa228e5948b3d104a283a44cc6a719f2134a449d3912189223e35a920e911b0e14972816f27ee4ffc446482582f21e6624b81fc8ac7125c2b1838516160c141aa92811432460c3c78b330ace1e645a58ca5042e43ea2b1c6eb104a158c585475b8a8e0c340b991190eb5158e08b84a7060a0d547bb91830ac631cc6688c7d28f5209625388fb0d7a209418789b702de0cfc9fb8397111b2c0c59494470e4221b488445078d6e1474366849b2b6214e48c691b322d6134caa28506910f01a41b045858c6e097c17392b50a5a402441a858486470c2c9fd93c90645220e35a83072b2921ee12f92ae8527188c86140b981720bac1494873860e458a40cc3db0c612046386901d24ed1fee31e863716fd1fd6197820e8fe7094c127829c8fdf0f441e986c509ad1fb669d870e8fab17942f195048e6f4d9421a87368fa30b9c16d8b688f87151c29847958ad21ae4353478191de47748db475f8c5a4b0a3aec1cb254e0722363c24d0679187636585bf0d721b822cdc17922c115f60bc90288a4b1b2c2e3852486cf1a141b344eb8d9618c42e083db0dbe1434275443d8d96170463b843d19f915ee3f4878f0d6a045c3639307096d14b612f863705ce53a4a0b42c5abce0b14a59850085cb189c35b82e51279122e245933e897340bc9ab443d84aa091c4c343cd8b364182090c3cd024200b201ec0a5014e008492b4035807a00d21e1c6cd0a3a3ea201ec52d13920f0c01e87fb13010f0e01e89890c7a44ac15c854312e50c8e42a86f686430d748434285882a12420ccc24f06c100f630f803d115100d62968321050a0f0c0188035033218bc31588eb123223da0ccc6b70ace00d4381832310f6066424b88e7070a238c35a888286471adc38193d1266600d4019843d111a0c8c443443d806200d401b8199128e249448c86b512ba34e44cf86150fda25a43e9827d0b9610ec14794fe833300c4019817918961d740cc43c3850a00c401a8033078623c49e89333125e253c183889902f2312ca4143c38a720b5485191bd0c5e223c47b875f2c022042142c57d050a187431183c30d6e1e0425c89b513aa14e46ee857b10321f5421e457b806a00dc80a857b127e16ac36f86e706624b6a3c0c2850c56428c3ca461d806200d44bb89890a720b9c13f91bd0f0226043e1875e850b15f4142898905ce00c401a803704fe1e043e187eb19322604315899f11261ad462589292656251a142c031006a00dc311891924e21f443eb87eb0f0e267c35a861d04fe0a14173825f12d20e1449f461d806200d48278c9b13a915f61e182d50f2a00d401b87ef092e1fcc4c086b10c3a15f48c794848fe70ae450c89728fdf188c0188035006e49c448c87cd0fae20043c3899104fe0b64a94853f29ae26649af89948fbb19349aa4795806200dc4bb862313c10f0e01880370a4614741e189a712ee188c213849924e21f3429f88010a5d12e63118031006a00dc173827f21e249c21e1c50d006a00dc01983c30d6218742be88190fde125c25c43c38f2a143401a8037006626041e188a30fd641123cac50d006200d401b8033237a153c1e187ed0fa61e0c13f82d9245a0b9c21ec031006e)) (q (ReplayFast.packedGroup 6 0x36ee1af8dba9c87253436f43218642468a202c23d08090d0e1018342900710a440188489c7717dc2ff86749c3b3b6c72181911af5021e94480a5278a021c2354d519cae362c0c98f1a9a873b9c6c581911cad34ee69d91089a6334c470e8d5103223ab2698cd431c1a063c6984d43832606346a14c5baac238ea622c01b003201240258185188a316c43c4e9583160722749c049009e07fa748c497216539ee7e9923b1e9d39e621393d885eb0bbc178807485e70bcc17a80749cd30efc28a41cf839e0dcc0e44dbf8c7a43926ddc35d00e92f5687586f517aa215266ac3550fd91c96392870e943f28c45208a6b19aa287a30cc619061136e69478d8888ef097c23b41e783ce459a6d1c0491b7106966dd8da31d2e06946f54db78c26433c9804da7835e36da6c0ce451afa064476e411f823e38ba6a5c07b013532ae6a58e2e87bf21041ef875298df36040c98e48879316d41e448d59cd232aa45ad4ef11a9106e6df8da7083508b606788b480070364001409b81ba026a115c22b045931b634a8c6c897f12fc6374b4b84aa2d2a048c0910315122e325848a8b0b18542c248e9809a23a26d5c0e91b5531f60a78c7c9cef10541e847f5849e1fd2260c697098139ce36692648413174c10443bd88560ef231dc63b28b939b60a695568c7f00cc900458f8c7e163a39fc0d50e7d39a667081a31939368e0d381a91b45398e0c78c509cbb38ac0c34e5ba2a240a272cc1cf283e04240164e419ea20c6c79145fd8bfa181c2374e3d8c0211aa710ce571c423e0a25ccd891caa37b474c84b9108112f625e8f629c7707fc19d8e358c0617ec2354e2b8dda48da710c31b1e75382e7ee8feb1ee520ce70588332b05385e8de94b29c2b3f646c384351f89384686290cb2645382e41982a10c021192703c053039538162b6856b0c0617ec855475f85be0b9c580433d9c763c140c68eca845b4b24116831106790826104875e9c0718dc960865e9ae335c41844df39be63abc73c81ad1e3537ce6f9819f03463a6a6f2cf191b12063c7724daba68a4b8a228c4511f95369e0d481a71b4d2cce6d58ef88b132ccc6f295ac840b08142c44e0181a6037c6e34dbf9cf23c6c0d88dbe9bfb0b1c0464dd586e6420a6d4c0d701b23daa3d1c7a31e11218e4318da8990f321c39b8dd51c1d378e00a86c1071d0f4e01483d2802b00541c74cf98c26185452c40db81b633e2228c4511bc537ce73381a71dcd3786291853a9bb73b9472a81911b113636a278f0890c736340c9886298db1a3463686e09a3f036406f80d31a3d352e0c98d64997b376c72a4c5d831a3b4200bc0171a95316e62d8c5c81b7036c65e4ddb9e3206347724dd7832235d26eac1931a89373e74e8e7f0cae3a526dec6b724b536d61608e40988f311c7824da181d60ad269ccd391e1d36366b28d8d0cae360a69cd1cb1db9218e7178e590cae393a254cfdb1ee2195c7f441a190c634e40d0819f1b41003600684a91b6606947334d9b8caa15ac2b495b31a3112a60d084a8938f271c6da81a1033e366a6dacdb5035639a26dcc0e5056923d678c88f51dc931266248f189b63172403a482b90563d7a6d5ce2f031a3aea6d4cf131df1354e9f68857030a25f46a94d5f9de6357c7154d718b5a28426afc1931abd34961878276988f35c40c78eca83df41840f78340802f311c00b818f1a4934be189907e98e3059c95f4c6f882e47aa145c297051531266dc8e0b031e34ba623c0171c0531166388c4918de31140c68c469b3f09544c4482b9056373a6ccc24703dd364e83b837b071d364696683732a15363e2fb92169ad717c4a7d429b851a0a6a6b3d353039d279e12a9412906717dc41943ff87fe279a6aac16126a534ae0198037006234aa6a9c08908d5352606e80430292424c9bb4d399b6206947314d2788d60fc60ff842b07e134760218047008a39ea671cdd31e1e06947464b4f969e338a44ec03311392626024898890e33aec6b288711ec92d3e5a781a1033e363a5a7cdf50356364a4eac9d5169d340e4be904299f333e46da80cd1a91038602480e100e933f61268253068133e606a80cf1a3d208e41188de99cb10641d895e70b7e0fba64cc14f1931338e6c88e01034a37ca668c04f081a01d265fc0fd035a41f265ec0d101ae347264dd2b926ad144602185109933054c0a38e7298fb05240ab8dfc98f70b249644c738c5a312e35c90308e9f21043a792ca96ff112c7fd92f107f112d60de906b096910ee04a843a96d3219c0b990e70f851e2e3c58d26969f398475281a51b5d275673681a1033e367a39bc18f031a34ca254c19f034636920fbc45103ed003600689d51b3100366d48e5b03623ab2004c4a9095e00240068736969b0fec22481f6969719a4317830093cf11444f34b439fb6362421a8fc6967b371c2258f68966756b422684491bc12ca611d823f1e49000e200800292af255c7ad411f823e35924f4c6b913d12bfe1738afe9637250443344398c2a20543e984392a8e1962585c6b524d92c0e2ad85570a8305a407888e48a6312642a08530952309a42b4862d0c19283e328924293cf03340fb49e583d6083a15fc0fd080e1d52047c089011e0b4a144c1e9057e10642c0908125a60a224f0c10d26511516064854493b31944a1949d5834236f24e3cdab1d42069472e495da532) (q (ReplayFast.packedGroup 6 0x39b226cc4d91855151631790a327a205e49178c2b174218dc40840b78fe209542438e930fb202dc46d82f28917236c4a640b78fe2121c77587d91446236c4a680b7022a122a142c5fd050a15143038072864b1afc19295f88c0f181c5e18bcb0cbb125c50c46078c0e1adc85c84990a7e2f1c5d99179100a1c848a7886d09d644d41d945fd850a15142fe46078852109c5d945fd8bfa18dc214854321d22f2c8728bb68bfb18dc5e18bc51765134e39a84d28b371974a5444d389a63f2c2ad4545850a13142a2922f104a2f9a2a2d22f1815136659d858517e113162a184290b35101636585bf0b4d0cb635b8f3a850b01cc2028ddd0a7257248c682d50d821bac291930d0e6a135c1968331098a1b9c365806d050a155a202c073002b14e436080151bb90dae33d836a86cf07fc20985fe80e715140398367080a13645ec85fd1dd62f8a2fecbd3177e172631b846289b32efc5ec84990a7e45e4390886d218a2f245f144058a8a01cc2028b6088c714fc872440597b214fc24c958b10ce439c8bc8bbe83fb05e40fe43e59e1235d40c78ed080e715141b3807307c9087e32986cb2916087a1f2c179101230043cc8c2c86db1af4388421f8ca60f9411089ce80cb07fc03281c881231b2c2e4821f236901ce7e785230d7617f404881e303c201cc2a983110bee10ac1b6922f13990db62a984830d76148c4a7888909a646ec2e98cd30dcd0c46aa69155163901ce04881e103c63f3c2fe80351dd61aec2918653017e447c71a93bb03fe181c305842d07e204544de944100e60c441b680730d76148c0bc923f0d2e136437395c712b60ccc63c8bcf1d8a36b472f8ecf1d8e3ac47648d1f120a01040a6840486db4c8497b869709b10c463d781b90452118a048cfcf0bfa1aec2918653017e024424188530622012c00d8e9486233f3c29186bb0bfa3e140488489017e194c241885301460db421586030bee120c24486bb0a4602fc0e4831126421a6434b84d90f1646ec1c8838f041a36ec1a0436d8856180c30586070bee1aec32987af131e49fca858699020613648dd90f72a5a0b641b68dbb1a5e0d04147839086db05e4185836d187a3d745d64f85817e553458e89bd0ef20ee40e4932109b1024605f8e93223e38d40ff8fd1137a1a5c26c93210392040c04845fd8d763f3c329856b07ca1b2ca458221139e3f447ec8653291615ac05f954d1f0a340c2fe8fcd259a0c427ecc6cb2916253c0bc86bb0a460fa4a43931b0dbe0594a19930f061613641b6849303fa30027e8c653017e447c9dd860724fe0c42110c2210b9250c2188c6070ca602fc0e49321021a4bdc4be951700d20c44a20878a9f9f2f247e7922f16f53f3e13290a70f523f4461f8c010c8a4acc7e74fd182f254ca7e7c6152aa531d60e9855e97933bac63a454586ce15145e48eeb890e02fc9dd8e9311b63ba43ec82f498eb121c74988db0a4627748d6894d18e92f261cc84871d26236c4ee903a8e2336ec371468388e207fa2a2c9c9064613bc5eb43679dd61a0c0bc8d1b06ce306c32184290192561438843679a36151217dc17929aa0bec809909d06cd1a0e5e494bb17b10dae340868306d614d2775c32309de2f545e144ef8a7e1c9205ac2b70442473c4d9852b1316214417a80b51dd50d2624a83dd10ba216c8a1914f293a44c485883490b5646442774fcb8aae078c1424c738b7e31cc8ea4fbd9016451ca404fa7a082526c87a4f858ca2088c2d44f77902a1e3413282df295e54f42239396907320e4a1a436786ce51a27b3c35527593d7e327943092070be46658902907f2d7441f90d293cf172c13e89e70dcd3d7631e8ce89ea3034c80792a29e9f14fc8064f499f3a3a1c2708fa28eff52a43bf9228926b431449a9280905b18544164f4787ba163a79dc01527291a8e34a86a298e7417c6394f278d961ae49854f2584e2547a659c399217d1cde39b8cb29d431ad47504f2386164572790d5dd195924e649c8ca69e3f1934753c2ed2809317671f8c5d1e1137c694292989a9b3a9c77c4d29870e4a5a388cdf10e21320eac594e32951217e390885f260126de6578c830326314a4c6c9b7131a35340c68d28907720ec0e44311871e0e441888203068125de4bb8ee69e3b1b7478f4f1b99563be26b3cf0918ba38fc4dfc4c91f3d09d66b381cc83e309d418a81f08d4b1a944df40b3a12e02ca2ffc5f70bfe19ba78bc6990dc13c4e34786970dc13c167468f7b068e3d22775c345225139ae75181ad1cd539c627084df1ce1386663e8c991c31386e980924f15c926fe4df838091333bec70d831b1dd5127624e910e8d471a3435186a11131279e127820e8b9f19a44f345cd8b9e173403a4eff882a50b2774ceff1dd24ef277fc64b08d64ef42e083f09de7135420a920c9bef05340a981591bed030e061802526fd3bb67ac8dcb05563d0a6e8cdd11db51b6636c93728233054c08c4c9b80ee326a774c41303fd3b7e07b87f69daf456495143e58b8e1b2c1f291d8840b18b41024dcf8262373a769cfe11d32138c7e943df89c60f7a4f2d04d13ca4f6a765c69709a52a463298a908c431ab435586af1745186631086189d7f17e41684eb38c6e4392757c4271c3d14de31b903d0a6d3ab65058a3127e629b2750c30728c53a7655c8abd078a2ad243dc6130c6e21ea74bc62110f5) (ReplayFast.packedGroup 6 0x1dec603426b8d9602440ed826b16f62e0c7578b6a84d7193c1358c3f16a23d3c604426b8c8a08ac910886b221108ae5a48bc5165902468f88091072e1fec386886721ce08ac5bd853f093245e45b5422b8ff61c3443390e710d6450c5ee828b070608ac135428b987e30f49f08c3884d714fc24c91791e86086c60342678c96021a12ec487017e142c88f8d47210a17fa10ec00100ae0c3c35e8015043a121c3258bc91d26092629d953b0aae078c294898b091636ec33b85ff0dc233f423292b700524b8a10ec0150002087400a800104920974277826684bb13bc12e41db872e02fc85e81db0a15099e4e48b7884bb177cad08b46849347c45ee944b072e05bc04887fb0e1a219ca87871d0f3a4c0461b4091a3e20e5c048421d872e02fc85e850b23e2076e7f68247179e09d2048c64f0d96522c8f8944b02fe06040e280910b5209ac1f44091870609b432786cb29160c3c964824909fe31e4048835f129e4eea02bc25d002a00040ed805704ce08741cb90bd0a160c446cc8c4306f618f421942678af630fa10ec0571c9a08745d88bc9174e118c5cb421d80ae15ec5c18c4309a214fc82e88692b15015e327856300ae30fc5d88b83093214fcac5886920ba08746528c41042e50ca0edc001002a097431b826703b62eb45d790c510d61e348a1881505162d5c1cb853f1f710a2e16f821b055a0abc87e80a90bc20f6c341865e83b70974000801504ce00d431b8445033a0a2c4e58c3d19d2076c16c85928517000400a86370516519c85e428b84ba0d42133c6370c9e1b2c02b826705d62eb2133c0570c6e099c9eb8b7a84cf193c02b8655093214fc14541db8c6a0d5418282df089e086c2d885af194a500c3cf905d04ce1e343da82ad074607740ed8bcc8b2742f45bd43518c6e543424c853f10ce439c8bc8ce905be2daa175cb57218a0b7c435922116225674602863b0bda43a2145c28b2b3a0e5417c913d1eb10a2e2c98b7d16364312141c21b0c7a159c1828283108620743cd84e906a1097600a857b002a00042e7828b04ba42f427782d917563d7461d428b8b9e005400086ed0c6e178c0088271072e02fc85e850b0ca60b6447f8247200a46841ca828b1b6e0bac238898b11b607fc8a681150dcd178e27792fd16aa177e4b193008b9f005400080571392097202bc64f0d96522c02b457b890e2f2474988db13ba0e5429d8f9e87d30fa40164563890e4cc415b85c10c524eec7eb867686230e5ca0790bd0a160e541779005234109762778b7906222eaa10fc40906b20d6c0ee942a816b086c18283552805015eaf28397017e142c10f8223039a060472c83e91a05005602b8001002a0e5c68d8fb880af005400080b52a46346c02b8c1b16f6158c5a4825d0c4630022b1c429289605bc299872110da562a02bd5231a3656a4a918057289610ce0b7950e816b005405a8c1b175a346c05b425d84b610a450c8681200e212205ac0152a46346cad4849916e2562c43390e722f22fba02bc25d1671005602b8433000213bc5ea830f281605bc1cb91f11662454c42a88011fea431400a89970d7a02d487f8c168867000402b8433072a0e5c7c4443397aa00041cb84ef1736487c42d885520ba3fd465290c5042e54d460c40578002015c21944d98c8248a202bc4ef17aa2dbc02b95a1166110ce2778bd517362dbc188c6af25210a0e3228305244a546a130c4d922f1097624c952316e2211412d82db10d6219c437878321ce1c8c1d4852f0bbe0a0c0c7950e80af2f548f88bdd072e13bc5b78057182902de2148355060a1c3c66a886910ce1e44873852f0cfa0c7c0c693cc80e719449be4015989e3062000c073050a005405b831106d62c645db809712b22554222819d17ae0b9c21384330a722f2c2b180bf0ca6021c62a8d23084e0b9c31b80970c464314457886b10de0d6c1ac87d32aa61c8cab29271087e097413083a907821c9c00087148ac72f5c58c82e712062d6a188c073050a005405b83110af63bac1428073002a02dc188857b0ca6021c05f82a9088a06742e7856317a22c7c24a80970a7e26d45f08d21100e034c3e980b12aca4dba2b1c3110af602fc32985cf010e18dc2b180970a7e362a2e7cbbd1626126429f863705ce185c8f190e9106a108c868457b86d60be42e7857b16be2f4432284628af718dc2b182e70af50c4616a83110b9e3abc5af8f4f163d173e17c8b130fa215ee29f8f728ac7118c58b40b78ac618bc85180b727a22f2c5eb8935170d158e31790a327a202dc2bd93030846158c2e789b508c6172440285e30bf9173e70f8bd08ac712645de8b85176a158c29f85e88af74f441cc857b0b9e14fc4da85c919ba20142fecb8b2432479a2e7cbbd170a2d642c9c63727ad15ee5da84272afa43a22a2c25f28ae1df44009041109d0c4635b85392146148c45485f7043e0c4226cd4b529510056039828506d6005403984d9245e15145ff946f168d15160bc849728d6219c86244d9a45e4f440bc849728d6219c87f86b7218a2eac61d86cb0af500560398285002a0dae31380b7816e54a20dfc42706d6164a00ac073050a15140bc819d245e136429c90a3231a377429180151152251c8d68557261a078494784832bce46ec4a78dbb093a3f343bc822f0dce4c840df85cf1daa39841258d1d1a7a3b6475b83fd01ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec6e0899b0ee61a441bd8056894300442fe871102521b3406d816901d2147422f81bd036a45346e087730d1e1a4435c850106f61b6c1c78f870aa619dc7ad8f971f4a3b44a66865727e9117e36685030b261414027888f111111664d48380887b24943db868b0826019a06dc0410a3a0042020c5fd0022010412985370b26140c027855f01e64d0420780750e4e1bac36686df169619b49398458808317f4008855f0082012407387271ce6095c20e88e50a6e234c22f88590922199c63b40418ab6157c00885fd0e2204a4366870709ba1c9c35b8e7304ae107429b883b1036140c28293410942117402081cf055a413c38180631286199a020cd2b09fe1bac06d927f0c4e1bfc3158d5f0bb210f402085a91ada08cca4a47278ab600442fe853b0e23249438887b68e2b32e4672868a8e0f17f438382ad25791c1e2fe80110ab64bd441d82570e0d1c4609b8dc08e0f39cc3db853a80af0e3c66d806500ad1a0e0e7904e8d03193417a846c8cf731bc78845fd8bfa18d40084037806600dc72446358d9a147492446078d2225aa2fec0110bfa1b3428e85df0dc606d40de869106f60e3c7c445fd80221474737853b0ab517a62eb89da89a34ecc3d14345868a1342269c4d31a9d178e7788f628bbf147474f45cf8bf2325a2e3cdfb031a39922d8c0ed288116be21a91708b53356c71381931ddd166e37694b689ff31f427f45938d121a3c282457b81a6158e22692a289a309a426882a08253014c36681288a6f04dc1b045078c5e4aaa19dc4f7067511462288449089a377a27fcc991c3205346fa44d389a634b40c78e0889a7064c0c68d3e89a3491484a82cc8253446c094443d887a3c0a220c4411ee9010602180411b3912b6834870c8917171c6d8444f989a329a220ce81068e3d0221ece39032635ba094c12b02524a6409a43e99c663b040c88d6880af015c76842eb82c6467a156c06b110d01960b192ce80af375c71f401180ae00446ee904f00ca000499986eb0d6e018c3f085f312ba0bac15640b58c8202d21d1c27d051e4d521bbc3991f710dae0c88ee086cb1eb41b243118c4a4f2a145c22b1979021e9a38dda80230054043801106220a2a1a8c4990a6d0c4616a86c1237a265429184d2851700540088001010e57248de93330dda1adc49e895d055a10a48de83110516535c40387d329760d44a688b9086a3434c4678c368517190c21490e905150c462a18951224e1c8443683111caa435c08b8b0886232d04a868b3a851730ac41f8bf08023005437e86ff0a7200040439333051610f400886430852150c188835129ae201c39087d310da0daca5d913517f90dae04b8623119e11041df851521d244d461a43518002005429c801106a252ec5f843518002005429c80110a8610a404b94bb185208745b983970c9a53b46bd431192a22862141cb0b123e0efc28a830880230d441b5849706222f9c5c68beb0a7e0a0c5b180112242108c471852e85072e3435a849705050c4621383771736305c828821d182a2dbc2b4831086ef188c04b8427136a201c3e988cf08820efc28a850718390dae5cc8c0b17ca126429f8c8317c245e45b68471100e004489085ff12ea16ac2e5925318190d465918b31143a2cd2188c5150b96448477f85fe85171bf437f853926661bb413b828b05d70bac90a8a1885d7150c214864321d20bac41f93f317210bae584835116750a2e175828b04d630445cf88e717d90a2e31b831105162f9c5c6853f06a3045c72b428b85ce172404b8b9b022e0a2a156c2eb055a30445cf8bed20a2307a156c63705ce0c441a88b8d055a2fa21a8c5c9182a41445cd431198162f145f242eb966e2c8c59785c916610ab69ad811722ee38ba145ce2f286e34ca13bc12b0252400c6368029004e50644ae426b8a8614fc60c422b814a1d6405341db9dee3ae40c78d62810f00540008065070a0c3c99693ff010e09dc17c9515250a37740dc83e72106204c3d140878d7a498a032c01500024ccc043836b1bba076c032822b055a0a2a115c2f9210608ac801878b125205bc13582df05d50ab60db817f03721c1c79f85531d264eec4be8e3d227108ae84190031abd021e000801526660dac043828b06e6076c1b582f91ec608ac7dc428b83c201941459347024614e48c689950a4600a48dd85568517076c1b582f9023e350c115c26b05be0b6c29f8b46810f0004032808706ee0dc47038c86810f000400a808706e6076c17c806511524ce425e83731e3608ac13a815f039d08ae3768373283e291c0bf83750d6e22a4a5e86ff055a1fec0b7828b08b61b7443182eb2a1e08aa175d51105b62d1a043c065190e014c04381ce8517157c2ad86ff08b5021e454812b200631b41454065810e193c032425d890e189c325952905fa19ba0edc25d03b50ab632786cb283a1832145c05303961bb435b88a91be2257477e862b08b509ae29f822a84934ce4a29422b96022de49f98b54843f31241b98d7880cb4a3c94493c5255601942af421d8c46159c12d86410b35024688490990eed0056000801500ae02442438e930c960c3c35e8bc904910246000801500ae087404881db04d61fec01a913d088a08ac5bd8b8312422e04582853f0c2e12b47018bc518be087c708422b8ff608ac5a88c430efe3022115c22b0e1a21ac3c1878d2952) (ReplayFast.packedGroup 6 0x1e7e53b94bb14c91e6e2fc86010cdd1e6682e92668eff33f4a0941bf82f206fa1f9c09707e51c96a2d83d68adb15b457d456f8ade1c1c4e4868c8adf15bc3928afa8adf15bc2b6477d8056008c217477b8a8e14fc4fb4777a05a44d45304759864655e2339c6250ce51c9e2a38173240d1c4617d8aba8db305cc36c47078a7e2bba36cc533189e109c60046a38c0632e20adc39d13aa056c4c646a183aa05cc7f741a1969e12bc0d0453195a62b5c5459051154d110e0b98531088614cc2138be68d37151c88e456d8c6e15b234ac6af2aa91a3639286058a7e151c57645fd8c6e17f2301c00902ca471436c45fd939217ca2fdca3d178a290a2f9ca59178a29da2c7d12722f22b122b7d30110aa3fd4888456d95de2f1456840b3814e50dc03580b28287050c698456b98ba0a5464345699cd6068c0d38e5e84970024369833683df092c0f740b3a5ea029405382cd004602ca288c5110ad2369c7524569834606a46d745119ba23c32282c54d0a9629720a1d2f5001a0504a3e8142887b10f473743518a7e0d421b2c64506c90246322809089ff033464d42218ca20882237d0c7222111b62c98942889f00c430241939cb207320c7c68f111104f61fe851081f72fcc4108bf4808306ec8b540098012063c2aa8041027a0022020c0fb00130024aec804f0096010464888a0801300240c785530326113c09ec51d0279113e07d81938d1a1a540c986e28013002466b4193831e1a5434686df08da17ec301818f144237a423281928013063c22785550011113e2278008827b010423740fb8aa2063a004d05b031e002434a868d0a821b8a004d05b0d2a1a34371818f01f603bc34a868d02d2390c27f880f0662002207dd05b0d2a1a34371813d031e01042b5856f144237a4660850506320cc4197933701f514160c784ff82d23702237ce05125e343a0c7c18f1a2104fe07a813e832701040c9418f831e153c0c7844f808214747028193925e34520c7c6950d1a1b8c2af81930abe1a8467783bf0dd2010467786950ad217cc2b5868d0dbe26740c791492352057c63f93412bc232445288a71078a299a0c9c165031f11c402086950ad217cc2b5868d0dbe26742d5914904ae46a463f848f13ae578403388ad2bb2228444b8895191e0f74212858e827b33bc200840319fd00266778d0b080601046778d0b1a0a32140048c5681f733bc1df8d0b191234146668c8502a6037c393889c808333bc2f9813d0082064c28e85230a5631c44d78125004203ec2a885552ace381400a94f318a2343c6808c93193e150c6338401086a06b47a840fb8d1a1a5402081930a4631c494c85290a56147409e85f30bfa113c0c7854f21b214ec99580011b92368c29f80fa8327010434a869b0d1a064c35186670dbe2c0c37141938326010434a85690be615ac34686df0dc626742d5914904ae059423791a918fe123c4eb939d2bc2019c00a8c91104625fc87789968327155c02086950d1a157c371846d032611be2f9868d0a725752236c68d0d2a1b8c36f86a12bb2141428041938abe1a3434a846f0dc5063e6578ca1031e314a07dc56d0ad638d41fa871108da2b542a38cae8083344409e85fb0be6010428e85510a9e13fc70289b7032619bc07d826a8327010409e855109fe1b740c98dc881f7064c68c40418d4233bc1df86e90d2a17cc34680410aa61b7c371825702d214ec07d801103c64cac4b88501000114166f48a2088df1b7c00a80fb82d217ec2f9870720e101062af813d09fe1a8467783bf0dd21a542b485f30ad61a3436f86e3133a452412b91a918fe123c9ce95e100ce324423780fb0a0a010499680008a0b1a5434686df0ade15a4ac886e3188a36ec6308cbb1676309c0fc8ba088df1a5434686df0dc6095c2378dbb18c226aa237c865072911b60ea8ad4827b1414291852b027a0494010936908da1414291852b027a04940108c710ad615b428e90a11a1e26bc2fd860325ea028c23781c9001a03b42288cf515a911b62828523027a331c01e413d88da04f479093b30ab904f6236856b0ada141428e90a10a5214ac67786950be61a3407485552ace028c00a877525ea00846d08c671a0232046878cf7027a2e7420081f7192511b6282851d08da17ec2a78e05257a55ec955806b1c4603ec6cd80152b3e3452388ccf30a8631a2236c5050aa224e42fd851d0a9e381429185f30a760a543ac846d00d6366c1358d148a0b1a8434a87112b1e1414346877b01d21b8c3ac87768ef71c449d9855e8e231a54350868d0dbe1b8c12b871101d205a43ac89710a021dde00a90708e231a3434a86e30dbe1a8467783bf0abe1c44076899d0eb21dd4adb89148eb303ec0534727847208cc65a47118d2a1a3436f85610dc6107412b80ed0eea421c79045fd8bfa32b2383d4210cea56ea36dc6531275199e00d805b0249195e07692ba832732c4642818d0326328c9df8c568bfb398c64f436b9b0a0dac72845d99afa3ccc13d8f628aeb198cab641e78aea079a2d4cd371cce06446ff429d9ad60a746c790bb042513fe4068ca6897b0c0425e426f80460064010826f13c51286008818682733c3c722818d1db9036e8609197041e00ac1e840578d8246f48e34011802217f406d816900ae3704739405780221b342fe80db02d2128428e81e308be012c09c81bd036a)) (q (ReplayFast.packedGroup 6 0xb9406d8a6b14d21acc0fc91350de621a206dc5cb04fa279c37382012b8e036a007c29300a217f49968497001e055c55286b502ea05de2a1855f090e2b120bad32d154a0a8c544862702ea163c29787f10572108c2d58acb11521e9454e417585ca0b2c5664157892e4cb43e1872110da151c172875b226a2e4a007c2a3265a14e438a800e815b52c419281f3074209fa007c28305ca00d410e800f0a7e150c2af84870a620f0c56a400f812e045ca30817702ea414435a8427092e19544c88be11d22201c402880b080e1f4c8a187910ec60fcc45a81f503360efc1e0800f02ae037428a87170fce1ffc578873d08fe144c130863d015a115a10ec427155e087454c864d0622150c2af8487154d0c46213849713222f8440384710fa60c444678aac8507125c54281170e4e264440287eb05051c9e2a1855f090e2a2a38ac49705464cb40b987c310161d8c8ef84970f861c84436854705ca1d6c89a8b0c8bfb014429c85fd158e075439345fd80a20a8c29c85fd0f5a2a3417287150f262b8a3d6c5430abe121c5694793a38245e238ad32d15521a1424c8adf078639cc1aa8ae10b561e4a2fec4270a8e05cc299872110da202c3b182e523be44d459f4583a1c64fb4a0c42cba4f62012149c05105260b2c02885390b0627f44fa89f113de125c2c289eb27a227b418386b50d0d160e29c81870b0629b452b8a4928f23ffc51c93d11425160e2a3911110ce439c262817b1dcd131651e899114810b2ea7584c5092e17f4a7584c5030e0b2c19bc17912610b2e0c385390dd62ad42e48abb0d9a39cc31a85ab066e0b2c62e856b012a1bfc599891b05ce2af454385830532206ca5844c5830e14e43758ae5157218dc0bc950f098a3b747688adf15a60e7437f863512ca194c2d882ca85270a4c0288539054619ec38a878194ae1cde50393f314591c5629c82a30cf61c544fe89eb27e627b238ac5470a0f1adc283872110da44d48888a6d14fe1b2c3c0926f0dbd141e4c88eac85270144149850705470e1c15145078a7219ec28387af154a2b3c9f98a888a0f14e433d87e10a72141a33dc38527ee0cfa149c0510f5a01441c386fd070a1ebc472829315622a5408b809711ce14fc2af8aed08e204a44c042938a721bac31b893911f2157c238871523321cdc33d9447078a201c1848815052524e631b84270abe11c421c893790d64312472c53915ca2aa49f98a8c8f5f05cc0ea923485474fdc317826d252a50fc49b806b049a0a8a19fd04f067d1eb6827853926661f843fd85078bf24a4c62e85070f450cfe19f92848f3f05cc4d04715a7664a549e244d189a23172346c17302f22ae22cad0e30b29171e2698d3109c2137c2e38e708bfb2b3c0fe8ac08be717046e142cb990e43641f240c9a30e0b2c16340518abe03242fe8051091e121c29d843d0f3d014606485fd0abe2a0c31b80510be517f6064855f0bfa123c243853b087a24bc3d745fd8bfa157c028c0510a7510f63db8e6f04ae10f2028c68d124a1edc38a805100a51a3624486bb0d9a24943db8e6f1b2a23922fec0c90bfa272452b45fd8f5a14fc2fe8a748273151c2a18adc8193157c29d868d027203240c3826f12630e6c76e492d87363b6a137c17302f22b0a004c00904dd195e00486568cc300243304575801215d22d8c0090b61166e004859a8677002419d406580120192175c00905d524ae004919e868700241a149218012397248fc0091c5524560048dfc921b0024a53490580124bda481c0091b210a6e004829a91ff002493f44b5801212d2163c009058d23ee00489e091f300244ae428980120a22471c0092a1512ee00484ba9153002449544c18012130244ec0091261223e00492ba850f0024143488980124e92443c00913c52196004912090c700249d7485380124fc219bc009066d213e004890c810b0024042445b8012116a422c009259d210e00492cc866b002419a432980120ca241dc009258d13f600484fc906b002492c410d80120432411c00925f5204e004929e89970024265480980124a82046c00901191a9e004908e8c1b002483d456d801218320a1c0090d4d04e6004853b0dda04e40a14525872e142c85e91f12b71050e0a1853b01921aec40e8525136615b457786d9a9762b722b6cd1b0db21c844368849226a308a292c1430192157c29d881d0ada207468d86d90e4221b440485250d961244a4380e723c2106a0a1c55f090e14ec064881d0ada151c2af853b0906122435d84870db21c8443688090d96521c36f95b702864ecc6a848098fb21c4a09cc01102720052388c6132a851a6e366836c8193157c29d80c90d1b004402880148adf4314595405180121a2c73789250f6e0d741af894f0e2a01441988cda82730c3c47c40c98abe03240c3853b073615bc27788090e223e2409c8483091239bc49687b68adf05cc2a38eda819315bc29d8813019213bc221cbd515a9032629d88130a8e0324221456f8a76157c243881d0d1a1a6c2b7481d80121bb435d8e6f12d22492409c9250f6e45ac38a480f877e4ea2406c4990a7e40448f186af0d5621545188a6922a62f74505480997aa0bec55b44598d7a0c3c22c47c382e61f0a3fdc30f23e64fdc19f469b82e61a6a3ecc6370c7a310a3e8c6130c3e295a3d6c46f0f591ebe47b8a51297629323d6c8fb14e9) (ReplayFast.packedGroup 6 0x2b22157c30505de30041aa82af176e4ccc59393f317fe0b541728bf117fa29442b3918282b70bbc600815b05ba141c5c884f317f64ccc59393f3102e128c5ff4507a6664cac1c2862b1bba4ffc3fd44f394a20c640088ac905de30048c6875b17e1128e313953685bb2edc1778c0105ba2e449e88a51164e000456481d520561eac82087210f6214d41778c010a721be45f842dd976e0abe18c8a510022128a0adcb670c8a056c5ff825d27ae2e4212ecbff16ce0bbc60093d1164e0b7452882f91eb649441c280010739056e5b382ef1802189ca94864b05b213cc5db82af04ba2944a7680ef01ca0004564818702b50abe13282ef18024f445c882af202d13ce1778c01265a13cc59382a300222942279c2ef18024cb45c886270fe216ac3d282b917f50bbe1778bb70b1e128e9f78ac885df128c5ff858f15920bbc27988551fea481487f8be717fa121c2e0867689e7163c56484f317220bbc2518bff0f3a2fec5ee8b272b421f745b344f38d5e1bd442d885510c241747fa872324ba1c3c0d3903885e30d543578ce9074a176c61742ef89462ffc16c850716ce0bb459382ef172240841aa84f285df0b642518bff0a0e2d9c2f4863d17fa0bc4177897f0d7a262c4d945e98b1e2b249828a508a0f0b642c782a90c8a0e7cad08b2723e233a45c844a3a18a219c38e84a325aa2e42251c58f15924314433871d09462edc5288abf0f3a141c59344a38b1e2b2486288672036128a2c7c6ef002a29422acc00f0ab114d649e945917fd14c60dc944a8a0f2f745fd42af8c8a1ea48a3878d10de43fc1578d5717f9128ea4f8a5088ef1b3435d849b0285080e101805088cf00a4233446d888e2702231c1791dc9115e4fe93ef1491107600888a300010f0678e8676877b192c235438d830e25da1afc53f15550c9e53a94d314d90c967dc8f0f034e3a32188c64b1a4d0b8e8f5879485a3210c0c242cba4d22482149c00f0a461bbc29d4283955a045c4fc42618a8614fc2a38ad4843b18a43064201825a12b20fcc38d1f1105d678f815f90a6414c82b413783121b34a61813702be1b9c27a85f50cc1055e35c85bf0c5a169a09bd067081e4e6c85794c2826b0c1c23b40ad8a8e3aca028c6cd135a213a007c051001e02b409a853911e20b9410e81f9026e125c50c8a4d1b7e298209bca5b2976299a09ac137015a003c02885390dd6080424b815712ca18d43668e7304964b7c40d81352a9655cc6e093d102ea3cd478a854305ce282209ac63512ca1b3496f8e7304ae1bac8d6894f077a019c469813508da1d7422e862b11c5055e0ab8a57147a294431b90e90bda40fa0abc49702ae29d40ba853f235a118c0bb855f0c7a28e42418a7f0d960db20abc4970c6e17242fd8585218a283443393d11d42055a100ca6d149e18dc30a8427218a43a44358a67102a25948648e7282af28e42e48a32826f014409b80ad001e14e40ab41778d6a08020abd32d0d6e4ccc17280db02ae125c4dc821d02ee28b45038a5514a6159c33c421d85ca2594739848d090e17a47144177937207e40bb8201860a066a0fcc8f1125d066e24b87d521c905de5198a370c7a118a0abca0b146229a42b286b3102e19e42d584990ee6299a09bc0ad001e0144999853902ae1e0429c81570abe04dc9998ead02ee29d429f850682ef172451993f3141904de31a8e732b8e0ab46e08491026e234c23695e30d05055e999838526565454942833f209e4ffc307816f07ce070c01583d705c60be42af81f308e2055c527896f2106513478a4157884e055c366846d109e124c29a8807102a52bc0baca1914c5055ea888a67122629c2093c2df15fd02b600780ad0002004435e80510a721bac4b286cd1ce618d49e893c5110a107412b835f049636ec40d89d701ce049c37f8327065e050ca5884a32352321c47186511965049e00089651ce6107431a80110d7a1f84827878b11d617c42fc91a903860e649dc931b05a102b6007801100a20e149ff932d0a724ccc942904f05f234941f39083024e1e8a007c0510526003c0568539022627d44f881f913221c8443682e5226a27ea089c11302f6151c0ab91c92481055e2a3817b149e109c90d916e822728f4520854713221c84436913502ad02b629c94eb015a4f440cd811302f205d40bb8aa528ea49020bac17927a23c044058721228e21b4a399277153254ac4248aa68227066c24b8aa3022620140ba41138fd62c2c1df85151d3902b60c3819b015a2ad4544817702f2396c92040ad8c4e066c37580ad1e021c84436821d02f2025c0df94610c66044c100421d8e4e1c3a056c19b015a08744038175a9ae05d210ec6270d7a1c0c54386eb0fa61e0c1f994a9077e3a7454d94b10c9a0ce4100c90d190d066e55c8ac70f5a269a056ca871546414455e80ad0a8605d62af8487156d02b635a8117012e125c8bc8807100a202c3e987830f221d8c1f9819b077e02b20abc2e50765003e02882930a72003c0fc82a3265a055c0ba89f113da27ac4c8880712ea57ac06d89f883f323c449f41758546055c24b932d02ea281c51685470c4e0b9406d8a5514a644d450c886b149a25d44b087f082eb151c151932d1322201c390897510da05d20fac305244d05d617280db02ea07d4af5913514f107d689a8a1082eb44d451b415793ea151c505932d1462))) (q (q (ReplayFast.packedGroup 6 0x12c286800f0aa63dac2038f73013203a497a80051b8e380422680831d7601ec0d780af0e7a4da4053915b0042026c97184a70e4a143c0ac8f52813738bc38b803302a63d4c7ad829916521bc2041c109010606d40c24099801639fc025850d001e057404c81bb22d641b408f4099801639fc025850d001e35946e38077023e01f608481b5240501de0058e7f009614340078f730aa63dac226840722d626bc030819d099a3aec7b284351ea1002e09681f71df23dc40d4800b1ed6153c7b98f6d09c201dc00780490a5a233400081cf1eb501de0fb8f7100163dac2a78f6d1ee61384007852d1141002e03e8f6d080e01dc6e3800b03ee3be40d48f71001e013c3338f69094e138c97987f680fb01dc6e3800b03ee3be47b88ccf269613247b98ebb089a1d442748f6919be22742088029256d01de97a8049001607dc7b88d6500fa01dc6a6407d8092002c0fb8ef901ba11c40a481a91ee2077c3b6873300fa4d947b284cd26ce3da47b9855f11c24d2c75d407d83ee3dc403c8ebb00ef4d2c007400b83ee3be406e8f71029206a46658e2f01ee01f46b28cab03be32dc3b5876d0ee21ce43a687330e8a1ef43e49343000e125418289670d6a1cbc39888370fd201dc6e38049001e14342598401086a35249b2809f0d3e12040058617079251fa03bd38712224d5c03b8431086e270404c407d9c5e03dc0fb8ef901ba06a466583df1eda3dcc03e9375267a06343b58cc311c232dc39c84e51ed20c1435a84110e5e1fa42598d49045e0d5c7a9816d01c20f1a03ed2f503ee3dcc75d810f09ca03dc77c80dd029206a46658dc70526077c65b809b0eda01f43a28007060a1ad44188721005d0a4e0fb8f711ee6043c2748f69009e137477c81a9025a3d6c19d81cf05264aac14c838321be2acc08b852315cd0cee0008186821f07dc7b98ef901ba05240d48ccf10821d343b581df1eb6158c7b48f63021e47dc1b9801100021af419d4563969a1cfa1efce2f03ee3be406e81a91ee2143420392f5001e371c0278f69167a0f7a1e3c5631b8d07de7b885511eda07dc75d80fd1ee613843b38f6b080e06b43aa41f79ee21c546e381f7078e3d943b38f6b0aa24e3c7b98f6d1c5e06c427084071dbd1c560db81871eb60dcc7b141f7894e3dc48ff8e2f078e3d943b38f6b0aa23dcc7b684070e2a371c70081f726ce3da238ac0e3036e242471b8653284e4e2a1e3c3bf0efa0f1c78a85511ee10f1e3be8e2f028e1d9c7b5875d0f020f1c97a8d651b523dc42a88f730e2a3db21e3c7671ed61e043ae84011b8e380423d87e30fbe1efc39c83c7001602bc0d88f728f03111471b8dc7089a3dca3becf7323fe129c3b38f6b0eba10043a18dc71c0206c4226934c8ebb10d43ae47678aa63dc23aed5091ac91d0e08181b725151cfe97a8dc6835306a473f81a71ee506a60ce8f730352068c6e38ebb1ec604248d7808903a637540c14727a2d64bd465540098c520022392c0e920e21c5c00883311eb51c5e0b480e91c5e542475d80f91ee23dcc2a9855103ca3dac7b6819d0022054c20383190e2e047465f87431cfe1ce40dd8dc71c02158a38bc4a71e2a028c0128725014d1c56270917086cf12141b346f991e63692351c02900ad164e31388648a0319344eb82f50ce90fbe2478e228277147409d877307de1b9c0b486bd0022164c9ae914d037a06ec33b82cd0aa620ac2e143ef8a3a1b3409d87730d1e575c29a41378a3a1b3409d87730d1e575c09b853483f31474a2241378a3a04ec3b986e7026e1af4ae841378a3a04ec37381690ee61af43478e730d9a19dcad7848d090e123c4bc852d0b26140415b89d707de1a8c09b8025037a028c1c787f303f11a8e09d87730d22147433b95af091a121c2c98137037a06d41c043c38a9a12ba09dc6a30baa1b242eb85c10a3a06241e1893d0c6a003c41e813a8de71df410943c3878614ec28e86f30baa175c2e089450ab6209c71446f3890e155a09dd52902751a8e36485d50bae170428e89cf11e2157c42c89d687870f0c3668189290e1a8caf3868a8d47126c35d86cd0d451b2628e852c8d070e7c7dc413b9c5212ec0ae813b235613d2330ca7714ca257c540460f9a6247dc49444af802622ac2578de68c1b203453345fd8a3a2f6a2fdc0110aa2140c00085e9a50a00522edd06103d2425c9be458f8c82086c85b456f821a451229ac00f0ab50fe61fd84350d920fe2296c04b1e9513ce366884e894733a41aa90c505d212b443788930e4651b220ec38500210a061738a0705ce0a0458982dd82f2224a140c28102b60b9c50382dd165a10740088b07222a2a2220ecb2d0dda0c3c170847716490b761738a070caa15bc4378723083a0e141738a070caa15bc4378723083a219c873828102b60b7c16e8afc883b00445838a8906aa4f4a16ec6cd27fe213c54484930f850a06173828129762c8a157c41d00290a061738a0705be2bf416c922f162642f4544817303aa1d9a0aac6370c2e097c29682e720520a041d2865f075208ec20481550e7d09764f2904d049a53720adc2ef18020abc5c88a5102b60004996838527fe09720adc15b17ce0bbc60082dd0a722fc4a6b880b228e0abc5c893d1164e2944564867b20562eda16ec2ef18020abc5c893d1164e294435e815b17ce190c36194e7070a2ffc14282e7260a) (ReplayFast.packedGroup 6 0xc0200bd295002d0bfe049801f11ae4bf446f40178126007c46b804d00b2006405088bb05ce005a149c04900960724049801f11ae016402e944b11760c04173807682773124a2983731d11024e09d8019003606740c280928277016c02c937a803f016409d804d00b6007c3778137002a07920d0c503002904ee00f86ef009a04ec42b81830126007c0278049034222ec8a988551fea1c343218d471189068600f8279052622f488488670e3a487c3ce88d1117e4f3c45d4183809601240e4401f803e013c02481831a8e269402c804d00b6079402780490096005428185550b11060e0c18857003e013409dc13b0029060e00f80490096024c0e488de803f013402d80590036006400f80490096017c17f833b03ca060c16a866701460f441e388c11296254c0d084d2878f013402c805b03ca024c46488c302f2125ca219473101622f48a38293205222ea19dc93d0092016402d805d05fe017c2dd804b03920134027804b0bf50bfe02682ff265a004217fd32d10ae0cec02d801b009a048c02c81e5003234a417f433b80b6006c026812300b2079400c806326660dcc17fc0a1190d0bde3089548857f3f8cacd8fd4852709a4176864d1fed08467d58e8b09c63ec2106d0e71435062e02c805f127a559c4a38490816b013c0258ed2809b016410688b900be013405a82d52146148c4a384910aad02d610688b900b201348de88a7009e006400f80490096017c44f866707aa1ac405a84710146225421383c50b8a3f147478e471afe37641ff8fbe816b0134027804903fe09dc44b404d809a083445c804f003e0124025805f0aa614e42a881ff113e199c28183d1112e228429e84ae809b083445c804d1b7a013410688b900b2006400e805d10fa0284827821100c60c044ab404d83160134448820d1172016c02c80490096017402f829310fa0e248f280b510ce406c93b816f03910a4e0c5804d1122339c8a3886f016b013c86288b10c6243fc456404d809a083445c805b00b2013c02e805f072e0e1c1c285c310fa479416d825b27e602d4149418b809a006c00c906510f2024e025804900190136026805b00b2006c00c82bf03ca062c425404d80b2083445c804d00920174049888d059a53d443293e70601024e02c820d1172013c024805d0b860bfc6a393e7112e21f417b854301250bfe02c85c300ba22c417f94a2857f0afca0f8878857f0124025819d078e0afc4ea420d80b6016400d80190092012c02e833b1162083443c83cb03ca4444433871d25aa222c1ef89d5030647c443e830105ce37121efc20d0736083442b833b11620f2c10688792222219c38e92d51116016402d81e50092012c02e944b10fa0c0417389c6879708342a38878841b013c025820d0a7e4ee4450420d867622c410685c305be0f2c0b786370c26013c02484db2222227c43588671102205487388a10cbe286c238842903fe225a106c20d11220cec4588613009a142c8768896879708341e58890841b0cec45890c510ce1c7496a888b203621ac40a86370c26016400c8e97124e21f485488a704b218b43e0820d0b56028ca4c932287970cec45890c510ce1c7496a888b2896524c1e4c2f903ee01da19dc04f0092351c19d43c780b601640f2433b912e43bc44a42bf833a215a149c8ad0c6222c213bc45112d908b616d8a1283ef0b7c2e1419f8c82067a0f4c6bd0626050a0e0c3eb23a906a616f87b30b1e42d42f08838833f086c3d0418d8c721094239845482db4a1cab8409385b63d82005c62b0d7e1bac8de90a3001609dc2c18fed284215aa042c0850125052636585bf0c563fc209ac2f900ed047e742819f1e0d043e2b784fb24210426213835081c31a2476540af947a05ec4f840a789c20afa04fc1e926d9026e36686e3200213d2041c0cf1dae08b203bcf710017002c73f80771eda15442a78c651df23dac717809b1666027c6e3851d0105027e0e087268137027c03b8f6d0aa23be40058e7f18ca38bc0a7854f1ed603740d48f7303be1dac3e2809b0a2e146c27c8f6908924e149c188a51ec9027e26e809b80ee3db42a8854f1ed6002c73f8c651c5e020c6e392f5001639fc03b8f6d0aa2153c7b58c651c5e020c6e3935116663be406e81a91d7603e465b84a7029e077c3b6873302c221c420b83cb07a1020e77c8f73001639fc0b0808326a63aea04cc001002a54540084083829e06346a54077801639fc025850d001e154c7b9807709ba137c7b49321001639fc92f8ebb1ed6101c7b9815d0a1a38bc019815301f2020c6b280e925ea00146e38e01089a06bc951873d0e8e1bc4053822f0136334478a811a810700cc0058e7f24be3aec7b98f6b02ba36a40c88083033a078c0dd80051b8e113495193590e7a3d94378822f19a1020e005928d1cfd01de0058e7f00961434007815d00ee06d483640778106002c73f804b0a1a003c2a980991aca027c8b580770376371a04fcebb1aca3dac2038f73001639fc0ae850d1c5e054c07c874b094e12c478a84ab013e371c07181bb03c9027e07c8079089a06bc84484ff26ae10c421b873d0e764d9c3dd87470eae3da4a44817d026a0f8204ccebb001639fc025850d001e154c7b58f7325ea371c700844d00f606bc057873d22b6026471781532bb502660058e7f00961434007916b037a3d8a041c00b1cfe)) (q (ReplayFast.packedGroup 6 0xfb632a82e702690ede1db83ed087e2d8435b86eb076e1b3428e8e730c6a0a1429c800f0b86208c0f1801108be4f440da81bd251e360221fc43f16b604dc4e48b5e887f0edc26e83ed8002170a1dbc39d1536151c7dc436996d250221a5c52325310bbe08b8e0e8173194c05c42638a46469210ed2410a66109c0aa41a9902a1f4c30a843f0cbe025416c924680cf095c033407f80fe09941318718824f049c09a415582ae0bbc5b282df0caa04d407dc0fb06962ed207dc2ef16ca055c16f821d17f218dc32a80fb118e196c9f5815517e616fc0d48bf485df08745fc815705de0d2c59293f3171e0e149ff8ac7157e293a1a5c21d26662fe2177c2ef10ce406c5da9481149d0bbe86281568297075c0a583aa843b27240ab417181ce24520abc15717ea05c45f8821d0c7a293c0088ac702e6543a10ec21d02e22fc45fb932d09de2fe210ec17117e22ed49178a4e82e304dc5fb415797ee055c5da82e517f218c49b3851517e61aac15b82170b82192409b82ef02e22c9480f94e5012221545f28b651fea1fc42438221281a17dc33b8ac7221611aa0b8c6310b821924314821d0fe24cc41db848d07d9055e172845882ab2fdc31b86b70ee6293c3828bf081f725ec2d5815717ea18f407d8bf70b5a43145f9886b10ce21bc3c1881520361c8c0aa8b250f8205c207dc15717ea18f41b480fb17f2018c1a58b25071205c60b88a4e8697055c6788bf482af055c5f9834b17ee0b9423e434b82ae2fcc1a5847d924e2fe21a5c15717e618442b286cb0b5611f45b286510b4a085c18590c510d241741a5835322e511f6365826505be4314435863b1eee193c5f241578d9616ac35c815717f218ac2d3415786d22fdc365887b02ae2c921b4c6b906d22fd436585a286d343fc1b4845986462fe21b4c86720360da45c78a4f24160044563436985ca2fd487f88672036293c0bc857d06d22c9412c8389120105c65c78307002205c4563420b8ba6082c961445585be04d2228c6010bf2039c0464435858a27f422889ff2c0610d2162c47d13f611444ff843510ba25d41628ceb0ef616f492a952713e227e42d58e4b13e90b1623e89fb08a227fc21a885510020b144f98d0d2c0e27d2162c45908fa27ec22a8451090227dc36785bd2a4e0b14133853b1c2a27c2240c45113fe10d442a8801230227c222cc45908e211f44fd845113fe10d442e87db090e27c44f984250c862064229447d88a227fc880843488b3121c675445588a227fc21a88551fea115422889ff086a21547fa90c521fe27f42f989fa88ab44242e14365860e0d92228c4550a7227d44f8845108b20b9409b89fb0ef636fa22cc9eb13fa172417389f700ee14747f69421001d115622889eb04fe27b449e93f313f9114631795670a7227d424b827f13da1ad415189ef060e1a1a13fc27f27a227aa13fc27f08a24cb416a89ef0bba27d2228c9f113fa16144f78507073e545221bc385209d09fe13f862313e109fe13f89fd05ca4cb44fd8cf113dd09fe13f89f10b0a4cac4f7427f85ce18dc43a88770c5627e43868e1110d621bc2b985b50b661e0c391827f07520e9406a9490886b49844f841e98d9a07a43db443185be01da0f4c49b0d7639bc3018518802f005c0f4441f802e15621ffc0170a010f8600b853480a3005c02843df802e1a02101c0170405003e00b800e87ab005c34d43cb802e11621b6c01706d90f1e00b85408677005c2454321802e273a189c0170d490bfe00b85cc85f7005c19042f5802e390a179c0171b750ad600b82f4854f005c1794293802e27a2142c0171605048600b812083b7005c4ee418f802e063a05dc0170175072600b93708343005c20f418b802e0ad20c2c0171299060e00b8886816b005ca1740a1802e275a049c01713a501d600b831280bf005c4e8405d802e11f202dc017054d016600b89c2809f005c4d6404d802e262a025c0171305012600b883c805b005c428401f802e25f200ec017210d006e00b802c803301d400bc049009e005c0ff809300322314026801100364f44024804f002e07fc364801d050a0e146ee833e80370124027801703fe1b24049804d0036005446294f711bd006e00f804d0126235c36480148033005c02780490b11005e00b805d0316153c296401780b6016400b81e50096005c02e805b003600640c2805f0142048a02fc0170032013400d818500961dd4624404b8126005c466805d009a013c00d80190096154c956854f0a72061433385c6802f017400b804d00225454000405d80be024c46f805d00b218dc00c8049009653dc05188c3178a233444086670a7612e202fc017009a013c025941f0aaa068202ec01f0126235c00b804f0096507c2aa85530a0602d44e24017802e215c0c18017003e016c02c805d00be16ec1b98491009a004435e804f0096251c0e4854f0e0606820e4c019009a0164051894700221af402d801b0e12514c00a88810249060e00b805b00b2519200bc04d00b60164027804b002e15542a98503055e079200bc1c9002e024c026818311820bec46f41c98092012c17f81c900b6006c05082930a720492050c093003e235c0268059003201741da80a1060222ec17381da85ff016c00d81230527013400c92ad190d005e024804b0392024c00f805b00b2006c02e8293024622fc17f8017252a) (q (ReplayFast.packedGroup 6 0x20b4328835a871343bc0d4435b97be170a1a7c14b1415096e1a7825b2acd0d3e0d481d905c23f74497893f0a3a39cc31a89650f2e095c0f1897108be06ec2c4425b83520764315862f0be2109430a814b0a86096a170c54f0915096e31c90c510d61f6c40a84532a860f6c2d5937d1ae106a612d8a6503b2185431b814b218a282443588690c5e205482e94af0cb2170c2d582e114c2194450794310846085c6528a2f071206a2170c25b14ca052c50481d9218a21ac3e98615102a52bc2e186370cbe0b6432c85ab0d6e18bcaa48a5f20620efc1708387147e1f0451788672036405c2f6843885c318bc21d924684b7096c0ec90c525fa21ac51788150d7a1c442d5877284b718dc5e28a5c83b3076411bc6150f0907662398a650296076450493d1145d07662398a650296431450488670c5e4ccc8518a3f14b60c1c35a92b32829075e8f6851d07d610b486e850303fe013c97689648297232c055814b05ce18dc38693df115e12ac43588690cfe090c1ad83a90f06205482e953f13620e8c89b414b87ce052c53b849d0962141c9f98a32829709e41f6814b03ae052c13880ab086a0e5c13c863708660df20ebc0ab086a579446585ab05ce09e432a850700ee1cdc7f6914d02463c4c13185c91d59052e05584350c6e43144358867102a439c80d913708e204c46738a4b147a11cc51f80bf2776428c29f84c4826309e41f640ab89560f9c0558131137629da098c0ab02620b8473e8a58826318dcacb8869229e4174465861705ce152c70184090156075c45b88b30262296423c89170932052c6018243046e0d3a0ebc6372b2e21ac3c188cb0c2e0b9c2a58e0308124f7c1d483a5136219f433f81d703b2090cacb886920ba2614a9f8c02815706741f380ab04b610dc1b2839b0a963ee212dc8cb0b5602ac86083e70c561adc0ce82e704f2195485180771fda5084a12858302820032055c19d07ce232c2d582e704f219541d483a503a60d4c8b983ed00ee1b9c34c921104b64fcc055425b8a460674283839b19c634e4638877e81570f9c46585ab0c6e28cc51a854b2b2e16b44348a3720ba453c36580ab0b8619448ec943107b604c410b84f10d0a44ca055c63707ce28ccacb886b0c2e0b9c12d80ab0c76193c51743e785ce232c2d583e70b5a43fc43787230c6e21ac40a913708e2111c7398a7d0d720eae2fe83530756074c4b2444787ce43fc4378723119616ac30b82e722060e9435483530bf90f9e22388cb0b560b9c31b83e7094612ac1d483a503a60d4c4b285fd08e21aa49d144ab8c6e3fe21f3c3e71195128e53292551501111e25185c304f2195417c8637126e096c30b82e70f1a20541589137088e113466489c08157481484c80aa8947128c21a86170a9a232c2d5863727e639cc28485fd0d521af48f48a3a8947128c36688cb0b5618dc38688672036339c7e0851d0a121b92251c39704f2232c2d584a31ce60e548d085090a3a5232251c8cb0b561af428485fc87470374a4b40fd81fa24721b2ca4306ca283412f849d14ea12ac1728a730c7a40fa1b2c49d14ea290c25583650c961bac172806327a229cc1d1815b1e5228cc87f8a71111e15dc435861b0d66170c4ba8dc32496120224ec6371486128c24e90731419128e31b8a4314660c1c25144c984be4ff21b2c36527a20b945068a730ace056c12f8a5d0c4624bc8a5436586c61bac52e8a3306ca170c326806307160e8c9218ea71b86195c2eb86f309010d96222892f06c912e600780f30ac112c699983ed1419127624e8bdd14e24f4453b84af8d564f7a24ec49d095729dc1918a42893b290c9e88a0d0b0a056a248c38527fd0aee15d94308917154c007448185da09a495243e78b5639ca189c497294102ce25380b32852228c36085230dd60c4c175816302461a5c3514313894e02cc0c6d4290a4646f424e40b384060b54101928500220f9c1c380b309160e5c1898a030902431416c886b10d242f43ed905d141232942a18217059a02a40c6873686274a14059848b2bca0e5c189838705ce01dc7f6812304c5122e0598387250a00440fb83ed090318dc6748a0281674a141c38011142628e41aa881f144e0e5c9358f7b01661fd48d385d887cf3774101c197250a002c2458197070a12049ff8b7502de080ca888c2a84070e141f3818127fe2dd4964820305f22d0416d8f3d1eaa086c0e28c311dda43ec2a18c1089174cb40cb4481832e4cb40058480858b124c2799214832f002c0cb82c509032b9489d9333168229b43508154858b00445364197832e14fc09b95810022299a0cbd33305ca04dc240819714620b14533848b0f3221a20cbc155032e0ace159917909322b7a0cbc80b0e421d8c4369135167e2b8c04b81d502e6065a245d13514d512060aa813705ca00445358a6709321e4a19fd4552841002e999833f0902002c18493f31745002e19f865502aa1244008848b0015124632a8eac824f195409344818ae2195437586b702aa0cfc47c84810917109c1738a0b00222a342a381732b19120632a80771fda50dc7568011284252f40078d510a3a560219fc6370caa0e14283867b067e545436192851a4a0be401381b902de003ca87851d19be1d7c6af8a6686bf151c1af434b86964d1c00742b382e60aca23ec5cb0ce5116626b873509a910fe1b6807105e9) (ReplayFast.packedGroup 6 0x9540c28300816f150c05b40eb82d64f0a06acb7f1fa5034e1e782ff29f101660d080590aad033e2a582be80eb140c3bd821106c9013e110833b009a1b9a00bc075002e20d41a1804e819b1184163845108b503060bc891881631b3479540a78a3a117a04fc69709360cd204dc0e303765702035c1bd00d5010615681e4800f001c020809b1e110186332888e8083001c0208dcd01a6029a020d2f5000e35d406c80a6800f010403080071e910186060809f0162001c7ce80411d0e018471f80f70eaa010406780cd1b19033e0208e871f4652e40d680e31da2573c7c440c1813e02c40038f9d00823a1c0308e3f028e00cc02187fd1ef2001c7ce80411d0e018471f8147046a3e3ca66850f0ff21d141ab92e68163001c7ce8061080e100c20583fd1f2e3e3c7d28f9309a20f1c7bc80411d0e336c1a381ed1e89027e0038f9d00823a1c0308e3f028e027c0588f9307fa0fb40038f9d01623e4c0308e3f013e010474381470ede1f8c0678f091986077c7688d8d1f12030403b80f5077d033e7cf80cf01aa03ac76840d5800e3e740588f9307fa010406a8e8681d711c40038f9d01623e4c1fe8041087211ec23f81d91f46140c0ff81b70ef502c60038061013e114c0038f9d00823a1c0308e3f01ee336c3a5874f080e100c20583fd051a06747cb8f8f1f4a3e4c2bf845d03da3d141a38f891ef205c41e38d8c813f001c0208f48800f010474380611c7e03dc0a38cd909163c2404d80fd0162027c65b81df0ed61db43a687451082001c24a86b5060a0d5c9898f790f1e1b7418e823d1f49027e075809f1f2503ae24580611f4613447cb87a31e12026c0208e871c7e2d34144409f80c2122c62e87a30162104404f829101d6017c2278f30813f02c403b8233048208e47a28fa5013e3cc2058c0fd09163c2404d80411d0e018471f81470066010c08c8dcd020213443d18c5d1f2e046c7d186f1089a1cf434980b105be55ec7ad410181fa122c784809b00823a1c0308e3f028e00cc021810126f1046608c8101823604047cb411b87f610047c98f8f0762131c7cf411981fa122c784809b00823a1c0308e3f028e00cc02180cd26f103f62458f0900823a1c0d38fa281eb08cc11c8f4518f63cc2066c06100a9029e21d8f9680c33e7c0538f970aa60182053c0a71f3a101c0208e87019a3b4406acfa3035a03f2066cf9f00823a1c030810325d23e740a691ff099a3e3c25387431f463d246e695091aea033422685ae819f154c7cb40a789160182041c1ad014d01861f0816700823a1c7848fa3034e336c03084dd0a2e049444e802901ea13dc9a18f930ea63e7c3e3854f098e3e5c7c78449270901867d183e11e12026c03089bf07c101860b380411d0e3c240d38cdb024a31c444e8029004203d476880471f26238427483e526863e7c9568753098e3e5c3e3934f1f1d011e36590a08083018402380cf00823c247d180d5023248449908d551c7e3b440a780831b9a071c7c44119808e01047848fa3033a068c6768ed081ab011c0208d550895015697a87a2808f137406780411e1203547cb855f01ba13e428b8f93008e0fec08c8e3f0066053c08e80550f96046a08ec0411e12046471f814f01aa157c27c8f930a36145c0b08f9709ba3e8c117815903520474a6781a313123e24768807704e608fc7bc41a9808203542af92d9089505660208f09023238fc0a780d50abe13e47c985171f2e13740ce811d0896070c7c4411d819e010478491850ed61f1408dd38526c23e3c1d693f882330354020855f0a2e13ec66d889c81ab010406a41018a9e3e7a067c041019e03562238f9e819f01042228fa31f2e157c22484728137035406782891ae901861f080419f4610ec7cb809b00c211340208dcc80c3026c8b58cdb01360184768810109163e7421d8f97080e046426e819d0376373406992a30e7a1eec8ad8f9f25c6133c65484cd094e3e3c287938502b23e4c7bc832b09f9026e2458f9d08763e5c7d18e3f02a6026c08d8dcd01a611340d4819d036a00447688f9f063203e46eb92a30e7a4a3c3a393d12872047208dc09b1c7e4bd408d41a9813638fc0ae81e501d2046e6eb823a8137122c08c84dd1f3a10ec7cb84071c7e01f476880f90e96533408d8f8900d6026a08dc1bd1f110466946925f09163e8c0dd81bd26423e7c2a98ed11c7e03e47ce81531b9a06747cb840701a611349518f510e7a1d043a387e708fe0464008811b0352129c9c694cc82330c6491180010231122e2a88f9e88f314749084473ab4a3e4a229c4a726ce533211dc07d1da101ae25a806b20e108d67bc823b046a3cc2227c23b1ef1112e6b389af18b9111e2a7800e8877154c7cf4289a5ea373211acf7919b608d411f82431e8a3d6c1448fa4887311142258e371b990a361fe84031f260ec47c741eb83d60a34ac84045808a09ec227443384a216049d59090885b4b4473b43eda2b6144a0f6c3b108ba15fc9b6859d03da17d42b64247848e012a1f3d17f25cd0efe0a3803300860ff496241919bf2064469a43a3835a37e40c892f51a690e26366849b0a32213c02941d9a18a07640d4886721ce535a0ecc1d904b606a48778a6e86b7078c21e41d986b607640d484250a8618e4385886b0fb6114c1ed868a86b7096c0d481d9125e0e2453b90d7261221ac54088150d96))))) (q (q (q (ReplayFast.packedGroup 6 0x11652e82d501a62994497889b14bd00fe09b801500fe018a00ec3e103c604dc0e9835304c21fb2001c003091e155a001c93d07c205a40c4813703ca0054001888f0146193432480230b86089c49792f50312155c7a68deb00c20aac7b74003803a0f840b481e5127a04dc00a81850006155c24680a1125e01244bc824f1ca63f7c7b78fe51b0e3b8c7a68f3702a6102c022401d87c205a40f2893d026e00540dc892f1f69000e0c481650006107c247848d0142093c007827d05e60384801400382ca062409b80031b56400c125908b024a43641ae9239066626cc01480a1003a0f5c33b85ff009255bca108421163a0fd200ec0c5053e00fc050811a8007000cb0380350d76129c0b28189026e007491f82f50d4e0bac30185d50196078c994833306620cac26191231e5a3d5c7c88f991d0608e409e401d83121b4c33b848f091a0b8400e4003ac0e1aec16a84a702ca04dc12980ef009202840c282f50bfe1e6c34c895b229a4c8418c8333285200542ab84cd084207340cf8081029a442c4978fd70005053631482a480073d0c7978f8d1f363a146b98f9504620534001419f877a24bc1fa80250056028c114819e839b4234ae7837e833f06743bc81d107320aa47a18f2f1f1a3e846e58d730462079a00ec0e10d7618947d48cd3003a4b6a070c2f30d7611640b2884505f60f4c070411d8f721dda08dc6770cde18a4ab740f7a7f20f4420a855681cb017c295813701ca03dca10811b0ab903de072813701ee046e243826081ef017c29581370cee15740c280e31dd20982072c05f1fcd03163268dc307de061202fc5290a56148c09b85510a9e3784313806305ca0f7c06280a900be039403f83c1054e056c07b886721ce264415940f781ee320c89a8b4481ef44d45bb40e594ce197452e40c59bc207dca9440a984c224bc03fc41d0001017e2a785510782378417280350a5614a431383df00c61adc2a785510a4604dc15381f703da1e6c337863300be4e2412681df0239017ea1b805f00fe061c6aa8399018901fe1b98fb880bf1adc286837704060e1424a929922ee34c42e1819f13720734389886b10d21e343f5914f096612dc85284ed01ee0ebc096805f039e046a02fc2d9291e02a46da80e50562067402f807f133d07361c081cd0d32368a0f6c2a7286e062436886631b3e20ec0f6820f039a0e641b783711026418c2ba41cd8a22073421a420f90c623fc2cd891f077610ba0fbcde105ca189c2a785290a5604dc1888d9f0fe107b669882cb120602620efd32b06ed071e291855e81bf037c06b8d828387151c29f8a8e836f16b470841a9829629ea0cfc0190cba28ba0c6c019145a076451c818d003252ec517418d826e28ca0b8c3eb277100660c682e1035228cc4b281a91466070c21a81e3014e070c21a81e3031a0b840d48a3302e206dc0e38a370f2e28ac096809b037a07fc3b083db00320c2c0cf85c31ce60954a8041c787d614740ff85030136003a0e1c18d036e14e4518849702e2409451541b7835228cc0b88a2b031a28ec29d9527204628da0d4ca2d093214fc8bc81a91476070c2378a3883531c844368805229e126429f86b7218a28e489a84eb146d05c60c682e1035228e432581711476189c16a866f146228b42d581c7146614fc47781b6838f06a409b8a3882e306a40b88a388387404435581b7857228d20d4c18d0352272451d41a98a7228b451890c50296219c50190e729be4a520d3c38912490636516818d1472069c51d814b1d52280a0d3c18d046e28e20c6c93d147605c60b88a370c7a04dc5168bc5146505c615c81372c0e28b43108a25146502ae52c81d9150502560aa80879d52013c04381d3012a021c0e994bd010e074c0558de481631b0402786eb1256015c20a80e08157013c99c86c10e02189c83b806900de41d404381d3015600448fb84bc8157013c67d80ab0492311a055c04f255608ac19e4095a5560a2a043c0ab012a3c64058804f010e02ce0278cfb0166378a058cf19015605c40278011012e02c48de942907b20c248cd819682e3013c25040b1809e558c008818c815736e478c4057809e048c0958029093e015a027c6bd0d860ed41c287010c4e013c0558171163e2ef404b80b1158207543cf81871a824a3c755417b8a8e3fba0b8c04f0d860e14058818708c502ae05580b1009e1b0c1c283b5030e030477240ab8162013c35e87010c4e1b0c1c283b505ce02aa058c04f0d860e1435e80010a3a39cc14280b08157061c03b8fed052a50846f2404f876a013c05581618296281a055c0ab009e1b0c1c283b5237a0566862814b10d621a41848a05141625d42b286b11c9616ac7398365092a3c8a055d1bd0d861af438085f70c4e0ed4063804f04b6148c0ac838501550566aa695e7261902ae0c38931086a05ec0558918809f0ed435e87010c4e031c2fb86c3070a295c50981590a46109c524845709924f645318a7f235a553488f83e1081e0784179804e82b31af43808627237a29ec52b8a6d078a3f1ca5991990aad031e17c80770b8607dc116408d818e192c046414f8d223c5a08ec20f22ee00ac1e885148237003421a40eb82d203aa08cc6bd087d036606c83f881e7087ca2940d38d8a034a04fc68f013d01860798060808f13dc023408590c60212080c2450bb503f6304845081eb) (ReplayFast.packedGroup 6 0x29040568a3c81534fbc02b40a5819e18d202bd18d237a053404a80a5209e0e1c05486bf0c56015c00880db01ba2ae449a8aa281bb004431b882515521a3440840db802203ec55a8aa502f20bba054d04f014a0e1c8de82e1231a063421a80a901f628f444183650412034a054c0950caa46f417086bf209e463412d80a901ba4d9c0ff92f501b64b84419841924ea367a06dc095237a463482786bf05c2096c05480db0b85037604a91bd231a413c35f82e104b602a42e191fd01b70a3c21840a984d202fc0ff93670b3e47f4102828f26da54b2052c095237a0b84827918d071600d421a8075072e058412d825d017e4e34a5840758caa0f2201ad1bd0c56463435f955d014a413c1c5814d05c2015c03a8c870aa2033c029814502ba00d204ad1bd05c20254054918d01b6037406f8b9517162e948e48f0081bf03743ad854702aa269c5e840dd80221e7c5728acf158251dc55840dba09e0e2c8c68a4914da063452b830728f21ad421a820901a629d429f819a81a7259473985d1064102a604091bc812b413c1c38095209e0e1c8de82e101522c3c51c806d15622e540b981d502f502a60a4918d04061afc31580a914ae29fc31e9507086a236c069853f14ea18d4669836081a74634101817714ad02a6827918d237a080c0a686bf0c56004402b80d3022e1814706817302ee2b3a04ad1bd231a017c06d40818b96017c05c404385ce18dc435886f102a1c8c89b8a1707520e9420480dd0486524201ac0772b5616a46a183e906d6037c021823f09c2101c37187fd0d9600d203ac38500220e1c03a9381285203bc0679423067e012c9cc86270b26428ca1680950dfa154c1018f35010204dc17286070152211c1f8408180224e04a14804b2846014c0ae80cf21c647dc2ca80811fae3c12040c0811a8d0256a6c809480eb073c1c39437070a0744a1b814d00e907460e694bc839f0e1ca1b838500223fb40e7814d190e47dc85f41cfa97a41dc6f241cd80be003a0e1c2e100be107c33b85d70baa0c8409b853b0ef6189c33a94ab1f71068e1c18006833f0a8c33d419980fa4b641f04191809e0cb20bfcefb1d7a068c7bf414d8a720d2a0a0c011000205fc2f4413da7da5642073d05115d103960a380e4811b1bb482980e710ca0232095c2530d8d048e8628a6c823b0e44003411b871e001a083d4e70c4e0b843818f1f071503960218033227d028616680a081c3061433b40d998d61b2c2934045a9b2135402240d38c6a14748de82e1086e107c067c169019d02e600186e680db00440c6406582ba34dc0b58d851b1636242a980831b05018e396929b10fe0b04314888880af00448fb818727ce160a029c01103ca03c4071942927020174067942100c601b4ab18053024604ac0828107211600a401380b92996019423b86cb256e08a402b838f072a364c136839f01c21b6c15082610dce4ed47e48d8b1fba162415f80d91fa9015e29c80568173009c00891f307361104112909704520b4c3658609028501b600380112842033ca14938103ca017407180f100c602e4069806d00220e5407180e502360d12072c39f1f6d01b6067806300225084a14938103ca017407180f10172034c03686bb0a7501b61c783950dc609b4036922d1e3e4a94109839f283501b636586e700da18b41508581132614ea069d39f04c61adc37186cb0dce00442ab86ff01a60ffc0368d4323ee0d142c140d380221a0a05cd4cb00c600440f280f101c650a49c0805d019e508407286e701721adc31a85390dfe02a4371938d105e07fc36592b700da0fc401590e328222a4499980d28173033c03180110dce079407880e3072a04740a0826103fe421405c839f1e090476737853a81cb018c00881e501e2155a031c01103ca03c4a14938100ba50842a885230256018c0728f9f0237572c6ed40e58aa23e7c03180110a3a148c2a894cb071e03947dc8ddb06ea49a430288130951018e29185511c2e0cb49998062822b0b8c1ec40e18be23afa069c39d1b01033e008804081970d5471840c582d20662050c5e30b8502762a3870681034adc3714063810e0554027934729b205ac0314075809e3794a5e933920ee1b0403780690e02189c1804063a51e2d0c02791bd00224e04a1081e5042a01dc0718063022e395c7278e491a6638946cb827b089a0a0404e4063960e0b6c1408b53172a189c894404596860552009c13700061b9c2ea85d706424a340e983190b964c642e085ab0c0e062407794210cc619a40a28163111e07bc1a0907f03e607ac147857528aa56d408a804500c60e6c4048385062201d404080a10026303c60988211819004e2a680131bce22ac37c83e722f902861e180a10d5a1864491910318390286610871f16710206067815a80eb028403a815b01022b12050cadf15a602062a482be80eb01d42c48ad680eb0f14491801315b9018e16b93ed1c3a56040e1806113321c7c04b819107462ba42708d7680c314fc0ad4045808a506c03a4045886a0b6440483110a0a047200ec60d14dd000e1f081370006121c00e80ef01c63ba200ec64b090e05a40c281e50bfe447c08d400387c2000c00e8169030a154c33b804900c201140f2803f026e52ec0ad90ef14ed01160b481e5007e154c0c28677009204dc52680450a7501860c286770c4e19bc9e093d12b8d)) (q (ReplayFast.packedGroup 6 0x140a042c00b023901fe005811a80af002c02b84ef0db1015e005844315dd01463598678805703340644023a896060402840178056008c00b404f810e29d201acd1303d1009e154813080270e54005c01300161adc01385390a460b5422c80350ac202c40b280d9120d00d629c95630165009e009800b004e00d40c68a53006a009c35b804f24c6281c0b08a57127a017c99780b8809f015c01a8155092e004c013832d147a013c18383650a7e458c2f587a7202d015e01a8155092e009c0ce8547147a02bc1838932806b015c01a85471322151c24b80270026002c0c689b903e9015e01a93ef0026009c0cb8a40806b009c35b803500ae0214170843511b6025403f80a514ea017c0e180b907c203bc07a40a58026063429f817680ff1adc04a8013031a125c005933306ca14fc4da88050e4221b4ac585c31e3e01fc53d40958b9212749318086810b00d402b95670c5e009c04285c9010f052c5064085aace18bc49e80270026002c0c68a7b14ea284c29f872880ff21cc5244057804e004c28e8e730c6a013c1424035804e004c0cb80350322013e739863504ae1474007843503c614dc05340358026009c0cb800b006a063453483650246126458d40358026009c0cb86b705ca041c50f402780260044013893d00be04dc1728003029a003c05c81d30b5600d402b807f032e1a34027407f80260044005807f02f202144da8ae915562aec82882a3151d021624b8011100e20144ba8e4b155a5664578407f8022511c403880b12ea1d8c72582830329015e0098011001605cc0279447100e202c4ba87630ed2392c18693dd1751013e0cb9581030e24b201ac15500c2056c0088035154a045c065403582e61d6ca87863d1725009e35b801300161bac47c802702aa125c01a85470eb61f0c98f8b94806b004c0088aa5022e39541708e57006a0182013c01300161bac35b88f90022021c1708027006a107ca598057009e0d7c29f958117122ba2027c0130022002c37586b711f2021c01382e1006a107c2868057009e01fc151838c80ff0c248db8a8c80af07542a38f0d297e47dc3078dbd2555013e008804f06be14fc2a380e72b01013e13c8d51255625da013c0530aa2009a01ac0a512c9004e009804f05c202142a88965006a025402780850aa2015c17093d1000201fc04c814126564a1469281c519be4eec1358928812b015c9e880950152031c0a58491140902a602780850aa214e49e880a9070a4a146928c710f4502a602780850aa2015c049c2e10125025602780850aa2015c17093d106c602540498160812b0d8c02780850aa2015c17093d1001602541b1809392ca0002042d3d100ae00d4027800f010a000494781e103c614e435e86eb0d9a029c19a81b5037a3602042d51503724a1201ad3d1001600d40d48308806b4f440278539006a125c063805705c2002c2b286b1015217dc37f911f27fe02140498a128153013c29c80350d62159499580931426281c04ac04f0a720562049c14b1492097c825401380ae013c02f801280af015c0278539033e4f44049827f006a125c81280db1491024e02b804f0a72067c0c393d100162eec19b8a87157a2b0455a8ab905ce18dc2e4883f0fca2aec2d585ad2a41015e0278539033e061c17093d10016189c04a80570f9e2a1c55e8e9d156a2ae404b83f312361f343eb85ab10021e1c33787f129ae52a43268a9e80af013c29c819f27a2189c04a82e10dd605e40548fbd0bde015c0aa80931589015e02b8f01151902a62a3916f22a2087204ac11304fd024ea94864b0626108c14383bc80b315742ab8e3b0bfe05ac02c408583b2058201ac34f14d9009e0b4897301d5004e027800f05c214e401f80130385002e8de8081004e00d4005862b26564f448de82e1012602140c3879f012a3b9c94789650c0902168de82e10016021401a4095830e1e7c6a28097159e4fbc5de409385ce413c315932b231a01dc7f68085030e508c2b581250672119a042c62b2656082c0698000804f021424b8035001618ac99593d1004e2cac0fe8b1e804f021401a800b0c564cac9e891bd05c218dc04980dd150e0254a6b8b15004e11541db40958e4221b4862409385ba00d2042c035001618ac99593d1237a4634040808516820b7458b40858c5646f48c682e1209e002c995803502aa020404b808517a20b9c098883f00ee2f0414a8d8b0a8e009c55c40858c5646f48c6803502aa020435f81bf0c7a18dc2028c3080af15140df82d90c6619d201ac00b0c564cac9e891bd05c2463401a81551482282c2c28a6d140239e4535403580164f448de80350102031a01ad1bd001600d413f805705c2009c040865d14c5009e315932b0d7e463437580bf0ca6447c04281ff0c1610ac9b380b5232e28a4013841326da0c84a96841f0b3223fc086903280af413c00593d1237a0b8435f918d0c561bac32a807502c2096c05f8653223e02140ff860b012610ac9b380b5232e28a4013841306424db41f081932a5a316c2cc89031fda24148194035a37a002c9e8862b265602b4170803527de28f201ac5471322202c390914710da45bc89a8a4914020eca005d04f231a025402b80a90716002c01a80ad815a058201ac0350153015c0ce8095209e46341c381870152036c0ce80df0d1a151c77340df8c6e037624b836881b7) (ReplayFast.packedGroup 6 0x12b406c812d2235016e1918060806f121c78f402d826e0d94030807b005a00dc0ac80dd00b6063406583070d66020c291855129663e2c0bb40838aca056400186e728e216aca1e8176806f00b403d813706ca025401b8a5f14a6016c34a818c80b71af404c805a806f01ecaa0802d0106063435e80990dc6155401b409980061b741ae85290aaa012c33b408380c21e7442a8801012a01ecaa0813706ca341c2e195590105016ea43807b204e1b8c37085510aaa175c02d8b42812b121c03d9541006f018447680851e3e170a016c02d090e107c29581db010900b603d813706ca00b45298159006e2932016c07b026e0d94030802d02ca109406e85650c3602542e184250c86152486b886b28a2060478f8dc308e216ac2e08f4702e1025613286471052316203dc6b900f500b6030861f005a020c47685c281070624326829314be1e7442e8975010a02a42bc8dc2805b187c0c48061000e021437b80cb10aa3e9c2e1864d1e3e02a46e183ef04a200b408c407b8312145413e85cb1f52105c91f86e11f7647ac194406180c202541b280990d960ecc03d8a3f07ba15240bc8083014a292488889490f1221a42d588fd23262902041c09506ca1b2c1d9807b147e05e442e8349228629042918082814b026436583b300f605e402f879d14890266030809506ca05e4a438fc280c301ec51f809506ca435c433871d00c205e40018a3d0a4643e4520409580f604dc030408380f628fc7e086e30dce1b342d5913106c9018652481d900c101ee0bc807b06ca020c21a854b281a431c030408382f2021404181e103b627245244083812a020c20f409580f60d940bc85231f8501ee0418179026e292428e841f1f824bf40c6809500f610d204ac6cd0a3a078c04a82f30dca16ac05240839f8205e423884870912120c524808306ca147436692fd218a063443582f3102a1b942d587108107121c5248637178a28f203dc1790a8e11bc030406d83c6026403680b30386524c06380d1090e24bc7dc406d80f6009403683551ef501ee04c816906c606747dc8edd1f6e154c0418faf0376374c03d857b0e761d5c09f817c8107154c2a88e8d1dba3ebc0418fb281ab1af408740d18b9e0bf43cd40b38026001a054c64d0c523c7c2d88480805f109c42f802e802f1bb41c1801681030e0c0c6406181ea016404084af177101665de80f501022ee402c879d104221541d98ff51efa0184387408181ea02044e48bbc81030ae402c405f8a2a09f404085cb0b2e418473d405997662f5407a40478b8202e402f8fb6806f5294aac403581de4b72014c01100a602a4a148069031d009629891f0803b148c00e40218cee10d46e78a56803b007407180e901e2078c2a88020803b148c6d5801c80433f9c130938d1686018200ec523009a14a42a885550042058c84592e3268e00a408282f301ee009402c8515030a038437082a702560ad43658047032e170cabf801d03be1ab4aa094e0804b148c2a892e30052155429481632116041407b84c1004200940d0824703161b2c0238e7b16862952012c0250952344c40940339dce3a6c0d58dee804b2d0c52b4021802a4e62002cddb006a376c65e80e9014600840128f9f251e0a6414a807725ea00dc2528ee51caa02cc6f68f3901a208e406a8fe101da00141fb84030fde3f1a002ce551fc2054c01992f51bda001438d863f0e725364951842d26ce09da076c3190636033c7c040d59bb63e7c14a8077197a4a3c14c80e9014600dc79c823925ea37b40688e55006602cc7728fe700420094002855527f23f6c7e384010af61cf4378814702a23a64a8b8f80806f376c65e80e9014600949478e13006e105c6848209039100de6ed8cbd01d2384c05180250aae3bcc20a818e806b00d428c84dd006a32f407480a3004a3e7c9478299052a01dc97a800501ee00dc7e38e55016637b479c80d1047203b474c80d51fc2536420195bc81ab3b9426e8cbd0aaa13e406a8fda81db21040a38753212632547ed85551fc100d601a8dab0ab615740b380ed08e900d601a82af0a46455c2ad41b99cce06c46d94135837204d2045c271011507ae37183c70dbd06f674c855b037a3eda0f4c6bd06da4b7c37140a783c6029a08fc569023e3b3209cc14b0301002e0058138813b002c04e401d801600720f3c00b04dd02ae00580aa83bf002c33041d180161f620e7c00b19f100560058014838b002c1bd41c380160df20dfc00b1ce906e6005913c8353002c46e419f801623620cdc00b1165065e0058390832b002c577419380162b720c8c00b154106060058a1482f7002c53b41798016292a0bbc00b14dd05c60058a8082cb002c5324159801629620aac00b1505053600588b68293002c573414580162b0a0a0c00b15f104c60058afa8247002c61f411d8016309208dc00b1705045e0058be28227002c621410d80160e4a083c00b156503ee0058ad081eb002c5df40eb80162a5a073c00b1641037e0058af481bb002c53e40db801630ca06cc00b0a75034e6ac858d1ac1033606b917a8197002c1c740c9862e006a05ac485077902ce7728fe7035e37b2058c00b289102be24d86cd015102b628b841f001e11c440791cc8153014c28f91f8814b02940ff83db07d64a741d940a583a606ec05f8171076e0ecc16f8c5e812b146c1f187610376))) (q (q (ReplayFast.packedGroup 6 0x57c0a0408d815a09c405080c5028218f467482d9003202340a940b1800e011c5ee810706aa1bb421a80b106de0e7c05a879120ba4a046528149042e276423b8141032a18f4063cbc501f502d63da8869074a1c3486290ff05b2190c0a080a500da0382058c04717ba041c1aa86ed0162329482e87b510d20e9486290ff22120b640a08191027e0382058c04717ba041c10b80b105b233a4322863701b60642058c217008e2f74083862d016a0644058864519d20b7c06340b5808e10d41678653016e0292023c047028a224c0f3802c808f0e6c023814506164ac40c8839b028218f4839903f00ae096405180db016a01c4830951882cf03140584019aa62006201ac655006901ee03d801882bf3df400c401f803e0062060c0c100310026004801882af073400c4047808e0062054c0a90031017e02f8018806f00dc00c41358caa04d201fc03f0031000e0018018817302e400c408d811a00620aad607003102ae32a80aa82a711f400c404f809e006209bc137003105460ba8018827f057c00c41318caa1dfa095cf1f0031048e2ba8018823b173c00c411b84ce006208cc2b50031045e32a942482271954aaf410f8caa2f3a086d22d0031041615c801881ef076c00c40f591d20062078c27d003103b632a82bc81d3370c00c40e19e16006206dd5350031034632a81be81974f8c00c40c98a2a0062063cc770031031615b8018816b415c00c40b38b960062057c5c1003102b63268018814718a400c40a18c4a006204fc65505f1026632a8fec80e30bb400c406d890e0062035c671003101a633b801880c30c540644035806a12e496e40598c2206da028c5431005013e1b380b480831a7404f40298aca014200cc0410032151c014870f218e295a020c0190a8e416401440198052013c00c8015002201040308059061e005c1628b412b42454c5ba885528162004ac3815680c30164027801900220c3c00a86ed08ed00660358a63009e0164020802914da018485e8397017e0b6452b82f124c2006442e86bd0a4a1f4c03481e3015a09d2030c0290b864424433871d00c21bda02cc06d00e2219c38e805880e301b4038804117a201ac5e395270eb200a2038c071009f0284014806d15821bb40278aed01321abc558830f015d0286014861f159d02660208ae500d602940278aed2a4e2bdc31e89a3005101b6191802880d72f54014403d86b600f2030c7d100510166014926100b1010601494c7094e00a4020809915da013e2778028808300a42538041002a0c9a020c0290d5a010437a885517aa3fd453190ff221229fc05d85c2808300a4008924f10c21c8c35e851d0d9a0f8437181d306a60e9a014c0610082013c0aa851d0d9a00a2030c041009e1474366806d0d7a01843b981eb0b5601ac08e81d702aa044c0e8913510d6219c8a1901b0f661cac2c8948102360f6c10b81170a16419a035c04f0a3a1b3435e86e306a62124434886720ba439c050834d025a013ca6b806a81431a1450c40418082013a036c06d0a860472036c5470262013c366851d008246b40f080a702aa014c04d81e90ec20f52035c92501b5013e0278131002a0552027c1230a9605540b981d5036645d43b285e50419012628e800e808314741f0401f84e257943768183217a007c335911e80433cd42198e20803b001c00e816b0a3a14a402480210706033c02081e312f2013c03692eb0141013e00e80210706033c020835303a60e5c69d85c280830074010838302d60102010c51d0aa2032c7db401d803a03141978006803b14742aa86dd0a52012433b86d5014600742a8816b00d6032c068804f0166031c1ae884f072e017425f8b4300410346024867700a600541ae8d5d00ba0dcc2548605130d032e01680010735028e2a88fb680af016c075403d8a2e0f82004c057031200f431480d90196498442a8ff51092029415c864b090e002479494db01462d0a065c137019500f602b813700f610d4065809701b23624955803c819713bc0ad4057826e13bc02b82b92c0e2ba44108aea818319b406085d70baa172c0c48523038e4e7c0778f25273215d496986e881831b7400140a5814a2b6c4e48192815f11dc04c40a5826e2b1456a80a515a6581c50e8ad8814b04dc56a8ac503261ab487c849510b61fac05280b90a1a475c2598e6915ad02960c985ab0b96248c56b4099813202945ea8ad2814b02643568bd527be04dc56d4099814a026487f813710ce1c7470d40a59efa49540eb85ab08e2386c42e8975102a07043888ae515e6392c567409995c61ab49ef813715ed020e0da80a680f7016c09b801509de283202dc08300f6026402d80a5140e151c0b690c721fe581c5a240a58132016c03d8083140e151c237816d168d026603d8547222e020c50540959d323f9c0d68ee4810701ec2a3905880b7025424d86cd109e020c1cd805b030e03047614095903a043403d805b03aa061c06080af1d45020e0cb884f002501ee2778a8f17aa2a2c0418a9321fe219c38e807a81073df40e08a95095e0c2203dd2611511008e1b98006802f008c366801680e30054016403d807a0012030c07100d214841ea402d80c2016c0ac836500b6109c24c853f00f6055401686cb0a5e47040b8407b9d5e0d92030c05b00c2147409b86cd00fe055435e86370ee61b8c1a982850616) (ReplayFast.packedGroup 6 0x632023c5ab002e00b40bd8139029643148f88869031a41740238d17029e01bc127914d194a49747998077025e0ba416f81fa808f005c016813904da05ec1c0816f02120562019c01700664314434905d001205ec023802d0066068c09c4017805a005c01986cd009a126c73787b7109e571c156806703f1013606c851d037a04b4053855a80973d9c0c640178c6e147409c802d0096005c1f0818d014e0c141aa82008097431443390e70a3a002c2e1802d027202ac025881d01b1012e1368159034e05dca23816f001a502c1cb90bd27b602ec6cc4049a2c60372019c033000d011e933818c80830dcc0154035804600ae7dc8dd303623a3200cc0a304d202a4038812b02a200ac07a8018806700b40a592fd031a0e0c02d4031830e0032010c04103f10036023800d004205748b59429270201746a1800d00420574a108077006200cc09b928c8067074c1738033289633540c6403380b60602018c02d001a00848b5942902ba4e0402e8d4280433ee401080330011008600692f51916350c006938100c6008404a80088043012400692f501c607940328079006a57346458df71216143417080770dce395c74d80f91f0608fc06b80310a1a3f7472b84070e92033407284a704f2008201ac00d270250a401a80091fc6155400e804d0a3a012c07180530da21b5c47d803280a7382c06540499dce012400481b9001a4e04a148035104e4a3425d851d1cde03642ab4049801a026cae68e671dba3b041a3839f05923ad2023c547001100d68358ce1001a002464e81af035a323404d8c62801b002400686ed07362352006c3e1001200d423c800c806b00d48b58046806b00d428e804905c2156a024c965006b00d4023cdf3001100d601a9211083d00d6029807f25ea002417080c320a631240c68049008e00ac2f8805706fe01648f0801305360a5c01a8899074205fa02cc2e111ea002202bc07f01860124023800902160dbc08f4047a4f2011a029c0530ab6014c004921111e9014e0048df301aa003a024c6010c16022c13880fd08c9011e69c81cb0011010e0b58052806b390471640278012009c01a8399061e1bb430990c510ce1c7402186fb08ee049a021c01500e900d600483970109009e01386bd001218dc09a839701ce185c17390c51c2221ac43785ab102a1c8c89b84710756002400a813880170aa401a8430801300244e4800a80130024005402786c60212005c00b0292009c07d809d1de9009e01381368017009c02180df086a011c08383550092002c05b849910de02940ca872300da145c63a83a6808f011c18780270dda03ec23b8155032a28740a040499282219c00540278086037c02390c510ce009c0838941092601240a0805902921bb436586bb02860c5408393f300ae09b4862886920ba329410b863719d20b6406892ef20de088497a836f053901668628027020e0d5418288690f22457c21a4049a18a21a482e810724ba219c4a080ff194a1acc1aa83050f2221ac40a91430352067c02c85ad05ee0864174872b07f6139c0998147063d009e02386ed061e009c23b81950c6e031a013d0c510d625d402180df0292017c0a080270b56012202fc5ad0093392c07d40278092009c023830f0d7a010c37686cb0ca2017ca18944b01d64204457835306821b9435393b0804f011c1cf819123e2009c075405f8dda1b2c35e8843061e050c328807328620ee4111801b011e47dc0034049808e0c3c35e804301be184416c80591c2205042d586cb00be47c4075809f013209c411091a10702043c089814b257e0b2c0248d7880bf0e7c16182ba8087017c05880eb0c6e43144358815226e11c417386171c2216ac8a1806b0282010c10b906121fa4b0c1ed80fb16ba029423480ed00ed010e02f90c510d602c40758815011a024402f90c510d61e3405880eb00d6050426c81910c6e205489b847105ce185c70880a10db603ac17381a9033e03ec94480d3012e010a050c0b100be03ac17393f3020e1af430b8e110b5618dc862886b102a44dc238878d00d6050426c8191008e024405081ff01320c3c4238117026202f40f8810302420492050cc4b0b0e11a408b80768123011c02f90c510d61e3405880eb00d6050426c819105ce185c7088637102a44dc23885ab27e6041c35e808d012210ac1d888a90b0e01dc08b93ba8123017c862886b0f1a02c4075806b028213640c8881527e6041c17386171c2216ac04686530c6e44dc23880470142213c36689bd012201da050c05f218a21ac3c680b101d601ac0a084d9032220549f9810705ce185c70885ab011a194c0238637226e11c418786ed0d2e01dc048840d245611dc1e840918d7a312c2c385f7022e11aa046c0a516ba03ea035c05f016203ac31b90c510d6205489b82e70c2e38442d5878d00d627647af839f0322027c0529141198a11b2035c58b00be4314437872310d2417405880eb05ce15c410b90cd01d618dc862886b102a44dc437872305ce185c70881a9033e052c45783a906b207742db405f816203ac02386ed0142023408386bd061e002c4378723019203c40598207012202b4035835300be43dc0808f270b421034265811480bf03140a0810500bd01ae1d282d900d502460c892c902ce0242046c0eb06aa3ff40c8808d042e329482e80b480171c3c87f809d0016)) (q (ReplayFast.packedGroup 5 0x3e000803f000e003c081928b001e45ac0d28008801f001c000800d0dda00fc09b80092226003c09d8e89255600641cf400fa5ea03ca006c007000a061a003c00d000b00fc000c001000a45ac4d7803d26410006002801f000e000400880150012003487193ed06e6040c007801a802304a419885de800300c400088db0041003e044802a800b003c01880010022078c002843d01b10046002800f012600c2007c011001e00240068199002e0dcc02a841a802f003c006819900120044192400f800a0044014800e8023005c0ce8011004a0054013802d0d9a0f2a016c0170106005200bc00d21c600bc484808900c2005c01191a0802f003400f802f121238dc3298d53022200b406790e300fa4e04002855123ee1b9c06c86e9261e005c782402f801a01f4004800723ee00aa016c00d00fa002401a830f0d7a003400285510dda242407195cd011209c4487834105a247dc1c18117232a0f343734005803e1574016807d000900b600f855d0aae00b40148008805b05ac0ce8031001a4bac016401f803e00c400682e11f3e0dcc7db402d80823e7a00fc01f07c200a628e8014803f004435e855503d61b3400a40178c3a506c114400b805e002c09b817b0932286400b8165020a037200bc02f0016056400b80090a8e04dc0bd849922f21c84436819b029a1c4c89a85e702e216e40aa8176802f00b40058137005e005c18780330302002c0bd853f003e170c4268217043603140b8401f805e05ec24c853f0066002ca05839702de01440b2806d003e142c05f811b03fe3eb40ac82231af626f401c4017805e063400b817b093200bc0198181001600a406e810514320592019c02f001604dc0bd8159093214fc8bc88070e42450c436958b0b8603a401b85ab015e05948988170805f13bc01780170ef623dc0ad402f801600bc01980470076005c0ad90ef14b9011e03688db01ed00ee016802f0066068c0c686af202100ce005807a805f002c00b802d22a621547fa91090e1e170c497806d217a02fc46d804f0231005e09b800b805a00cc01783970b8601d400580071ece0202005c017005a00cc01783970b8605ec0ac800b0a4617240bb402f806600b40238637218a21ac40a802f039e50d432d89df0b8500be00b802f02f61264016813923e206348628869008e0594214894906a205c40b781c5060631cc024402f802e00b401d82710096021c0e1816f005d012e026802c8077011c01685c300ea00ec8f8818c808f00b402380530b8601d48f8804a80a7011c0168053009b47c40264053802e00b40198053281605bc0238087005f00bc0b04053805a0c3c023804da5fa) (q (ReplayFast.packedGroup 2 0x364022400380060044004800d000e00040348005021a004c18791f1027a0d02009c00700025424008810d000a4e0408e8003001a010c30383790026028c150941b042500461708fb68007007400080028013001c0818163024a0034ab1830f0dda11dc00a800702c601f400492eb0055003e007800102ad) (ReplayFast.packedGroup 1 0x2c007800d000e008c00180ef00220024003800d0dda000401f9421270250a4a84816b1e4a02e409180c1285a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30770 : (runProg 6 (evenMask 217) (s30770,get4 s30770 0) p30770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h63 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s30770 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R Z4751 u78 78),Z894,Z894⟩,⟨(R u4 Z1831 4),(R Z5678 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z7053,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3982 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),(R Z4896 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2056 u48 48),(R Z6154 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),(R (R Z7248 u30 30) u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4173,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z5064,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2236 u111 111),(R Z6658 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3205 u128 128),(R Z7445 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z639,(R Z4489 u102 102),Z639,Z639⟩,⟨Z1499,Z5305,Z1499,Z1499⟩,⟨Z2602,(R (R Z6862 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3530,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R Z4775 u78 78),Z950,Z950⟩,⟨Z1865,Z5741,Z1865,Z1865⟩,⟨(R u53 Z2762 53),Z7084,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4016 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨(R u121 Z2123 121),(R Z6282 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z7295,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z476,Z4247,Z476,Z476⟩,⟨Z1312,Z5113,Z1312,Z1312⟩,⟨(R u124 Z2278 124),(R Z6728 u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,(R Z7503 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z707,Z4545,Z707,Z707⟩,⟨(R u32 Z1623 32),Z5373,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2659,Z6909,Z2659,Z2659⟩,⟨Z3579,(R (R Z7766 u30 30) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z4816 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),Z5858,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z7141 u31 31) u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z328,Z4068,Z328,Z328⟩,⟨Z1163,Z4975,Z1163,Z1163⟩,⟨Z2166,Z6422,Z2166,Z2166⟩,⟨(R u121 Z2978 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4298,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1338,Z5153,Z1338,Z1338⟩,⟨(R u45 Z2414 45),(R Z6775 u46 46),(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3390,(R (R Z7588 u30 30) u31 31),Z3390,Z3390⟩⟩,⟨⟨Z742,Z4600,Z742,Z742⟩,⟨Z1717,Z5532,Z1717,Z1717⟩,⟨(R u124 Z2697 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3637,(R Z7800 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),(R Z4854 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2013,Z6054,Z2013,Z2013⟩,⟨Z2891,(R Z7179 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),Z5015,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2196,(R (R Z6592 u31 31) u111 111),Z2196,Z2196⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7391 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4401,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5233,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6822,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3456,(R (R Z7657 u31 31) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u112 Z791 112),Z4701,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1790,Z5579,Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z903,(R Z4757 u78 78),Z903,Z903⟩,⟨(R u4 Z1837 4),(R Z5703 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z7063,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3986 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1103,(R Z4909 u102 102),Z1103,Z1103⟩,⟨(R u112 Z2065 112),Z6170,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2930 121),(R (R Z7261 u31 31) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5079,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u111 111),(R Z6678 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3209,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4497 u102 102),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1544,Z5335,Z1544,Z1544⟩,⟨Z2611,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2611,Z2611⟩,⟨Z3538,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4782 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5756,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2783 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,(R Z4029 u78 78),Z281,Z281⟩,⟨Z1129,Z4942,Z1129,Z1129⟩,⟨Z2138,(R Z6314 u31 31),Z2138,Z2138⟩,⟨Z2946,Z7302,Z2946,Z2946⟩⟩,⟨⟨(R Z491 u78 78),(R Z4265 u102 102),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1316,(R Z5132 u102 102),Z1316,Z1316⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6739 u31 31),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3352,(R (R Z7521 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z714,Z4554,Z714,Z714⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5384,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,Z6917,Z2665,Z2665⟩,⟨Z3594,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R u117 Z2833 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,⟨Z1172,(R Z4993 u102 102),Z1172,Z1172⟩,⟨Z2175,(R Z6481 u111 111),Z2175,Z2175⟩,⟨(R u121 Z2982 121),(R Z7357 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4374 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1355 27),Z5163,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u63 Z2418 63),Z6781,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3417,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z753 u111 111),Z4614,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨(R u124 Z2701 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3647,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z4862 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2026,(R Z6090 u111 111),Z2026,Z2026⟩,⟨Z2898,Z7190,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1202 32),Z5023,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7397 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4405,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5254 u102 102),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R (R Z7672 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5657 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2731 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3707,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R Z4763 u78 78),Z913,Z913⟩,⟨(R u68 Z1853 68),Z5713,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z7068,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3996 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨(R Z2079 u102 102),Z6214,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2934 121),(R Z7275 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4214,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5086,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u60 60),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7467 u64 64) u128 128),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4508 u102 102),Z657,Z657⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5354 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2635 u59 59),Z6885,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3566,(R (R Z7750 u30 30) u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4789 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z5779,Z1928,Z1928⟩,⟨(R Z2805 u102 102),(R Z7125 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z306,(R Z4036 u78 78),Z306,Z306⟩,⟨(R Z1153 u31 31),Z4948,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2152,(R (R Z6346 u64 64) u128 128),Z2152,Z2152⟩,⟨(R u57 Z2954 57),(R Z7310 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4274,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1326,Z5139,Z1326,Z1326⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),(R Z6745 u111 111),(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3359,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z723,Z4569,Z723,Z723⟩,⟨(R u65 Z1689 65),Z5413,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,Z6924,Z2673,Z2673⟩,⟨Z3614,(R (R Z7788 u31 31) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,(R Z6014 u46 46),Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4100,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R Z5000 u102 102),Z1178,Z1178⟩,⟨Z2182,(R Z6493 u30 30),Z2182,Z2182⟩,⟨(R u124 Z3086 124),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4382,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z5188,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R u112 Z2493 112),(R Z6790 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3425,(R Z7639 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z757 u111 111),Z4674,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1760 u102 102),Z5547,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u124 Z2706 124),(R (R Z7006 u31 31) u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3674,(R (R Z7827 u46 46) u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3907,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z4870 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R Z2907 u128 128),Z7195,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4149,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1218,Z5042,Z1218,Z1218⟩,⟨(R Z2215 u59 59),(R (R Z6628 u64 64) u128 128),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7422 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4416,Z602,Z602⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨Z2560,(R (R Z6844 u30 30) u46 46),Z2560,Z2560⟩,⟨Z3472,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z859,(R (R Z4739 u78 78) u102 102),Z859,Z859⟩,⟨Z1815,(R Z5663 u102 102),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z926 27),(R Z4770 u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1860 68),Z5721,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z7077,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,(R Z4009 u78 78),Z249,Z249⟩,⟨Z1119,Z4921,Z1119,Z1119⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6234,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2938 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z461,Z4234,Z461,Z461⟩,⟨Z1288,Z5106,Z1288,Z1288⟩,⟨(R u124 Z2271 124),(R (R Z6710 u64 64) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3323,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4529,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z5363,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2647,Z6902,Z2647,Z2647⟩,⟨Z3572,(R (R Z7759 u30 30) u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4795 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),Z5805,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7132 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z317,(R Z4044 u78 78),Z317,Z317⟩,⟨Z1158,Z4969,Z1158,Z1158⟩,⟨Z2160,(R Z6390 u111 111),Z2160,Z2160⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7339 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z532,Z4291,Z532,Z532⟩,⟨Z1331,Z5146,Z1331,Z1331⟩,⟨(R u112 Z2386 112),Z6767,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3382,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z734,Z4581,Z734,Z734⟩,⟨(R u65 Z1700 65),(R Z5526 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),Z6938,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3619,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z4847 u78 78) u102 102),Z1023,Z1023⟩,⟨Z2004,(R (R Z6028 u64 64) u128 128),Z2004,Z2004⟩,⟨(R Z2880 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4113,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5007,Z1182,Z1182⟩,⟨Z2186,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2186,Z2186⟩,⟨(R u124 Z3093 124),(R Z7365 u31 31),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4387,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5223 u102 102),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6806,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3446,(R (R Z7649 u30 30) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z766 32),Z4685,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1764 u102 102),Z5557,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2715,(R Z7012 u46 46),Z2715,Z2715⟩,⟨Z3683,(R (R Z7837 u46 46) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3976 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1076,(R Z4889 u78 78),Z1076,Z1076⟩,⟨Z2046,Z6138,Z2046,Z2046⟩,⟨(R Z2911 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z5049,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,(R Z6642 u111 111),Z2224,Z2224⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z7433 u64 64) u128 128),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4474 u102 102),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1495,Z5281,Z1495,Z1495⟩,⟨Z2582,(R (R Z6852 u31 31) u46 46),Z2582,Z2582⟩,⟨Z3491,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z4745 u78 78),Z882,Z882⟩,⟨(R u4 Z1822 4),(R Z5670 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7044 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z895,(R Z4752 u78 78),Z895,Z895⟩,⟨(R u4 Z1833 4),(R Z5693 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z7056,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3983 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1100 u30 30),(R Z4899 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u112 Z2061 112),(R Z6158 u111 111),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2927 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4174,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5067,Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R Z6662 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3206 u128 128),(R Z7448 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4490 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1531,Z5308,Z1531,Z1531⟩,⟨Z2607,(R (R Z6873 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3531,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3791,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z4778 u78 78),Z956,Z956⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7087,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4025 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1126,Z4938,Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z7297 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4248,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1313 u30 30),(R Z5127 u102 102),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z6730 u64 64) u128 128),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3339,(R Z7508 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z709,Z4546,Z709,Z709⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5376,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2660,(R Z6913 u46 46),Z2660,Z2660⟩,⟨Z3589,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4817 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),Z5864,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z7142 u31 31) u111 111),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z329,(R Z4076 u102 102),Z329,Z329⟩,⟨Z1164,Z4977,Z1164,Z1164⟩,⟨Z2169,(R (R Z6448 u64 64) u128 128),Z2169,Z2169⟩,⟨(R u121 Z2979 121),(R (R Z7353 u30 30) u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4305,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1339,Z5159,Z1339,Z1339⟩,⟨(R u63 (R u45 Z2415 45) 63),(R Z6776 u111 111),(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,⟨Z3412,(R (R Z7594 u30 30) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z743,Z4606,Z743,Z743⟩,⟨Z1726,Z5533,Z1726,Z1726⟩,⟨Z2698,(R (R Z6970 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3641,(R Z7805 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),(R Z4855 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2016,(R Z6068 u31 31),Z2016,Z2016⟩,⟨Z2892,Z7180,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z365 68),Z4125,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1195,Z5016,Z1195,Z1195⟩,⟨Z2198,(R (R (R Z6597 u31 31) u64 64) u128 128),Z2198,Z2198⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7392 u46 46) u111 111),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4402,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R Z5247 u102 102),Z1447,Z1447⟩,⟨Z2507,(R Z6825 u46 46),Z2507,Z2507⟩,⟨Z3458,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u112 Z793 112),Z4702,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1796,Z5582,Z1796,Z1796⟩,⟨(R u53 Z2726 53),(R Z7023 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z905,(R Z4758 u78 78),Z905,Z905⟩,⟨(R u4 Z1838 4),Z5708,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7064 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3988 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1104,Z4910,Z1104,Z1104⟩,⟨Z2066,Z6174,Z2066,Z2066⟩,⟨(R u121 Z2931 121),(R (R Z7262 u31 31) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5082,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2241 u111 111),(R (R Z6686 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7457 u31 31) u46 46),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4498 u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5336,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2613,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2613,Z2613⟩,⟨Z3539,(R (R Z7744 u30 30) u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z4785 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),Z5757,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R Z7108 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z301,(R Z4030 u78 78),Z301,Z301⟩,⟨Z1135,Z4943,Z1135,Z1135⟩,⟨Z2140,(R Z6316 u31 31),Z2140,Z2140⟩,⟨(R u57 Z2951 57),(R Z7303 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4266 u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,(R Z5134 u102 102),Z1317,Z1317⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6740,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3353,(R (R Z7522 u30 30) u31 31),Z3353,Z3353⟩⟩,⟨⟨Z716,Z4556,Z716,Z716⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5386,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2666,Z6920,Z2666,Z2666⟩,⟨Z3595,(R (R Z7779 u31 31) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4824 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R u117 Z2835 117),(R Z7155 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨Z1175,(R Z4996 u102 102),Z1175,Z1175⟩,⟨Z2176,(R (R Z6489 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7358 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4376 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z5178,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u63 Z2420 63),(R Z6783 u30 30),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3420,(R (R Z7611 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R Z754 u111 111),Z4615,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1736,Z5542,Z1736,Z1736⟩,⟨(R u124 Z2703 124),(R (R Z6998 u30 30) u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3651,(R Z7819 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4863 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2027 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2901,(R Z7192 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z372 68),(R Z4141 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,Z5024,Z1211,Z1211⟩,⟨(R Z2210 u59 59),Z6606,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7407 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5256 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6839 u30 30) u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7677 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4733 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5658 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R (R Z7031 u46 46) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,(R Z4764 u78 78),Z914,Z914⟩,⟨(R u68 Z1854 68),Z5715,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z7070,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R (R Z4001 u78 78) u102 102),Z225,Z225⟩,⟨Z1115,Z4916,Z1115,Z1115⟩,⟨Z2083,(R Z6218 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R Z7280 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z440,Z4218,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5103 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R (R Z7478 u64 64) u128 128),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z663,Z4514,Z663,Z663⟩,⟨(R Z1551 u78 78),(R Z5358 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2639 u59 59),Z6886,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3568,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4790 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z5784,Z1931,Z1931⟩,⟨Z2806,(R (R Z7127 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z310,(R Z4041 u78 78),Z310,Z310⟩,⟨(R Z1154 u31 31),Z4950,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2157 u46 46),(R (R Z6348 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7317 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,Z4275,Z515,Z515⟩,⟨Z1328,Z5142,Z1328,Z1328⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R Z6747 u64 64) u128 128),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3373,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z728 u31 31),Z4570,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u65 Z1692 65),(R Z5521 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R (R Z6931 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3615,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3868,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R (R Z4843 u78 78) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,(R Z6018 u111 111),Z1998,Z1998⟩,⟨(R u117 Z2848 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4102,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,Z5002,Z1179,Z1179⟩,⟨Z2183,(R (R Z6530 u64 64) u128 128),Z2183,Z2183⟩,⟨(R u124 Z3087 124),(R Z7362 u31 31),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4384,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R Z5196 u102 102),Z1394,Z1394⟩,⟨(R u112 Z2495 112),(R (R Z6792 u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3427,(R (R Z7642 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R Z1761 u102 102),Z5549,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2707 124),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3675,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3966,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4871 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z6129 u30 30),Z2033,Z2033⟩,⟨Z2908,Z7197,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z379 68),Z4150,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,Z5043,Z1221,Z1221⟩,⟨Z2217,Z6630,Z2217,Z2217⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7424 u30 30),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4469 u102 102),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1476,Z5268,Z1476,Z1476⟩,⟨Z2575,(R (R Z6845 u30 30) u111 111),Z2575,Z2575⟩,⟨Z3475,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z864,(R Z4740 u78 78),Z864,Z864⟩,⟨Z1816,(R Z5666 u102 102),Z1816,Z1816⟩,⟨(R u117 Z2738 117),Z7037,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z935 27),(R (R Z4772 u78 78) u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7078 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,(R Z4010 u78 78),Z250,Z250⟩,⟨Z1120,Z4923,Z1120,Z1120⟩,⟨(R u121 Z2112 121),(R Z6254 u30 30),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,Z4238,Z462,Z462⟩,⟨Z1302,Z5109,Z1302,Z1302⟩,⟨(R u112 Z2273 112),(R (R Z6712 u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4530,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5364,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2648,Z6905,Z2648,Z2648⟩,⟨Z3574,(R (R Z7760 u30 30) u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4797 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1946 u46 46),Z5807,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z322,Z4052,Z322,Z322⟩,⟨Z1160,Z4970,Z1160,Z1160⟩,⟨(R Z2161 u46 46),(R (R Z6398 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7342 u64 64) u128 128),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4293,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1335,Z5148,Z1335,Z1335⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z6769 u30 30),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3384,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z736,Z4582,Z736,Z736⟩,⟨(R u65 Z1703 65),(R Z5527 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u60 60),(R Z6942 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3620,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R Z4849 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2007,Z6034,Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z7173,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4114,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),Z5008,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2188,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2188,Z2188⟩,⟨(R u124 Z3094 124),(R (R Z7367 u31 31) u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4388,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5226,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z6808 u30 30),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3451,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z770 32),Z4686,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7013 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3977 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1088,(R Z4890 u78 78),Z1088,Z1088⟩,⟨(R Z2052 u48 48),Z6142,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),Z7220,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4168,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1231,Z5052,Z1231,Z1231⟩,⟨Z2225,(R (R Z6650 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7440 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4475 u102 102),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨Z2583,(R (R Z6853 u31 31) u111 111),Z2583,Z2583⟩,⟨Z3498,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z4746 u78 78),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z5674 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z7046,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R Z4754 u78 78),Z897,Z897⟩,⟨(R u4 Z1834 4),(R Z5696 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z7058 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3984 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1101 u30 30),Z4905,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2062,(R (R Z6166 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u57 Z2928 57),(R (R Z7254 u30 30) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4181,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5071,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2238 u111 111),(R (R Z6670 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3207 u128 128),(R (R Z7449 u30 30) u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4493 u102 102),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1533,(R Z5328 u102 102),Z1533,Z1533⟩,⟨Z2608,(R (R Z6877 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3533,(R (R Z7732 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4779 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1874 53),Z5748,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4026 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1127,(R Z4940 u102 102),Z1127,Z1127⟩,⟨(R Z2131 u109 109),(R (R Z6292 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2944 121),(R Z7298 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4257,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1314 u30 30),(R Z5128 u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2282 124),Z6736,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3341,(R (R Z7511 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z710,Z4548,Z710,Z710⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5378,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,(R Z6914 u111 111),Z2661,Z2661⟩,⟨Z3591,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4820 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z330,Z4080,Z330,Z330⟩,⟨Z1165,(R Z4991 u102 102),Z1165,Z1165⟩,⟨Z2171,(R Z6457 u31 31),Z2171,Z2171⟩,⟨(R u121 Z2980 121),(R Z7354 u30 30),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z546,Z4306,Z546,Z546⟩,⟨Z1340,Z5160,Z1340,Z1340⟩,⟨(R u45 Z2416 45),(R (R Z6778 u64 64) u128 128),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3413,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z745,Z4608,Z745,Z745⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨Z2699,(R Z6973 u31 31),Z2699,Z2699⟩,⟨Z3642,(R (R Z7812 u46 46) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2024 u111 111),Z6078,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2895,Z7181,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1196 32),Z5017,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2202,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2202,Z2202⟩,⟨(R u124 Z3102 124),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4403,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5248 u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3462,(R (R Z7666 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4704,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1797,(R Z5653 u102 102),Z1797,Z1797⟩,⟨(R u53 Z2728 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3692,(R (R Z7849 u46 46) u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R Z4759 u78 78),Z908,Z908⟩,⟨(R u68 Z1848 68),Z5711,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z7065 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3993 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,Z4911,Z1107,Z1107⟩,⟨(R u112 Z2073 112),(R Z6200 u31 31),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2932 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4206 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5083,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7458 u31 31) u111 111),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,(R Z4505 u102 102),Z653,Z653⟩,⟨(R Z1548 u96 96),(R Z5352 u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2623,(R (R Z6883 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3540,(R (R Z7745 u30 30) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R Z4787 u78 78) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),Z5759,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),(R Z7114 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z302,(R Z4032 u78 78),Z302,Z302⟩,⟨(R Z1150 u31 31),Z4946,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2145,(R Z6334 u46 46),Z2145,Z2145⟩,⟨(R u57 Z2952 57),(R Z7304 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z493,Z4270,Z493,Z493⟩,⟨Z1320,(R Z5136 u102 102),Z1320,Z1320⟩,⟨(R u45 Z2308 45),Z6743,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3355,(R (R Z7527 u30 30) u46 46),Z3355,Z3355⟩⟩,⟨⟨Z718,Z4566,Z718,Z718⟩,⟨Z1659,Z5388,Z1659,Z1659⟩,⟨Z2667,(R Z6922 u30 30),Z2667,Z2667⟩,⟨Z3596,(R (R Z7784 u31 31) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R Z5990 u30 30),Z1986,Z1986⟩,⟨(R u117 Z2836 117),(R Z7160 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4088,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z4997 u102 102),Z1176,Z1176⟩,⟨Z2180,(R (R Z6490 u64 64) u128 128),Z2180,Z2180⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7359 u30 30) u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4380,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z5179,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R u63 Z2421 63),(R Z6784 u31 31),(R u63 Z2421 63),(R u63 Z2421 63)⟩,⟨Z3422,(R (R Z7627 u46 46) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z755 u111 111),Z4616,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1746,Z5545,Z1746,Z1746⟩,⟨Z2704,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2704,Z2704⟩,⟨Z3671,(R (R Z7822 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4864 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2028 u111 111),(R (R Z6100 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2904,(R Z7193 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z373 68),(R Z4142 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1212,Z5025,Z1212,Z1212⟩,⟨(R Z2212 u59 59),(R Z6618 u111 111),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4408,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5258,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6840 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R (R Z7681 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4735 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z5659 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,(R Z4766 u78 78),Z916,Z916⟩,⟨(R u68 Z1857 68),Z5719,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R Z7072 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R (R Z4004 u78 78) u102 102),Z228,Z228⟩,⟨Z1116,Z4917,Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z6222 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z456,Z4220,Z456,Z456⟩,⟨(R u121 Z1279 121),Z5104,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3319,(R (R Z7482 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4517,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5359 u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2645,(R Z6898 u111 111),Z2645,Z2645⟩,⟨Z3569,(R (R Z7756 u30 30) u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4793 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R (R Z7128 u30 30) u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z315,(R Z4042 u78 78),Z315,Z315⟩,⟨Z1156,(R Z4967 u102 102),Z1156,Z1156⟩,⟨(R Z2158 u46 46),Z6350,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z523,Z4278,Z523,Z523⟩,⟨Z1329,Z5143,Z1329,Z1329⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6755 u31 31),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3375,(R Z7542 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z732,Z4573,Z732,Z732⟩,⟨(R u65 Z1694 65),(R Z5522 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,Z6934,Z2679,Z2679⟩,⟨Z3616,(R (R (R Z7791 u31 31) u46 46) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R (R Z4844 u78 78) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2001,(R (R Z6025 u64 64) u128 128),Z2001,Z2001⟩,⟨Z2859,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),Z4103,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5003,Z1180,Z1180⟩,⟨Z2184,(R (R Z6532 u64 64) u128 128),Z2184,Z2184⟩,⟨(R u124 Z3088 124),(R Z7363 u31 31),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4385,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5199,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2498 112),(R Z6796 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3430,(R (R Z7643 u30 30) u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z761 32),Z4677,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1762,Z5554,Z1762,Z1762⟩,⟨(R u124 Z2709 124),Z7009,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3677,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3973 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4872 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,(R Z6130 u30 30),Z2034,Z2034⟩,⟨(R Z2909 u128 128),(R Z7198 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,⟨Z1224,Z5045,Z1224,Z1224⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z7425 u31 31),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4470 u102 102),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1479,Z5273,Z1479,Z1479⟩,⟨Z2576,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2576,Z2576⟩,⟨Z3488,(R (R Z7688 u30 30) u31 31),Z3488,Z3488⟩⟩,⟨⟨Z869,(R Z4741 u78 78),Z869,Z869⟩,⟨Z1817,(R Z5667 u102 102),Z1817,Z1817⟩,⟨(R u117 Z2739 117),Z7038,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z4773 u78 78),Z940,Z940⟩,⟨(R u68 Z1863 68),Z5738,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z7079 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,(R Z4011 u78 78),Z251,Z251⟩,⟨Z1123,(R Z4925 u102 102),Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R Z6260 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,Z4245,Z464,Z464⟩,⟨(R Z1310 u30 30),Z5110,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6716,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3331,(R (R Z7488 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),Z5367,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2649,(R Z6907 u30 30),Z2649,Z2649⟩,⟨Z3575,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4814 u78 78) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7134 u30 30) u111 111),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z323,Z4056,Z323,Z323⟩,⟨Z1161,Z4973,Z1161,Z1161⟩,⟨(R Z2162 u46 46),(R (R Z6400 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7349 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z541,Z4294,Z541,Z541⟩,⟨Z1336,Z5151,Z1336,Z1336⟩,⟨(R u45 Z2412 45),(R Z6770 u31 31),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3385,(R Z7568 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z737,Z4584,Z737,Z737⟩,⟨Z1706,(R Z5528 u102 102),Z1706,Z1706⟩,⟨Z2693,(R Z6943 u111 111),Z2693,Z2693⟩,⟨Z3633,Z7797,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R Z4850 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2009,Z6038,Z2009,Z2009⟩,⟨Z2882,Z7176,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z352 4),Z4115,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,Z5010,Z1186,Z1186⟩,⟨Z2189,(R (R Z6589 u31 31) u111 111),Z2189,Z2189⟩,⟨(R u124 Z3098 124),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4397,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),Z5230,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R Z6817 u64 64) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3454,(R Z7652 u31 31),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z772 32),Z4693,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z3980 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1095,(R Z4892 u78 78),Z1095,Z1095⟩,⟨Z2053,Z6146,Z2053,Z2053⟩,⟨(R u57 Z2917 57),(R Z7229 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4169,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5061 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,(R (R Z6652 u64 64) u128 128),Z2230,Z2230⟩,⟨Z3203,(R (R Z7443 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z620,(R Z4478 u102 102),Z620,Z620⟩,⟨Z1497,Z5301,Z1497,Z1497⟩,⟨Z2585,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2585,Z2585⟩,⟨Z3527,(R (R Z7711 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z888,(R Z4747 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z5675 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z7048,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,(R (R Z4756 u78 78) u102 102),Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z5700 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z7059 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3985 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1102 u30 30),Z4907,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u112 Z2064 112),(R (R Z6168 u64 64) u128 128),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4182,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5076 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R (R Z6672 u64 64) u128 128),Z2239,Z2239⟩,⟨(R Z3208 u128 128),(R (R Z7450 u30 30) u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4494 u102 102),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1535,Z5331,Z1535,Z1535⟩,⟨Z2610,(R (R Z6878 u46 46) u111 111),Z2610,Z2610⟩,⟨Z3534,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z4780 u78 78),Z966,Z966⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5755,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2781 117),(R Z7097 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4028 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1128,Z4941,Z1128,Z1128⟩,⟨Z2136,(R Z6310 u30 30),Z2136,Z2136⟩,⟨(R u121 Z2945 121),Z7299,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z490,Z4258,Z490,Z490⟩,⟨Z1315,(R Z5129 u102 102),Z1315,Z1315⟩,⟨(R u124 Z2284 124),(R Z6738 u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3351,Z7514,Z3351,Z3351⟩⟩,⟨⟨Z712,Z4553,Z712,Z712⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5380,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2663,(R (R Z6916 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3593,(R (R Z7773 u31 31) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4821 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,Z5966,Z1981,Z1981⟩,⟨(R u53 Z2822 53),(R Z7148 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z332,Z4082,Z332,Z332⟩,⟨Z1169,(R Z4992 u102 102),Z1169,Z1169⟩,⟨Z2173,Z6470,Z2173,Z2173⟩,⟨(R u121 Z2981 121),(R Z7356 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4373 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1349 27),Z5161,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6779,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,⟨Z3415,(R (R Z7601 u31 31) u46 46),Z3415,Z3415⟩⟩,⟨⟨Z748,Z4613,Z748,Z748⟩,⟨Z1734,Z5538,Z1734,Z1734⟩,⟨(R u124 Z2700 124),(R (R Z6981 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3645,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1039 53),(R Z4859 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2025 u111 111),(R Z6086 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2897,(R (R Z7187 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z367 68),Z4133,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1197 32),Z5019,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2204,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2204,Z2204⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4404,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5249 u102 102),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6831,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,(R Z7670 u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z814 1),Z4713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5654 u102 102),Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z7028 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R Z4762 u78 78),Z911,Z911⟩,⟨(R u68 Z1851 68),Z5712,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7067 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R Z3994 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,Z4912,Z1113,Z1113⟩,⟨(R u112 Z2076 112),Z6206,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),(R Z7268 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4210,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5084,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u48 48),(R (R Z6690 u46 46) u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7460 u31 31) u64 64) u128 128),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R Z4506 u102 102),Z654,Z654⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5353 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2634 u59 59),Z6884,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3563,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z970,(R Z4788 u78 78),Z970,Z970⟩,⟨(R (R Z1919 u102 102) u109 109),Z5774,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2788 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z303,(R Z4034 u78 78),Z303,Z303⟩,⟨(R Z1151 u31 31),Z4947,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2151,(R Z6338 u111 111),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z503 27),Z4273,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1325,Z5138,Z1325,Z1325⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R Z6744 u46 46),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3357,(R (R Z7528 u30 30) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z720,Z4567,Z720,Z720⟩,⟨(R u1 Z1663 1),Z5410,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R Z6923 u31 31),Z2672,Z2672⟩,⟨Z3613,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4839 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,(R Z5994 u31 31),Z1988,Z1988⟩,⟨(R u117 Z2844 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4098,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R Z4998 u102 102),Z1177,Z1177⟩,⟨Z2181,(R (R Z6492 u64 64) u128 128),Z2181,Z2181⟩,⟨(R u121 Z3039 121),(R Z7360 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4381,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z5181,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨(R u112 Z2491 112),Z6788,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3424,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z756 u111 111),Z4673,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1752,Z5546,Z1752,Z1752⟩,⟨Z2705,(R (R Z7005 u31 31) u46 46),Z2705,Z2705⟩,⟨Z3672,(R Z7824 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4866 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2029 u111 111),Z6106,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2906 u128 128),Z7194,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4146,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1215,Z5027,Z1215,Z1215⟩,⟨(R Z2213 u59 59),(R (R Z6626 u64 64) u128 128),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3158,(R Z7413 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨Z1474,Z5259,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6843 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z7682 u46 46) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4737 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5661 u102 102),Z1814,Z1814⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7035 u64 64) u111 111) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z4768 u78 78),Z917,Z917⟩,⟨(R u68 Z1859 68),Z5720,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7073 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z248,(R Z4008 u78 78),Z248,Z248⟩,⟨Z1117,Z4919,Z1117,Z1117⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z6232 u64 64) u128 128),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2937 121),(R (R Z7287 u46 46) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨(R u121 Z1280 121),Z5105,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2269 112),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R (R Z7483 u46 46) u111 111),Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4520,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1593,(R Z5361 u102 102),Z1593,Z1593⟩,⟨Z2646,(R (R Z6900 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3570,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4794 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1940,Z5803,Z1940,Z1940⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7129 u30 30),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z316,(R Z4043 u78 78),Z316,Z316⟩,⟨Z1157,Z4968,Z1157,Z1157⟩,⟨(R Z2159 u46 46),Z6370,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7334 u31 31),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z526,Z4290,Z526,Z526⟩,⟨Z1330,Z5144,Z1330,Z1330⟩,⟨(R (R u45 Z2321 45) u61 61),(R (R Z6763 u64 64) u128 128),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3380,(R (R Z7561 u46 46) u111 111),Z3380,Z3380⟩⟩,⟨⟨Z733,Z4574,Z733,Z733⟩,⟨(R u65 Z1698 65),(R Z5523 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),(R Z6937 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3617,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3874,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R (R Z4845 u78 78) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2003,(R (R Z6026 u64 64) u128 128),Z2003,Z2003⟩,⟨Z2878,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4108,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5006,Z1181,Z1181⟩,⟨Z2185,(R (R Z6554 u30 30) u46 46),Z2185,Z2185⟩,⟨(R u124 Z3092 124),(R Z7364 u31 31),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4386,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1396 27),Z5206,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R Z6805 u64 64) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3443,(R (R Z7648 u30 30) u46 46),Z3443,Z3443⟩⟩,⟨⟨(R u32 Z764 32),Z4678,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1763 u102 102),Z5555,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u124 Z2710 124),Z7010,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3679,(R Z7834 u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3975 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4874 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2042,(R Z6134 u31 31),Z2042,Z2042⟩,⟨(R Z2910 u128 128),(R Z7199 u111 111),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4165,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5047,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,(R Z6638 u46 46),Z2223,Z2223⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z7430 u46 46),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z608 45),(R Z4473 u102 102),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1481,Z5280,Z1481,Z1481⟩,⟨Z2581,(R Z6851 u31 31),Z2581,Z2581⟩,⟨Z3489,(R (R Z7693 u30 30) u46 46),Z3489,Z3489⟩⟩,⟨⟨Z879,(R Z4742 u78 78),Z879,Z879⟩,⟨Z1818,(R Z5668 u102 102),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7042,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R Z4774 u78 78),Z947,Z947⟩,⟨(R u68 Z1864 68),Z5739,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z254,(R Z4012 u78 78),Z254,Z254⟩,⟨Z1124,Z4926,Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z6278 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),Z7293,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z466,Z4246,Z466,Z466⟩,⟨(R Z1311 u30 30),Z5111,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 Z2275 112),Z6719,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R (R Z7500 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z706,Z4533,Z706,Z706⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5369,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2658,(R Z6908 u31 31),Z2658,Z2658⟩,⟨Z3577,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3831,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4815 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),Z5812,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z327,Z4060,Z327,Z327⟩,⟨Z1162,Z4974,Z1162,Z1162⟩,⟨Z2164,(R Z6416 u31 31),Z2164,Z2164⟩,⟨(R u121 Z2977 121),(R Z7350 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4297,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1337,Z5152,Z1337,Z1337⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6774,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,⟨Z3386,(R (R Z7587 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z739,Z4598,Z739,Z739⟩,⟨Z1712,(R Z5530 u102 102),Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R (R Z6945 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3635,(R Z7799 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4853 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,Z6042,Z2010,Z2010⟩,⟨(R Z2883 u64 64),(R Z7178 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4116,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),Z5012,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2194,(R (R Z6590 u31 31) u111 111),Z2194,Z2194⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7387 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4398,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),Z5231,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z6819 u30 30),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3455,(R (R Z7656 u31 31) u46 46),Z3455,Z3455⟩⟩,⟨⟨(R Z780 u48 48),Z4694,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1787,Z5577,Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z7018 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R (R Z7843 u46 46) u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z3981 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1097 u30 30),(R Z4894 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2055 u48 48),Z6150,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2918 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4170,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1233 u96 96),Z5063,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,Z6654,Z2235,Z2235⟩,⟨Z3204,(R (R Z7444 u30 30) u31 31),Z3204,Z3204⟩⟩,⟨⟨Z637,(R Z4480 u102 102),Z637,Z637⟩,⟨Z1498,Z5303,Z1498,Z1498⟩,⟨Z2598,(R Z6859 u46 46),Z2598,Z2598⟩,⟨Z3528,(R (R Z7727 u46 46) u111 111),Z3528,Z3528⟩⟩,⟨⟨Z890,(R Z4749 u78 78),Z890,Z890⟩,⟨(R u4 Z1828 4),(R Z5676 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30770 ok30770)
