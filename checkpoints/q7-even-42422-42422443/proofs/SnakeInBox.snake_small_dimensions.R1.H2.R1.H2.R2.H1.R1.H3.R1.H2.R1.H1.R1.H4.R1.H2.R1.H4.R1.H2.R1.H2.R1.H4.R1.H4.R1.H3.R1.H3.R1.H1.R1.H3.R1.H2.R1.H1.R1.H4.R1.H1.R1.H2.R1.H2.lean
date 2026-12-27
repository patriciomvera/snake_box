import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s19626 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1035953267547095140) (lf 155659) (lf 155659)) (node (lf 11068532857727317475340) (lf 1022435873809694758) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728595) (lf 2056379)) (node (node (lf 13624270987) (lf 15436021862) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 846777895350632474) (lf 31339638464533) (lf 31339638464533)) (lf 17114554575) (lf 3391789)) (node (node (lf 83418980840614172431630340) (lf 963872581281824826) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1564735) (lf 909355) (lf 3424613)) (node (node (lf 11476967587) (lf 1022405085873045518) (lf 11476967587) (lf 11476967587)) (lf 7047159881) (lf 16175145137) (lf 783720902088310828))) (node (node (node (lf 1089541) (lf 119858445107246) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 124809066807384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48934106488855) (lf 17114783935)) (node (node (lf 9961448974183116652550) (lf 94566053740588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424645268) (lf 972880884343177248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1859747) (lf 3522875)) (node (node (lf 2214797335) (lf 963883576398102606) (lf 2214797335) (lf 2214797335)) (lf 175926021586976) (lf 7584194661) (lf 3424627)) (node (node (lf 6641602578041397330052) (lf 1022413882368851988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13893214411) (lf 2007219) (lf 1144009971790233646))) (node (node (node (lf 1630343) (lf 125358150811726) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 6789194529629104635916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 66526426882133) (lf 3211529)) (node (node (lf 5435957261) (lf 918829987938271278) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287171734) (lf 972880885953790008) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 57731273252903) (lf 3293511)) (node (node (lf 12416458905) (lf 8855464093750886432854) (lf 12416458905) (lf 12416458905)) (lf 97926681115943860034904068) (lf 16980484301) (lf 3539325)) (node (node (lf 3288670245) (lf 1022408385213284378) (lf 3288670245) (lf 3288670245)) (lf 13758931085) (lf 8389566549) (lf 1080966174076698682))) (node (node (node (lf 1253521) (lf 14630518874) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328744) (lf 6789140490831622602772) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12765696388194831515674) (lf 3227927)) (node (node (lf 1543675923) (lf 8043708256622689763380) (lf 1543675923) (lf 1543675923)) (lf 105015911276699) (lf 66528037642341) (lf 3359067)) (node (node (lf 1812111373) (lf 1022401787203895308) (lf 1812111373) (lf 1812111373)) (lf 127008023044291) (lf 16040911055) (lf 1089620)) (node (node (lf 3959791659) (lf 1022424878290599968) (lf 3959791659) (lf 3959791659)) (lf 53331750412365) (lf 17114783959) (lf 8926462036)))) (node (node (node (node (lf 1204357) (lf 1135032459349426276) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1022424879364341808) (lf 103915460059277) (lf 103915460059277)) (lf 14698602707) (lf 208915598884980)) (node (node (lf 1155085) (lf 16912449656) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8560181047596826542106) (lf 103916265447589) (lf 103916265447589)) (lf 17047437526) (lf 3457327)) (node (node (lf 810731505810817156) (lf 1026922976333529146) (lf 810731505810817156) (lf 810731505810817156)) (lf 69823216705583) (lf 1958125) (lf 3457383)) (node (node (lf 1351717) (lf 1022418280012775438) (lf 1351717) (lf 1351717)) (lf 15638012103) (lf 974965) (lf 927836090164428844))) (node (node (node (lf 565253) (lf 119858847760436) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 1022431477776384068) (lf 34637904994319) (lf 34637904994319)) (lf 14564384967) (lf 17114833137)) (node (node (lf 783705509597364358) (lf 981879283209945132) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819308711) (lf 7010555471708161441828) (lf 12819308711) (lf 12819308711)) (lf 107598678076773038304280612) (lf 3440961)) (node (node (lf 3825410069) (lf 1035945568885194836) (lf 3825410069) (lf 3825410069)) (lf 14161584323) (lf 7315693645) (lf 3424633)) (node (node (lf 10846892702916925472774) (lf 1022425976996937748) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14698537163) (lf 2056419) (lf 98964972666932))) (node (node (node (lf 335897) (lf 138552290541646) (lf 335897) (lf 335897)) (node (lf 8781505959783715618958) (lf 8560117989505461846028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 103971162662587912732344344) (lf 3326217)) (node (node (lf 9731956877) (lf 963865984212058158) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 972885284268736580) (lf 66524279119913) (lf 66524279119913)) (lf 135805324288199) (lf 3211601)) (node (node (lf 1269787) (lf 1026940568519573594) (lf 1269787) (lf 1269787)) (lf 8412634141899923931268) (lf 8523751535) (lf 3441023)) (node (node (lf 7046897705) (lf 138001327013914) (lf 7046897705) (lf 7046897705)) (lf 44535523106831) (lf 7852433461) (lf 1035940073407561804))) (node (node (node (lf 1646745) (lf 14630715482) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 7231952420594004721684) (lf 1466419) (lf 1466419)) (lf 14698569883) (lf 3490077)) (node (node (lf 10403094675) (lf 8412697181293080428596) (lf 10403094675) (lf 10403094675)) (lf 9224227824150619963546) (lf 108807751488355205353373736) (lf 3490139)) (node (node (lf 6509830169) (lf 1022413881831981068) (lf 6509830169) (lf 6509830169)) (lf 8486466154191170060422) (lf 16040714415) (lf 1106016)) (node (node (lf 12550774955) (lf 1044959918857977888) (lf 12550774955) (lf 12550774955)) (lf 101553310987325458780586000) (lf 66527500640313) (lf 119855827910746)))) (node (node (node (node (lf 1204359) (lf 1135039056419192944) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 1044959919931719728) (lf 103915728511117) (lf 103915728511117)) (lf 981902380672499858) (lf 2072813)) (node (node (lf 81000834017446539126980612) (lf 783720899605282860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 846773497706709024) (lf 134702591025301) (lf 134702591025301)) (lf 193520556769360) (lf 3424565)) (node (node (lf 1252013892092182534) (lf 963882476215369804) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 17114325167) (lf 1958115) (lf 3457387)) (node (node (lf 88255274378863047984037892) (lf 1022431474152505358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14564335817) (lf 974899) (lf 1026915281966759980))) (node (node (node (lf 1613957) (lf 12483035194) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 1044959922079203408) (lf 97318524510351) (lf 97318524510351)) (lf 119311441649815) (lf 2081008)) (node (node (lf 927837190347636870) (lf 1080958476085887020) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16577405095) (lf 846777896827027504) (lf 16577405095) (lf 16577405095)) (lf 134705812644005) (lf 3547567)) (node (node (lf 5973155865) (lf 126451891093588) (lf 5973155865) (lf 5973155865)) (lf 8338874188302428700867) (lf 7315497005) (lf 3187075)) (node (node (lf 11745419427) (lf 1022405086409916438) (lf 11745419427) (lf 11745419427)) (lf 1679437) (lf 1728691) (lf 1026919680013271092))) (node (node (node (lf 1187975) (lf 15301640276) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 8560262104693537964044) (lf 62125695688749) (lf 62125695688749)) (lf 119311374549144) (lf 3244303)) (node (node (lf 10805715085) (lf 8855419035764380090414) (lf 10805715085) (lf 10805715085)) (lf 1531963) (lf 9076870068535266394278) (lf 3424597)) (node (node (lf 102264984453258) (lf 1144039658134208608) (lf 102264984453258) (lf 102264984453258)) (lf 56630687948871) (lf 7449927759) (lf 11543814188)) (node (node (lf 15637749927) (lf 1022435873004388378) (lf 15637749927) (lf 15637749927)) (lf 114912858267791) (lf 2023543) (lf 1026933973664432206))) (node (node (node (lf 1812045835) (lf 16107044960) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 1044938477575929876) (lf 12148170915) (lf 12148170915)) (lf 16980336845) (lf 3260709)) (node (node (lf 12013723795) (lf 1035926877187604532) (lf 12013723795) (lf 12013723795)) (lf 139100906021045) (lf 8855486620552901755048) (lf 3408225)) (node (node (lf 10805772432) (lf 1022424876948422668) (lf 10805772432) (lf 10805772432)) (lf 5436416071) (lf 13577312605488510992432) (lf 15436144742)) (node (node (lf 11745452171) (lf 1022424878559035428) (lf 11745452171) (lf 11745452171)) (lf 132505178595533) (lf 13872496542763149099064) (lf 119855693889626)))) (node (node (node (node (lf 1335443) (lf 119858310889516) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 124807724630084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 48933972254741) (lf 14093884496544902529086)) (node (node (lf 7527046280383705464964) (lf 8043618180232095678508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 7674674284960909033504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843875) (lf 3391803)) (node (node (lf 14429642899) (lf 1026932871938179148) (lf 14429642899) (lf 14429642899)) (lf 4228259873) (lf 1859755) (lf 3457393)) (node (node (lf 125905692565667) (lf 1022401787740766228) (lf 125905692565667) (lf 125905692565667)) (lf 1663051) (lf 2023669) (lf 1135001673023848492))) (node (node (node (lf 581639) (lf 13690896460) (lf 581639) (lf 581639)) (node (lf 131403519221903) (lf 846761401736445964) (lf 131403519221903) (lf 131403519221903)) (lf 16577650887) (lf 3514795)) (node (node (lf 3288473615) (lf 8043591159733843034158) (lf 3288473615) (lf 3288473615)) (node (lf 855785096216887446) (lf 891816092124102704) (lf 855785096216887446) (lf 855785096216887446)) (lf 9003074085041039229092) (lf 3342661)) (node (node (lf 14563877015) (lf 1080981565830070358) (lf 14563877015) (lf 14563877015)) (lf 55531042086981) (lf 16175177901) (lf 3416479)) (node (node (lf 2751782949) (lf 1022425977131155478) (lf 2751782949) (lf 2751782949)) (lf 13758980237) (lf 8121131109) (lf 1135006071070359604))) (node (node (node (lf 1187973) (lf 14362083414) (lf 1187973) (lf 1187973)) (node (lf 132503030849709) (lf 972880883135217678) (lf 132503030849709) (lf 132503030849709)) (lf 14564262040) (lf 3277077)) (node (node (lf 14027071633) (lf 1144009971320225838) (lf 14027071633) (lf 14027071633)) (lf 11585104751532957843482) (lf 66527500755045) (lf 3473751)) (node (node (lf 981886983751221386) (lf 1144052852273938528) (lf 981886983751221386) (lf 981886983751221386)) (lf 98531217821735768226848774) (lf 17114734831) (lf 12080685108)) (node (node (lf 12416589993) (lf 1022413883174158368) (lf 12416589993) (lf 12416589993)) (lf 13893197967) (lf 8523800679) (lf 8926265428))) (node (node (node (lf 11476770955) (lf 126459138850916) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 972880883672088598) (lf 1466515) (lf 1466515)) (lf 16913219788) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 918836585008037946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135011022429913260) (lf 909421) (lf 3514795)) (node (node (lf 10805772432) (lf 1044959917515800588) (lf 10805772432) (lf 10805772432)) (lf 5973286981) (lf 16175194321) (lf 16912523388)) (node (node (lf 1417261) (lf 124807187578918) (lf 1417261) (lf 1417261)) (lf 941365585509941392) (lf 1007675) (lf 131950321729632))))) (node (node (node (node (node (lf 286731) (lf 1035953267681312868) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1044959919260631078) (lf 97318390292645) (lf 97318390292645)) (lf 5839167571) (lf 2072701)) (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 936852086921494554) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 17114521807) (lf 3440941)) (node (node (lf 99516071190675) (lf 981886979791339578) (lf 99516071190675) (lf 99516071190675)) (lf 4228341807) (lf 811051) (lf 3457381)) (node (node (lf 12013838499) (lf 1022407284896333838) (lf 12013838499) (lf 12013838499)) (lf 13490512069) (lf 132506789224625) (lf 810742499852582956))) (node (node (node (lf 106501) (lf 11677728814) (lf 106501) (lf 106501)) (node (lf 8707709976289488437388) (lf 127558584074344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12618104419557713788998) (lf 2089199)) (node (node (lf 9961593089371192508422) (lf 963864884700430380) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819308723) (lf 1044938478381236256) (lf 12819308723) (lf 12819308723)) (lf 1876069) (lf 3350935)) (node (node (lf 3825410071) (lf 1026933972792016974) (lf 3825410071) (lf 3825410071)) (lf 175925618933792) (lf 8389533805) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 1022418280415428628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13758980291) (lf 2023651) (lf 837768495663366196))) (node (node (node (lf 204817) (lf 126457662455886) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 846773496364531724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526963769431) (lf 3227913)) (node (node (lf 3288604689) (lf 927837187193028654) (lf 3288604689) (lf 3288604689)) (node (lf 1107989973884518550) (lf 936853188714823742) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 108203214782563847118798918) (lf 3342663)) (node (node (lf 14563942553) (lf 1026938370838528086) (lf 14563942553) (lf 14563942553)) (lf 125907840311491) (lf 16980484269) (lf 3359103)) (node (node (lf 3825541157) (lf 1022413882771505178) (lf 3825541157) (lf 3825541157)) (lf 15906480269) (lf 8389566517) (lf 102263507845178))) (node (node (node (lf 1384593) (lf 125358956118106) (lf 1384593) (lf 1384593)) (node (lf 1080961229026328720) (lf 846766899831537684) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1794259) (lf 3277079)) (node (node (lf 3422724115) (lf 927840485727911988) (lf 3422724115) (lf 3422724115)) (lf 105015911211163) (lf 62129454227529) (lf 3391835)) (node (node (lf 2214764557) (lf 1022405085738827788) (lf 2214764557) (lf 2214764557)) (lf 127008023109831) (lf 16040911023) (lf 14362402902)) (node (node (lf 3959808043) (lf 1022425977802244128) (lf 3959808043) (lf 3959808043)) (lf 62127843434573) (lf 2089207) (lf 1035945570965700694)))) (node (node (node (node (lf 1335429) (lf 1080990363332509798) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1022425978875985968) (lf 103915728511141) (lf 103915728511141)) (lf 14430134467) (lf 208915598884972)) (node (node (lf 3020038157) (lf 783720898799976492) (lf 3020038157) (lf 3020038157)) (node (lf 103916265447573) (lf 8560226083593100328986) (lf 103916265447573) (lf 103916265447573)) (lf 17047437518) (lf 3309873)) (node (node (lf 98966046916740) (lf 1035930175722487866) (lf 98966046916740) (lf 98966046916740)) (lf 12819325103) (lf 1941731) (lf 3309929)) (node (node (lf 55528894308389) (lf 124807187382286) (lf 55528894308389) (lf 55528894308389)) (lf 14027399365) (lf 958515) (lf 94566926155820))) (node (node (node (lf 1155205) (lf 12080382004) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 1022435875822960708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16577667287) (lf 17047716080)) (node (node (lf 927820697673220230) (lf 8486484153190006341676) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308695) (lf 846777896021721124) (lf 12819308695) (lf 12819308695)) (lf 107598678076771388835266596) (lf 3473729)) (node (node (lf 5972893717) (lf 117655797940308) (lf 5972893717) (lf 5972893717)) (lf 13624729795) (lf 7315693613) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 1022431474555158548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893197963) (lf 2056403) (lf 963869285229969460))) (node (node (node (lf 598041) (lf 14362001492) (lf 598041) (lf 598041)) (node (lf 8781505959233624260750) (lf 855787292689154060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103972048106303450790821912) (lf 3195149)) (node (node (lf 10805715087) (lf 8855401021365870575662) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 972891881338503248) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 135805324288167) (lf 3244369)) (node (node (lf 6107389979) (lf 1080983764853325914) (lf 6107389979) (lf 6107389979)) (lf 1026930679425286276) (lf 7584211023) (lf 3473791)) (node (node (lf 11342766245) (lf 1022424877887946778) (lf 11342766245) (lf 11342766245)) (lf 114912858300615) (lf 16980549861) (lf 1080976069681348684))) (node (node (node (lf 1646761) (lf 138553095848026) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 8560117993903508357140) (lf 3959857203) (lf 3959857203)) (lf 14698504347) (lf 3178789)) (node (node (lf 12013707411) (lf 8486484157588052852788) (lf 12013707411) (lf 12013707411)) (lf 9224218816401005428890) (lf 132506789404901) (lf 3539291)) (node (node (lf 270353) (lf 1022418279878557708) (lf 270353) (lf 270353)) (lf 8486466157489704943750) (lf 1974385) (lf 15301910628)) (node (node (lf 11611234443) (lf 1022408385884373028) (lf 11611234443) (lf 11611234443)) (lf 101553901283135817486237712) (lf 13872496543863466164312) (lf 1026940570734198874)))) (node (node (node (node (lf 1204363) (lf 138547391594616) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 124807187726392) (lf 130304007577741) (lf 130304007577741)) (lf 48933972369477) (lf 2072765)) (node (node (lf 112711552835723) (lf 783720901215895596) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 7969786161343779700768) (lf 103915996881045) (lf 103915996881045)) (lf 193520556769312) (lf 3522869)) (node (node (lf 10256777027746147745798) (lf 112158239785036) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139650796044462) (lf 1958091) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 1022435872199081998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15638077641) (lf 811059) (lf 1035922481221517356))) (node (node (node (lf 122887) (lf 125356808634426) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 1044959922616074328) (lf 105015240155303) (lf 105015240155303)) (lf 135804250415255) (lf 2064624)) (node (node (lf 1187857) (lf 1144008871808598060) (lf 1187857) (lf 1187857)) (node (lf 16577405079) (lf 8560118009296671146032) (lf 16577405079) (lf 16577405079)) (lf 128108474179749) (lf 3178821)) (node (node (lf 10268893333) (lf 981902372954128470) (lf 10268893333) (lf 10268893333)) (lf 1613893) (lf 16175177957) (lf 3219847)) (node (node (lf 15503581351) (lf 1022413882503069718) (lf 15503581351) (lf 15503581351)) (lf 44535388872717) (lf 9224480056518695862450) (lf 1035926879268028468))) (node (node (node (lf 1253511) (lf 16107044948) (lf 1253511) (lf 1253511)) (node (lf 7583703087) (lf 8559982882616152113166) (lf 7583703087) (lf 7583703087)) (lf 14564376728) (lf 3260687)) (node (node (lf 11879456909) (lf 1026916379263762478) (lf 11879456909) (lf 11879456909)) (lf 34638576115739) (lf 9076870067985174806694) (lf 3490133)) (node (node (lf 119857170497674) (lf 1080990361923141728) (lf 119857170497674) (lf 119857170497674)) (lf 98530627489893313900199942) (lf 8523735119) (lf 11543830572)) (node (node (lf 11879653541) (lf 1044959918455324698) (lf 11879653541) (lf 11879653541)) (lf 16040730831) (lf 8523817079) (lf 1035941172919189582))) (node (node (node (lf 1812062219) (lf 983136) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 7969876226739257507860) (lf 12148170899) (lf 12148170899)) (lf 1786060) (lf 3309861)) (node (node (lf 14161207443) (lf 1080962874132398132) (lf 14161207443) (lf 14161207443)) (lf 139100906021037) (lf 1049465172316979368) (lf 3440993)) (node (node (lf 10805772432) (lf 1022425976460066828) (lf 10805772432) (lf 10805772432)) (lf 5973286983) (lf 13577312605488510795824) (lf 16107233392)) (node (node (lf 12550758563) (lf 1022435873675477028) (lf 12550758563) (lf 12550758563)) (lf 132505178579145) (lf 1024123) (lf 1135026961791287386)))) (node (node (node (node (lf 1597587) (lf 11543511084) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 124807858847814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544308436063486623812) (lf 1720444884832141374)) (node (node (lf 918828891447050372) (lf 837764095133827116) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 8560118000500578123808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876195) (lf 3440955)) (node (node (lf 963853893275631750) (lf 1035940071327137868) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825606689) (lf 1663147) (lf 3482023)) (node (node (lf 125906229436579) (lf 1022405086275698708) (lf 125906229436579) (lf 125906229436579)) (lf 5302231115) (lf 2056437) (lf 1144008872278605868))) (node (node (node (lf 1171591) (lf 13690994764) (lf 1171591) (lf 1171591)) (node (lf 96218744414351) (lf 6493974566855176880140) (lf 96218744414351) (lf 96218744414351)) (lf 14430036119) (lf 3547567)) (node (node (lf 5435957263) (lf 810743596881182766) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287270054) (lf 936852088397889584) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8707908163813707907236) (lf 3162439)) (node (node (lf 10805780629) (lf 1135024762163822678) (lf 10805780629) (lf 10805780629)) (lf 97926090784102505085681668) (lf 16980484325) (lf 3441021)) (node (node (lf 3288670247) (lf 1022435872735952918) (lf 3288670247) (lf 3288670247)) (lf 14027432133) (lf 8121131093) (lf 1144013270325116980))) (node (node (node (lf 1253509) (lf 125358687682646) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 846761402273316884) (lf 132503030833321) (lf 132503030833321)) (lf 1794139) (lf 3326229)) (node (node (lf 14027202705) (lf 837768493180338228) (lf 14027202705) (lf 14027202705)) (lf 11585104749883086422042) (lf 57731273498665) (lf 3277145)) (node (node (lf 981886983751221386) (lf 1035953266674679908) (lf 981886983751221386) (lf 981886983751221386)) (lf 118211393167559) (lf 16175194319) (lf 12483338298)) (node (node (lf 15637815465) (lf 1022418281220735008) (lf 15637815465) (lf 15637815465)) (lf 13893165199) (lf 8523800663) (lf 125353251864660))) (node (node (node (lf 13624254603) (lf 15301804132) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 6493974574551758274586) (lf 12550824099) (lf 12550824099)) (lf 2064588) (lf 3309863)) (node (node (lf 1220629) (lf 1026922976333430842) (lf 1220629) (lf 1220629)) (lf 138551150198964) (lf 893003) (lf 3539297)) (node (node (lf 10805772432) (lf 1022398488803180558) (lf 10805772432) (lf 10805772432)) (lf 7047028805) (lf 16175194289) (lf 16912539772)) (node (node (lf 26941055082509) (lf 1022424878693253158) (lf 26941055082509) (lf 26941055082509)) (lf 1080978823360118928) (lf 2072827) (lf 131948912312327))))) (node (node (node (node (node (lf 286739) (lf 1080989263820882020) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 124807187660848) (lf 97318390292621) (lf 97318390292621)) (lf 6107603027) (lf 1711436586065756268)) (node (node (lf 13624369291) (lf 16107110512) (lf 13624369291) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 972880883940524058) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 139652608213198) (lf 3457325)) (node (node (lf 810731505810817156) (lf 8412697184591615311930) (lf 810731505810817156) (lf 810731505810817156)) (lf 8523341883) (lf 614443) (lf 3506533)) (node (node (lf 11476983971) (lf 1022408384407977998) (lf 11476983971) (lf 11476983971)) (lf 14027399367) (lf 16174948529) (lf 837764097616855084))) (node (node (node (lf 172037) (lf 102266661453876) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1022424880303865918) (lf 1433647) (lf 1433647)) (lf 12618104419557713788950) (lf 17114718399)) (node (node (lf 9961593105863934074886) (lf 8855401020266358947884) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416606375) (lf 7674737335355692335136) (lf 12416606375) (lf 12416606375)) (lf 57731139018789) (lf 3375425)) (node (node (lf 5972893719) (lf 1035941172046774350) (lf 5972893719) (lf 5972893719)) (lf 4765294659) (lf 7584194605) (lf 3375481)) (node (node (lf 8412526037914533249156) (lf 124807187431444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14698520779) (lf 2023635) (lf 918833288956182580))) (node (node (node (lf 335889) (lf 131955220676686) (lf 335889) (lf 335889)) (node (lf 8781442908838841073806) (lf 7231952416195958210572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 66526963769429) (lf 3260681)) (node (node (lf 5436088337) (lf 963865983540953134) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 972881985733853246) (lf 1515577) (lf 1515577)) (lf 108203214782563847118798886) (lf 3440973)) (node (node (lf 14564139161) (lf 8855473100950141190230) (lf 14564139161) (lf 14564139161)) (lf 125907840344261) (lf 15906480301) (lf 3383707)) (node (node (lf 7046766629) (lf 1022418280818081818) (lf 7046766629) (lf 7046766629)) (lf 8707800064226900869260) (lf 7852564565) (lf 1135009369605242938))) (node (node (node (lf 1646737) (lf 126458467762266) (lf 1646737) (lf 1646737)) (node (lf 1080961229026295952) (lf 846773496901402644) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1794251) (lf 3293463)) (node (node (lf 1812127763) (lf 8043744285419708792884) (lf 1812127763) (lf 1812127763)) (lf 9224227824150620029098) (lf 66527500738633) (lf 3440987)) (node (node (lf 156132798840852) (lf 1022407284762116108) (lf 156132798840852) (lf 156132798840852)) (lf 7896134315035445444742) (lf 17114718415) (lf 14630838362)) (node (node (lf 11745468587) (lf 1022431475360464928) (lf 11745468587) (lf 11745468587)) (lf 62128917192783) (lf 2023655) (lf 1135024762768031830)))) (node (node (node (node (lf 1597573) (lf 126452763656294) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1022431476434206768) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 2072821)) (node (node (lf 5167521805) (lf 7895990184446622285868) (lf 5167521805) (lf 5167521805)) (node (lf 101716973625493) (lf 8560262112390119358490) (lf 101716973625493) (lf 101716973625493)) (lf 17047404750) (lf 3375413)) (node (node (lf 98966248267908) (lf 1080966172667281466) (lf 98966248267908) (lf 98966248267908)) (lf 17114325179) (lf 1941707) (lf 3342697)) (node (node (lf 55528894341157) (lf 1022424877082640398) (lf 55528894341157) (lf 55528894341157)) (lf 14564270277) (lf 974947) (lf 981879285692973100))) (node (node (node (lf 1220741) (lf 131953475846196) (lf 1220741) (lf 1220741)) (node (lf 97318524510375) (lf 1044959921273897028) (lf 97318524510375) (lf 97318524510375)) (lf 14564384919) (lf 2081020)) (node (node (lf 7600842263877932630150) (lf 8855419034664868462636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454265) (lf 846773498109362214) (lf 16577454265) (lf 16577454265)) (lf 130307766132901) (lf 3506497)) (node (node (lf 3825475609) (lf 1035953265466703956) (lf 3825475609) (lf 3825475609)) (lf 14161600707) (lf 8389501005) (lf 3473785)) (node (node (lf 10847144904496058220550) (lf 1022435872601735188) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14698504387) (lf 1859795) (lf 981883683739484212))) (node (node (node (lf 598057) (lf 14630469716) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 936852085981970444) (lf 1450033) (lf 1450033)) (lf 103972048137830297584074776) (lf 3244301)) (node (node (lf 11879456911) (lf 963865985822670894) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 8560262132181328658494) (lf 12416622745) (lf 12416622745)) (lf 128108608413863) (lf 3342673)) (node (node (lf 120409073868947) (lf 1035953265466703968) (lf 120409073868947) (lf 120409073868947)) (lf 1026932878448541828) (lf 7584210991) (lf 3539327)) (node (node (lf 11879653543) (lf 1022425977399590938) (lf 11879653543) (lf 11879653543)) (lf 14027448519) (lf 16980549813) (lf 112159112495180))) (node (node (node (lf 7379454317793767374980) (lf 15301640288) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482931) (lf 855787293226024980) (lf 1482931) (lf 1482931)) (lf 14698569883) (lf 3195173)) (node (node (lf 14161191059) (lf 8855419039062914973748) (lf 14161191059) (lf 14161191059)) (lf 9224227823600260169882) (lf 1080992019110461640) (lf 3318163)) (node (node (lf 6509830161) (lf 124807187365900) (lf 6509830161) (lf 6509830161)) (lf 1646665) (lf 62129454063665) (lf 15301927012)) (node (node (lf 11745452195) (lf 1022413883442593828) (lf 11745452195) (lf 11745452195)) (lf 101553901350691461298454544) (lf 13872496543863466164280) (lf 1035947769988956250)))) (node (node (node (node (lf 1335435) (lf 139646903238776) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1022424879901212728) (lf 103915460010125) (lf 103915460010125)) (lf 48933972369429) (lf 2089087)) (node (node (lf 774698310208405636) (lf 8043591158634331406380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 846777895753285664) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401054597152) (lf 3277113)) (node (node (lf 1252047977019793414) (lf 963882476886474828) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 4228325425) (lf 1958059) (lf 3408241)) (node (node (lf 88255274414894044227608580) (lf 1044959917650018318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 15638143177) (lf 679987) (lf 1080958477495304236))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 846758103201513484) (lf 97318524477583) (lf 97318524477583)) (lf 14430134471) (lf 3416479)) (node (node (lf 1140973581) (lf 8855464070661142249516) (lf 1140973581) (lf 1140973581)) (node (lf 12819161239) (lf 855787295105073200) (lf 12819161239) (lf 12819161239)) (lf 134705543946405) (lf 3195205)) (node (node (lf 10805780631) (lf 1026938369496318038) (lf 10805780631) (lf 10805780631)) (lf 55531042021443) (lf 16980517101) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 124807187447830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12249124496039062568972) (lf 2007157) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 983124) (lf 1384583) (lf 1384583)) (node (lf 7583703085) (lf 6789122473134578204686) (lf 7583703085) (lf 7583703085)) (lf 119311374549144) (lf 3178773)) (node (node (lf 14026940557) (lf 1080959575597514798) (lf 14026940557) (lf 14026940557)) (lf 11585104751532957909034) (lf 1908841) (lf 3539285)) (node (node (lf 119859250946194) (lf 1135033558256894048) (lf 119859250946194) (lf 119859250946194)) (lf 98531217785703672605851654) (lf 8523735087) (lf 11678031918)) (node (node (lf 12416524453) (lf 1022407286104293408) (lf 12416524453) (lf 12416524453)) (lf 14027448463) (lf 8121147495) (lf 1080977169192976462))) (node (node (node (lf 9597722763) (lf 16912449632) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 8560262109091584475156) (lf 1532083) (lf 1532083)) (lf 2064602) (lf 3162407)) (node (node (lf 12013756563) (lf 1135006070466150452) (lf 12013756563) (lf 12013756563)) (lf 139100905971885) (lf 1080992019110232232) (lf 3473761)) (node (node (lf 1319064) (lf 1022431474018287628) (lf 1319064) (lf 1319064)) (lf 7047028807) (lf 13577312604388730732592) (lf 1089656)) (node (node (lf 12550758539) (lf 1044959919126413348) (lf 12550758539) (lf 12550758539)) (lf 132505178579089) (lf 1040507) (lf 125351037239303)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 124808529936464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12544308436063486623764) (lf 1720444884832075838)) (node (node (lf 918828891648401540) (lf 918828888426643500) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 855787294031331360) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892579) (lf 3473723)) (node (node (lf 1253401) (lf 1080976068271931468) (lf 1253401) (lf 1253401)) (lf 175926021652528) (lf 9224444023323630321834) (lf 3359091)) (node (node (lf 99517413531813) (lf 1022407285298987028) (lf 99517413531813) (lf 99517413531813)) (lf 6107537483) (lf 2007267) (lf 1080959577006932014))) (node (node (node (lf 1237127) (lf 138552156323916) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 846764700271378444) (lf 105015105904783) (lf 105015105904783)) (lf 9076770979996205891734) (lf 3383707)) (node (node (lf 2214731789) (lf 837765193840148526) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287270038) (lf 972880885416919088) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 9003074083391570215076) (lf 3211591)) (node (node (lf 12416393365) (lf 1144031961552781398) (lf 12416393365) (lf 12416393365)) (lf 97926681079912863791333380) (lf 15906676941) (lf 3473789)) (node (node (lf 3825541159) (lf 1022405086678351898) (lf 3825541159) (lf 3825541159)) (lf 14027432077) (lf 8121131061) (lf 102263507550266))) (node (node (node (lf 1384581) (lf 14362280022) (lf 1384581) (lf 1384581)) (node (lf 132503030833297) (lf 6493974571253223391252) (lf 132503030833297) (lf 132503030833297)) (lf 1558312547387064394) (lf 3162391)) (node (node (lf 7674638256168252850316) (lf 918833286473154612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105016045559979) (lf 66528037642343) (lf 3293529)) (node (node (lf 2214813717) (lf 1022395190134030348) (lf 2214813717) (lf 2214813717)) (lf 118211393151171) (lf 16175194287) (lf 12483354682)) (node (node (lf 15637881001) (lf 124807187529760) (lf 15637881001) (lf 15637881001)) (lf 8781587041621250719886) (lf 7986798679) (lf 126452763508820))) (node (node (node (lf 10403045515) (lf 138553766936676) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 846764701210902554) (lf 1482805) (lf 1482805)) (lf 14698602703) (lf 3326247)) (node (node (lf 5704458261) (lf 102262635135034) (lf 5704458261) (lf 5704458261)) (lf 138551150198956) (lf 909411) (lf 3375461)) (node (node (lf 2617548835) (lf 1022399588314824718) (lf 2617548835) (lf 2617548835)) (lf 5973352521) (lf 16175177905) (lf 17046741118)) (node (node (lf 11068532859376786292772) (lf 1022425978204897318) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1080978823360086160) (lf 2089211) (lf 131950455947360))))) (node (node (node (node (node (lf 1138821) (lf 125353252028516) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 138001327194160) (lf 95119232770189) (lf 95119232770189)) (lf 6107619411) (lf 1711436586065756268)) (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 1044938477978583066) (lf 101716973740197) (lf 101716973740197)) (lf 14631485646) (lf 3506477)) (node (node (lf 83572884127876) (lf 8486484160886587736122) (lf 83572884127876) (lf 83572884127876)) (lf 8523341871) (lf 109412288176133264657432618) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 1022413881966198798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564270279) (lf 8892402629997261095088) (lf 918828890909671468))) (node (node (node (lf 303109) (lf 113261777895476) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 1022425980218163268) (lf 26941189316623) (lf 26941189316623)) (lf 14564384979) (lf 2089151)) (node (node (lf 113811198697611) (lf 963864886311043116) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416606359) (lf 846773497975144484) (lf 12416606359) (lf 12416606359)) (lf 107598678076773038304280644) (lf 3408193)) (node (node (lf 2214797333) (lf 1026938369496236116) (lf 2214797333) (lf 2214797333)) (lf 13356277955) (lf 8389501029) (lf 3408249)) (node (node (lf 1368103) (lf 1022424877485293588) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 2023603) (lf 927840488210939956))) (node (node (node (lf 598033) (lf 13825409102) (lf 598033) (lf 598033)) (node (lf 8781505959783715651726) (lf 7674674273965792755724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 66526963769417) (lf 3293449)) (node (node (lf 5436219409) (lf 95665565368366) (lf 5436219409) (lf 5436219409)) (node (lf 8120639541) (lf 1044939579771912254) (lf 8120639541) (lf 8120639541)) (lf 131407277777095) (lf 3490125)) (node (node (lf 7969822190145161576596) (lf 1035945570093285462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 918844288368394372) (lf 7584211047) (lf 3408255)) (node (node (lf 7046832169) (lf 124807187480602) (lf 7046832169) (lf 7046832169)) (lf 1695823) (lf 7852564533) (lf 963882479369502796))) (node (node (node (lf 1384601) (lf 131956025983066) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 846777894947979284) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1794203) (lf 3326231)) (node (node (lf 10134659219) (lf 963869282746941492) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029082) (lf 108807751456828358694338600) (lf 3473755)) (node (node (lf 1318945) (lf 1022408384273760268) (lf 1318945) (lf 1318945)) (lf 8486430125394151096454) (lf 17114718383) (lf 1089632)) (node (node (lf 11611234467) (lf 1022435873407041568) (lf 11611234467) (lf 11611234467)) (lf 62128917192781) (lf 2023639) (lf 119855693693018)))) (node (node (node (node (lf 1138823) (lf 1135033558861054054) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 1022435874480783408) (lf 130304007577765) (lf 130304007577765)) (lf 14698569875) (lf 16980549821)) (node (node (lf 5167751181) (lf 8043564137036567134252) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025317) (lf 6789140497428692369440) (lf 134702591025317) (lf 134702591025317)) (lf 53332287299617) (lf 3391797)) (node (node (lf 1237015) (lf 1144016568389992506) (lf 1237015) (lf 1237015)) (lf 140200551866543) (lf 1941675) (lf 3359083)) (node (node (lf 88253503491431971867082756) (lf 1022425976594284558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15638012101) (lf 974931) (lf 981879285827190828))) (node (node (node (lf 1351813) (lf 12482936890) (lf 1351813) (lf 1351813)) (node (lf 105015240155307) (lf 1022435876628267088) (lf 105015240155307) (lf 105015240155307)) (lf 135804250415303) (lf 17047716080)) (node (node (lf 927837190414786694) (lf 1035922479141093420) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416508055) (lf 972880884745830438) (lf 12416508055) (lf 12416508055)) (lf 134705812644037) (lf 3522881)) (node (node (lf 5972959257) (lf 125352379449428) (lf 5972959257) (lf 5972959257)) (lf 14161633475) (lf 8389500973) (lf 3506553)) (node (node (lf 10847144907794660253702) (lf 1044959918052671508) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14698504331) (lf 1859763) (lf 98964972765236))) (node (node (node (lf 79791760605869320014184452) (lf 786516) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719405) (lf 972880883000999948) (lf 3288719405) (lf 3288719405)) (lf 14564376776) (lf 3162383)) (node (node (lf 14026940559) (lf 981880382721572910) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 8560262135479863541828) (lf 101716906541208) (lf 101716906541208)) (lf 9076870068535266394310) (lf 3391829)) (node (node (lf 120409073868939) (lf 1080989262411497568) (lf 120409073868939) (lf 120409073868939)) (lf 1630279) (lf 8523735143) (lf 8926265351)) (node (node (lf 12416524455) (lf 1022431474957811738) (lf 12416524455) (lf 12416524455)) (lf 131405666967751) (lf 16443547829) (lf 1135019265209892940))) (node (node (node (lf 1006739467) (lf 15435874400) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 972880883537870868) (lf 12550840499) (lf 12550840499)) (lf 14698504347) (lf 3227941)) (node (node (lf 10403111059) (lf 1026919677798645812) (lf 10403111059) (lf 10403111059)) (lf 103916399665325) (lf 1080992019110461608) (lf 3375457)) (node (node (lf 794657) (lf 138001326899212) (lf 794657) (lf 794657)) (lf 4899528773) (lf 13577312605488510992464) (lf 15436128358)) (node (node (lf 12550791339) (lf 124807187562532) (lf 12550791339) (lf 12550791339)) (lf 101553901350691461164236816) (lf 13872496543863466033208) (lf 1080983766262743130)))) (node (node (node (node (lf 1597579) (lf 102266124582956) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 124807321976894) (lf 130303739076749) (lf 130303739076749)) (lf 46734814781461) (lf 1720444884832141422)) (node (node (lf 918813498284261508) (lf 810742497369554988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 7231952427191074488352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 827491) (lf 3359035)) (node (node (lf 10268893331) (lf 963882478497087564) (lf 10268893331) (lf 10268893331)) (lf 4228325409) (lf 1859787) (lf 3441009)) (node (node (lf 99517413499043) (lf 1022399588717477908) (lf 99517413499043) (lf 99517413499043)) (lf 8560262142083443769540) (lf 111830139851395718072385586) (lf 94566926450732))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 7969660049559096819724) (lf 105015240155279) (lf 105015240155279)) (lf 14430134423) (lf 3449251)) (node (node (lf 2214731791) (lf 8855473077860397006892) (lf 2214731791) (lf 2214731791)) (node (lf 16577257623) (lf 882808892869345328) (lf 16577257623) (lf 16577257623)) (lf 9003074085041039229124) (lf 3260741)) (node (node (lf 12416393367) (lf 1035945568885276758) (lf 12416393367) (lf 12416393367)) (lf 55531042054213) (lf 16175177933) (lf 3391869)) (node (node (lf 1384489) (lf 1022424877619511318) (lf 1384489) (lf 1384489)) (lf 114912724082829) (lf 8389599349) (lf 98964972961844))) (node (node (node (lf 1646727) (lf 16912449620) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 846773496498749454) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311374549144) (lf 3195157)) (node (node (lf 11879587985) (lf 1135002771931267118) (lf 11879587985) (lf 11879587985)) (lf 11585104751532957909018) (lf 62129454243941) (lf 3424599)) (node (node (lf 119859250946186) (lf 1144040757645852768) (lf 119859250946186) (lf 119859250946186)) (lf 98531217821732469624815622) (lf 16175194343) (lf 11678048302)) (node (node (lf 15637749925) (lf 1022408385615937568) (lf 15637749925) (lf 15637749925)) (lf 13893198023) (lf 8121147479) (lf 1080977169327194190))) (node (node (node (lf 10403029131) (lf 17046683744) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 846773497035620374) (lf 1466531) (lf 1466531)) (lf 16913219788) (lf 3227943)) (node (node (lf 14161240211) (lf 1144013269855109172) (lf 14161240211) (lf 14161240211)) (lf 103916332548268) (lf 1080992018976014504) (lf 3490145)) (node (node (lf 1319056) (lf 1022435872064864268) (lf 1319056) (lf 1319056)) (lf 5436416069) (lf 16175194345) (lf 1106040)) (node (node (lf 6862972516324592599178) (lf 1022413883576811558) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1080978823360118984) (lf 1007707) (lf 126450683084807)))) (node (node (node (node (lf 7158066364012550996100) (lf 98967723868206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 118759873077336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1761367) (lf 2089207)) (node (node (lf 1171471) (lf 963864884029325356) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 936852087324147744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859779) (lf 3506491)) (node (node (lf 1677910037) (lf 1144026463994642508) (lf 1677910037) (lf 1677910037)) (lf 175926021652512) (lf 1941613) (lf 3391859)) (node (node (lf 125906229502117) (lf 1022408384810631188) (lf 125906229502117) (lf 125906229502117)) (lf 6107553867) (lf 2007251) (lf 95666438078510))) (node (node (node (lf 1368199) (lf 13825212494) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 6789140486433576091660) (lf 105015105872015) (lf 105015105872015)) (lf 53332287348821) (lf 3178761)) (node (node (lf 3288473613) (lf 837765194645454894) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675349635222) (lf 1044938479454978096) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1892455) (lf 3260743)) (node (node (lf 14563877013) (lf 8486529212276024311894) (lf 14563877013) (lf 14563877013)) (lf 97926681115941660810297348) (lf 15906676909) (lf 3506557)) (node (node (lf 7046766631) (lf 1022407285701640218) (lf 7046766631) (lf 7046766631)) (lf 130306155323533) (lf 8389566565) (lf 1026922978548154426))) (node (node (node (lf 1646725) (lf 138552827412566) (lf 1646725) (lf 1646725)) (node (lf 797232803100295312) (lf 846764700808249364) (lf 797232803100295312) (lf 797232803100295312)) (lf 1558312547387064346) (lf 3211543)) (node (node (lf 1204243) (lf 918833288083767348) (lf 1204243) (lf 1204243)) (lf 105016045559963) (lf 62129454243913) (lf 3342681)) (node (node (lf 2214813709) (lf 1022398488668962828) (lf 2214813709) (lf 2214813709)) (lf 127007486173379) (lf 17114718439) (lf 13825531982)) (node (node (lf 3154485291) (lf 138001327063072) (lf 3154485291) (lf 3154485291)) (lf 1712209) (lf 17114783975) (lf 131950321729620))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 846773497304055834) (lf 31339638579237) (lf 31339638579237)) (lf 17114554583) (lf 3375405)) (node (node (lf 5704687637) (lf 8043744288718243676218) (lf 5704687637) (lf 5704687637)) (lf 138551150149804) (lf 909387) (lf 3391845)) (node (node (lf 11208532131) (lf 1022401787338113038) (lf 11208532131) (lf 11208532131)) (lf 7047094345) (lf 16175145169) (lf 17046757502)) (node (node (lf 11068532859376786292748) (lf 1022431475763118118) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1080978823225868432) (lf 2056411) (lf 139646903238752))))))
set_option maxRecDepth 524288 in
private def p19626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad2324c7310ce9165e38e8596809f192402746478c8e013a320c641009d18fe31f804e85ab17e416a42d78bf20b5a16dc5f905b5182e2f9860a88bb17dc22e445f8bee117a230c5f708c112a624b84a88957125c25542018a6208025cbc03b172d2d8e01d8b62952f127454b4b6b83ca2daa04ac0d301292d0624d8b40966707a459945db8aa6176a58cc60116310f5e02083d6960300b45804b05805a2c12584c0d516112bce0ee8af2836b00fc0da436980820da21b5c04106d50d9e020836686cb01041b241a3805e068a176c60105d9026e015809a812f00ac04b41878942061a198c49f0661042e016810a820f00b408340ad807602b2058c03b0161134e24e84d28c6f00b431b411b807a046a057c03b015d02a601d80a8815700ec05540998056026204ec02b013904260168108821b00b408644b9893612e2268c49d09a1133e24e84ce834300bc0d041a5805e06921a4c03106910d1e0188346869b00c41a6434b80620d2a172c60105c90b9e30082e685d3180417442eb8c020baa25dc49b097512f624d84bc971b14e45c64b3f807e2cfa54cc0c3018e2a62040c0a900fe020428e4b9f88ce0552196c369093e0cb42d94b998b6603e45cc4b9d8a3207d40f985b31737102c206801e9733146428b8087165d2e5e04080aa845b08bc11682ba972b00ec01f8244972714ac0c681fc9723050c0bd4b65801e00440a9474382de21d239bcb650e6d1a5e2f987428c7b18f434b4b1f8b7e149c303c5f30c0d29ee5c78a5a8d0b1c6c342439f873e2b5a52ec161137928ee53d8a5d02c228ea304c5f30c112b860f18ae08e87181c58f8742971f28e451e816114f928e60ae816314712e2e0c68b8a850709ac1414b8d805600bc12c81e504392e2e2e384970a56093c0ef84a903fa1c043958682971315740f7830b04952a6e02c805d04bd2a5e2ab84d0951f00bc0188a8f1536129454b46a595de1a925c3c27505751c0e38d8702970b17f430082370625190e3918643009d2e0e1f68b7196e2013a5b9c04f16e6063a5c0c7010e561cea119c23303691976398865c96fb05045be471f8e721c7c2cb46578e66195a5bfc0e102251c8601e803f05851b6639587210b2d1a3e39c868e8c9f1cc432746c98bba108c36c84c28c971b24399864a96fb035c0364b7b807a00fc15f4b7981b201b25bbc33308352dd6027819116e719b43204645809e191436d4b718c861c8c365466f8e4619ba569cad306392dbe0a2806c82af17fc300815582ae004c0aa4b6d83c20b625b5c2590c0b157412344fb95ae170427d86048ddf0b0c15d80ef026e046a370c6ef0dc11b5e39586d68d431ac435047098e361c223a1c7430d2e18662fa86190b220b52378c6f109252da6577873496cf2cbc28e4b658e721bc22a7c5d90a9e185a5b1c0cd01552d861a884c296bf13bc5aec1d9059d2d6e21d82c296b30fc41ee4b57849e0c825aac645009d2d4e203842496a31334279463d8c7a19fa5a7c15f03fd1c462a486168a0f1c442834b4787522d1a31ac6350e6d2d360f7851c96971a941904b498e8a1b8230ec5f50c392b7e30081f5029e0baa37bc06500d205ca31cc36302ed114e31c86f6889f180456f4263889e01a4229426184c6018c1304b478ab614725a2c5f50bb2153c30c4b4387422caa5a0c1d1039612e259fc49d094206d2387c63d0e1e141a59ec539161a086c12c81b48dd318e437446e38e721b8a59dc085029a0eb400f4b39874e0e8c00f43fb87f61b8a59bc01b02a52cd62d9832f810a0cbc07b801e96670bcc2a1821a966309542b84b2f893e128400f45db8bb6185a596c7370e721c52595c54516152ca62fa8618964f2c7c3a1422b83c608aa36cc7090e361b62592c4030845185e2fa8616964705141674b218dc22c7e3a287348d131c6c34446458e261912150c2790b6603cc15e417f805e072c0bf81a4852f0a5c2d082a0963b035c0bd40958056084404a4b1b81da03ac2d94b1984de0b9258bc26d05790416016826d04f204120bbc5e502ed109e213842b0b652a961b9837d15492c56016813d00d92c4e0bf81a30342173c14d432b80820cac1d08364962300fc0f281e703692c3e585851d0bfe056a586c1cd0396086a1ebc3d706560d92585c60103d21472584c02b042e0efc04c4b07807e073c0364b0581d20412581c15102a60b8c237c46f0a392c06074813d02092bfe1d2851c886b10e421a85b295fb0e141e683fc95f715fc1ff4af980820e240364af7893a17f42ef85b295eb2bc404b854504352bce1c9857f09e92bc601580948cdb1ccc33646c5828205e235dc7310d7508060c682008c6f039c085420186721714047849709561c0431b86830d8a080428283b495df1d1434b46ef8e8a1bba1fdc6350e8d0fde1fb806507f50806298820095bb125c2e3852b15b92bb6137829e896f126c25b4aeb8bce16ca531c0ff14c51abe3a683210c7718ec3574ae984ea16ca573c343003d2b96300827505c92b8e3a386998e721a62100c08f04012b8613582d495bf09d40f782e495bb06342554adb871e13d227cc5f50dc21b8c31e86350e6a1d1c30284f90c2d2b662de82c70bdd2b5e2fb840508b92b561278555060e0c7430c8ad38d4a2b463a2874282ef12742b181b309a505d60ba806102ed13be030806704cd13b6276806b09dd) (ReplayFast.packedGroup 6 0x189c1d0862d0bf61474117832d00ca0e0c12f820507890cb6313862d18220cb203fc3a107e2156c0ee807f07ba0e2460583f10742156c03f83dd06c61c1a4ffc13d05160b3a4fac073014527ae33081108e0f189c60b407f8ab60f6c03f82a90bca134a03fc627068a0fc429b83a10ab601fa1a2c49d093616b42d1834503ba13cc1c48c1a868b0d141f885370ab615ac2c3849b093e0e8460487071831267e1be8a308e0f0f1c1d082a918120f6c61084a10936076460680d307420f6c31380410552301c1d883c70c5a3094383806d023a267c4f589ff1406261401381c506fa00cc611499f83b20e841ed86270c5a309406980410782301c036811d0942126c60683b1078e00dc4cf8995145a28c44fa80bb00520de40dc8b70933f00dc1d08c0703b2010406986270c5a30940368381037e267a612c35b1829267e313862d05520ec41e3811d027a05041e08613133e009450e8c2396e202ec06289809843076424d84a1076228bc5008a33037e0dfc4c980bb07d61b2c33b8c1d181a27cc60fc17d0359307624d849f18330f141c1834a9813076428c85af07420f7406682371812189c60e4345868a30642d685a3183530761898bad05d60bcc3164c1b8c4e0aac21e8c1698330fc41d0855b068a0f7431384bf0a6e1ad42c3807f80fe2e162fd862c847b055407c407f83ba189c01d8c070a3a01fc11e80a90626019403082ad05460b7417184f3059e173c5ed85b308c6122235ac0cd046e2e1404046738ce6191a274c6b509d1305e3168c1588e21222609c06300c20b3a608c60d0c590d1625f853707e2156c1a2858703ba0e24605cc0b09e5303e2e086069817126c313862d0b960cb62fd82ad054610d41964345897e0fc429b83a1068a019406983c50546189c1ae83270c5a18342fd8c0a868b189c1a2473180ea02a21aec3830e610d1631685fb03b2160402083f10a6e0e84603855b05460d7416685cd00da0e0c1e28613068a1474117820504bd0d1629b83f10742301c020806d07060f141a284a10a32303414f8107002603a457882eb04b20c4a0c7c17d031d303610681a286bb0a8c156862d0bf612fc0ec83f1059e01a409e8141065a0d743068613181a0d2c6078434933f267c4bd89a7135600dc05d802916e1303e4d28a19144228744ee8419091e213a606c49b0869302e6058434865b17ec020860d0659302e24d834a981308dc066825e980f00c401583c4980b180413a8aea980704fc0864bf384ea2fca600c0d101392ffe2b0851c97fb155459446818d021a9a5fdc0ff05092fe63098bf784ea0c341734bf580c209925f9c30b03de0bb25f8c5d30c35104607b8411002e054a5f7cb9d05c9192e32580908b8f06342e384a897db17043044beb84ee06d25f4c1e5048d2f9e2e785b297cb079428e4be3880a117a5f0c33909552f7e0cf829e97bb09bc5ce8b189743173c5d04bdb973a0baa5ecc5cf096d2f5e03a801e97ab170c3034bd3833e12e22cbc5970e692f46035806708b12f3e28d821e979b018c033817296cf135425c414f829e05341718b66966b18943108b3516152f2e137829a9793067c29f84bc964317042968b210ddd2f1e2b4851c978b100c20d4bc383d20b925e0c26f0b652efe2e0843f0c121cdc2494b7196e20faa5dec1e9163113fe03c8af089f3101427c44fb8a5e181a27cc5c109f613e422e874709fd2eee221849289ff13fc30b4bb98e06129a5dbc4d5069e133a5dac6e908bd2ece369873e89e314b41f084f10e7d2bd62dc840708822bd2351c33b0d46013a38cc7190bd61afe35f8724868b14f41a284b697630b1414c4baf8a762df257ac33915e92eb603e80a8975718d43934ba9828a11625d3c5b909b217b25d2c1dd09e91bc627d86f0974707bc17240b180fa02c23a2c5290e892bd657a86ee9743067c14c44fb8dc618d427d4b7f8226197431f4b7d8b9612da5b6c07d16c52d8603e80aa8dc31b842494b3d8da61c12296c52d0c0d2c4e06780ae89e3114c24841db83b613c257ac41b15c31b443724ad58b7611142f547458672129a39cc4430bd51cce06680ae8e630c9c1b4472b888217aa377c39d15ad020601d80808d93126436445f38e421bba27dc5f309f51ca601f8b3c8e4700bc589471d80562bd238dc5f515a91c662ee8b608e2717e4570470d806a2dfa119c03f04651c1e0ec8b7c8dff17e45b642d98bf20b62253c497094d130e24c84c28323009c0c84193804e064a0c7c027031d0cf6014833c867700a419d433f80520cfa048c0230121044e01a8112822b00d408a4111806a0442080c0250201028601980a0814700cc05140a5806602920d5c037035506b601b81ac835300dc0d4434180520d020cac027032906be01b81ae86ab00e41aa435780720d5a1a9c03906a50d6601c83588c3717d430d44c589321312340c7390d011b3e39c86ce8df31ce437f45978e8a165a35fc7450e0d1ade38986b68cf31c4c33c46718e2619c2329c7130ca51ac638986be8cef1c8c33b46618e461982349c6b10d251b4e37c86d28d8f1be436346698df219a2283c71b0a0d1c2e38d87188e031cac39446918e561a42368c72b0da11ae639587008d471a8c35c46ed8d461c3236fc6a30dbd1b3635186cc8d871a8c36146b58dda1c2a345c6ed0d1519ee376867a8ce71bb433946758e66)) (q (ReplayFast.packedGroup 6 0x87c43f803f05520abc3fb82e5019201d411ec097165e11c411e487f893a254c4f489e513c6275c4ec84c10ada21fa4a9ca1d13f212745118a05143615b4260816f12a51fde288849d094206d41548be88853003c028809687db150c309851908520fb43fb821b12930a3463f47f78a86184c21483ed027a00b4020851903b20b3c146822118f6034c3fb806c9253327408347f78706127424f86310fee0dac24087f48fef0e0c23f87f593ba05bc51185af0a320bac24d87f71432271c4f784a502962522214c0410a32127424f838506d22dd4110821f005e075406d8c83125201b21f6c5430c26144428c849d0942127c1f6836700d610a410f87f5036a0aa460c8be88feb127424f83ed06d632442d185af16b5091660c8244885316b424e849f07da0d9c2ce806b00ca017c02085430c26168c28885170a3216bc2fd8265127e0a7c1068c1d08521fd4055807d14711fd6125830b05562e7c5cc4429846a0abc5cc846708e50fb62a1859d0c2614642d7849b093a128424f83ed161a0aa417284290fea18c42418b9f06d227dc49f8c0d053d1fd62a185190c262c34250849d055206d428883db17d110a630989dc87db0f1c30983ed08521fd251cc9dd13ef28e44d247f58fea277450e8a23134a0dfc0628025024e058c0ae896d13f2271c06981bf184e190c1d886cb07d110a64ee842914210fb61e3861303f20f6c21489f714060fb450889e713d2266c4f289d913ae26040958025018e15b401b8c86942328742478a20940728741bf837d14650fb63fa89f714060fb44f3899b13ca27644eb898102560094063856d190d0fb61f68a1c940727a41f68a3093ef27dc50881bb140527de0e381bf13ed0fb606289a5004a049c32186cb07da288c2b68a048feb00dc3fa8a0288530e1c2144ca7935a123c4d54947828a0e1c22c494593c205744e5493f80d201ac16749318936127449f894709c22512497c92f09ae24c2652c0e90215328e1c58c889943126c24e81dd09e601a41674c7f8936128463f494f929e25342708952929f136426e894e993f2bbc3464c9d8026025a64dc1210225326635b8662937300e401a89b8992f126c24e857f09d924a609b8c94924f126c24e892909b2249a64ac5a30b5a127424f843d079a0d9a649c5871923189c3184c8f85b614142304c8d893612840eb81a495c32b8420e4c8b87aa3062203c40708bd322624d849f069510a624e849f08520da2643c22704ad07460e882ba96f7168c2d78b7a98f700b463d4c85827a04323fdc49b093e0e341a547f789361274485890909ae24323fac49b093a1fd43fb84d70ff52dd606a8b749907051403681d903aa0872640c0d507f131fe0ea81a498fb0bcc4184c7b81d201dc59742d78dd61a8416b46a58d4a0c8263cc5490ba62ca25e9c5cf17a52d461c48b508c8b1914224437386e60c9420c835708961ac436d4c778a7e12da5a8c1d116a131d6193834a98e7034c5784c718bca0af213dc27b03e60b921a1c53d068612f2637c545044131b609f8b0498a716e46294c6b81a6036c1e24c6981ae2e42633c141059d2ec626c8bb08de311143784a9384c62a4a0c8c1c50321319662e856e8e33152c24c84dd0e31318e27085ea95d318045744c6195a2153a35fc26d0bce0af2261c5eb0d7e130a62fc27316360a7a280cb290a020b5220ac6910e021b6414284150bdd31763808716966309540fe4283858e0a0a382c52516611b1e2f4841a876b0ed436387048c171ba439f860a863b1a9418e4c5b8bfa178c6194c5983c20b5262bc5e50b652ec63a587490e061c0425485ed03122ec2626cc4d0e9531561378aed053204f408347158a46182a37cc6f90e29314627084a918a217b2629c4e1094d314637c872697732ee43964c4f8446087c0cb81eb003d31363858570821f043c58b4bd38a7e2f4a5eec60117b92ffe1b4836506562ffa625c0f301e216ca624c07501922bc404b8c190152311e1d085690e193116324863e98871064070810098830f0c1dc851c8cfb09ec0f982ea86b304ec08341ab898206ac1ac86c30cf9192632481a9044a02a261fc023018218fa217c4c9085e0da25fac18b067d1a2e2e784bc822b013402483c906a60454271c6c30ccd137e20c83250675095e323868b04ad064601b802702fa137c0d586490cd618fc271819096eb0ef41ff48a780ce2fd2450c111000a06a244fc8a1088a110c44f48a1914210fc453470d8a8a2f9226fc02709be135c5ba45a78cba1c322b1c0e7020d0efe2f28563036613421dbc50d0a36086a160c3b7077e147215cc2c10b4e0ae261ec12b01c230ee210811298730f440564c37904621c4128881a986b03d42d94c3384da16ca0c1c18303490a560eb801916360a54618c4b1034930be0748106854f0acc15385b2985b12cc1a54c2b87760d1a614c36709d60ff2613c077012d30960418152984719740894c2184f2007a4f5c9eb0ca1306e257834a983301d406480aa8c332b445778618982f16bc2d182be982317e42c685070d3a1d2c30c458d8b1a164c605cb2915c72b8c16a4c0980f2301e06a80969707074c0d2470783aa068a340c0d70d890d161be848f018a2e0a196c681063901fe1a2853707e2156c03f85870d6a0fc42ad83a107ba0fc42ad853700fe161c1a2832d055a0aa454b432d83b2) (ReplayFast.packedGroup 6 0x281c15785e5155a03cc0dc8aa689bf137c55f8cbd837e072455682af1561137e13e80e714ca013402481b701be004c5028a07197a312c2e784df09e532fe0558a56997b039c078859905660a6a65dc04d0092037c00984df80ca0e241c98395071e2ae455d8abd156e106408086590d6e137c65cc3b10766025c52140f381e600646258287186132de20c8347156d32d61368be699670dc41a94cb19892295a657c0750192025a08dc0e702350a8e15682a30b651dfe3bf877d00d932b60ee82ce99570024008806c99532c6c0834287851e0a1c2d94c8780c2019422c4c2d87820d1a351c039064a1a8a57dc39315f501ee0ee84f280f301e403d851c98570e4409c842d08a12e5e1c78c2c81470f240514b83864a13041aa4b7581922bc2325c02b01a201b21f5c37701760ecc037864b07d52c361b7832506a60cec33a86bc94630c0c3894a038b6e181a30cc30503c2186211cc329069908c611882390a3927e61b680650d66137c1d88096812307ec04849a5896205fa0d6c67b035910de21b80f302350f661ec8b96932304fc083498b87b60d920c9c1b902fa064a4a9c02906f22d524a3c38b1855250e03980a0925b0a4464249278b9a172c0d247f58436088406980968e630c6450246cb93a2123c4e745a78a32169a34ac0b7132105b63fa816d0535169e1108b83043d12162b689e486f7158c4d8423d89ba24b2070c11f01c20442106c485145a0ddc518412d8b0213b203fc61300fe1a540968c9c828f0324398412d847a16bc3098147093e126c2ce812d069632a434a807f041a0a644cb8a131806288c4f78a1914421294154c5e910f508f60a386950c26059e4e3815f12d9051e30985190a86051c0b3822103a6087a0b3c5430a32184c0a38b0d036e019c0318055093e126c096834b19521a543398511093a01dc6138c7b165e0ec41de8b7501de11640b381d30b0e28744fc8a031422031401b89a5024e190c36583e9078e0d9c4a941678a32127424f821b04b618c4493836909060d9a0a3c07f028e01440b38c2708e22d920b3c0530022150c2ce86130a3216bc24d84a104422fa40d241478936150c2ce861300fe14642d784a11286051c03080d30551051e2a1861300fe250c24f849b025a0d2c654869502ce1464339806d023a08f403b8c7b165e03bc0a38263083e309c1de820d128e31ec5098a23134a28644da8a1d03920dec01a80c50b4e18fa11ec11d0a86184c03f849f09361674096834b19521a5428c86730b5e128411081a504fa0a6c074813f165e01f45098a23143225b4510898b0702072401480bd0bd200cc11e4673805e00ac110412d99521a5403f85430c26015c02f806500d201ac1b6812d190d0aa611081a5185e0a6a096c94303f2288c50981c9025a32ac1068077184e31ec4f78b2f07820ef45ba82a901de286450e89b5094a031401a8672995730bc4fb49438a3216bc24d84a10b3a087c10d8c7b1285321e34a807f0c26284c64386130d2a265c034807f0b3a16bc4e3815f12da083414c810c99531a5403f8613093612742768581193b284c643c31b14092e0e24d84a11705320e09f845897d3041c14d4af3818e02e44c8492992520a6a4a1c29b034924a615e85638266158a0b6c16d02762c7410f46958c261a523fbc13b02f51a560ba89dc859704d460b42a9934a0a044f7423d96aa1a54165416d827603440bd407f8a86184c28c849b093a07e43fa816d15e6077427684f30ad61604032836d072a0e241c7893f043e086c1468b75047a01fc4f289d913ce278c4cd89d7018e04ac01c81bb04ae08941138731130101fe11e816d093a126c0ee84f3072a150c30984ed127e14642c0821b051a087c032805f00ae18a42d185af132e01dc59780ef00fe0b0a11ec5ad02da127424d81dd09e6150c30984ed127e14642c0821b051a087c032805f00ae16bc15787f7055201d4172823c87db0ef404b416d8a86146430987f513ba24a42a186130a321fd41f68511093a12840fc894317d2161c0ec820d04ba1ca40b6407f984e119c03f848a983b126c24f89308ce719cc0ca49478052009c4f8448586fe0dec514416d8936127c242813d12620b3c13e894702d205b44f78a1d13f2009c0e2837f006e2dce0be8b72928f126c24e89ef13f2286460e84a5128e25342608a1a983b27bc50e89f91442009c0e280c506fe00dc0be812f16e5121631485a30b5a16bc24e849f0b3a0a7c4cb893f059e309c0a2813708e20b0c03f8367087a12125f4c5190b0a0ef406a821b184e31fc1468997934a05744e349438c26288a495c13d185d24a62a186130a3208843fa8c7f051a28e243fc0bd018a25d23fac14102f6035c068821e87db150c30985190936127c1f6887f043608840ec892b027a24c44948471020e03a43fa49298a86184c28c887f04420fb410d81d9125604f406989289283004c083493187820d32495c5af0936127c2ce829f127e0b3c0a28137124e0f041a449278b4616b421e849b124e26a44d78997134e26b44ce8421094a24c44a184dd1281249e2d685a3087a288c50d89b5143228842108419124e24aa43fc61318fe0a3443f8a39077a0fdc2398b99890218c25bac0250052269a43fcc7f051a184c43f820d147327744fbc96d02c6269243fcc7f051a075401783ed0a86184c2d685190b5e))) (q (q (ReplayFast.packedGroup 6 0x645028a0702c6290c58482b7078e0f2c1e789f50a3a29fc10380f701ea06845f381a2856f0e2400c801b06ce131c61483f90346081c16042b386ee2aec06a829582c6290a0b5c14301b232aa04cc1151572299408f8035004a012404c829502d50a8631f865d047d05ae08f8035004a01240048af902862a4411f866302d62d5211fc0df0221026608a8ab9022e2adc5328019157a08fc04c81a1054212b425184190712047c01a80250092037c009801b140a281c15983410d6619d432e8641056e081c04b8bff083e044a15bca43043e030405a81e5157630e452b42b380260ec404b8a4307662bec55d42a1823e00d40128049052b037c0598287856e18fa04cc23f0962128c53281151572045c55b8419023e00d401280490026002413e8273033e310c14d86590d6e2d541a080b307622be404c8141148602f4548423f822e2adc532811f01be00640d2827d16f1070e08f80df00320c9420c823b188609f40d284a3067e070c359423b81be19540e1c65d1875045608a81bd86de045c55b411594ca047c0128115157a045c55b8263064a0e5401a804901be0044004841f0226199c32f8663097e19d43588b5506a602cc1e3806d02862a4427980bd018a128c5218abb067a0ec4640411780362e5a08ac0190036330461e865f0cae047c1648c43094609f40d2404d823e00d4024801307260e3c55d8ab7187e27e45214049822e29dc1438ab103922afc0de838915720e5455e8421071e2adc192839315760194026804901be004c0898663022a1ac452b8353078e02aa0dec2871562072455f81c3154e06f4556811714ee01340248045036e037c00c801b140a281c11f80e901da0a5453f859909960cec11285e709e60da425184ad09662ae455b83250222197c33186750ca60cf44a183b114ae08ec6578a43043e0ecc0d08abb0206033c655423f850e2ac40e48abf03862a9c0de8aad036e006400d8a05140e29945cb8ab707c2069461884a3056606d413c8373047e16cc2f38262847f08941438ab1037a2ab408b8a770092011406f8a05140e169407b82a114fe08fc52b89eb12850dce1438ab104f2072455f811714ee013400d8a05140e2af41648ab9086a12d2164c419064a30f464c833e8567006c1438ab103862a9c0e48abf172e2adc53281bd155a045c53b8049097e133455c86c3157a0acc21082c906e51b0e00d82871562070c55381c9157e2e5c55b81bd155a133455c8325003206dc1f084cb097e30c45328a05140e1b0c22a814315222fd42d980f7124d2fd607a892782ba29fa361c11714ee013402480df083e199e1ab86c30cce044a32dc1430c950f86143811704e60a6c2cf85cd052203e219dc019036a09e462b42b3864a013402482b31886106425186590d6e0cfa159c421009a012462184190caa196432d86bb0d6e1b7c19d84488563004c578429188ce11d2143c0130022002400c801b140a281c1438aa7037207145568abf05620a4426684b517362d4465a82b3028a32b2159ca07140a0a1c55381b9155a0ac413c801300320024008801b038a2afc14884cd096a2e6c2d98b51095e2adc2e584a301be045c53b8049083e0acc089429195720a1c55381b9155a0ac40e28abf04f2045c53b804d009206dc06f80130022002400c801b140a281c1488145072a32ec20f8b9b022616cc3318c1b0d622adc1928357097e13cc65a8cac85232ae41488abc867701340db832506a60d5c19d84bf07c213cc1c98aba8523037c08b8a7700921084089865f0cea195c1438aa703722ab415881c5157e09e41488cc3156e0c94493804d0092310c20c8bf49987006c5028a07071e0d2c2578b1b0b66299407b8cc314fd2c8e0b08a4285230a1c55381b9155a0ac40e28abf022e29dc024801b140a281c13e8c5f0b9e0a445328c43156e0a361c7834a850f045c53b804901be006c14385e50562179c55681bf157e32ec55e84b515721084089865f0cae19d4591827d051a29946218cc1972e2ada591c04d036e00640d284a309662adc192833f0832249e6428a64896b0e241b442b3998a2af2143ca07140a09e41598cc10b6606dc143811714ee012406f8b23157a044400c81b7034a12d455b84a3124e331632f8675022e01344968a6501f210641a083b108f3119c23c4cc18b3e03b420680f714ca29fc6608263157931de0d08c7703493306024811714ee037c088865f0cae004c662827d1886330455b4cc5836e00640d081a50a7e330c25b4cbd82c232f2661c013198305740b08a91197b290c0688c4b8782025a159cc4b056532ee0a28cba98972814503829514ca006c13e8287059a10345cb8ab718962af465dc39508a9312e08b8a770092037c5bccc430caa0ade32e811085672814503829514ca09e40db8019034a12c42d980f714fe0acc0a082b582ba2a42159c1b7059d045e0db8a05140e045c55882af05662ab40df81b9157e03cc5534117822e281450381bd038607245568aa7157e0adc15a49a5802200241c58b7889bf0ec41f5c0d1012d0ad64d28c4a822f06dc07384df052e0064078829b0b9e068c0fc801b197a2afc5cb8ab7156206f4556827d14ca045c15a8ab507d60c5c54843eb837a2ab45a88ab9036e32ec008800900da13dc32580cb01b215ac5218a5715760f241f544df997a2afc26f81b7140a) (ReplayFast.packedGroup 6 0x3a4078c15f14fd03660088009027e0e4403640c981462aec00d894681470134548804b01ce29dc07680eb0092037c009801b0116032c52180d900522adc05180c91895028e025804d152203140738a77024203a453f80df14ae03c455c89eb014503c606c8029156e006c1c1834701b200a455b80df0092012c0738a77009a2a4400d80eb01da022c06583c11485036600d804b01d603b4045804d152203140738a77024203f2051c0730145022e1b6837f06e22afc0458ab88197008c062812101e5022e5028a0706ee0df455b80d91579013602580ed01d6004400d8a05140e04ec0268abb011632ac3258a4301960dfc1bb837d06e22afc55b8abd1572036660d842f0b65032e0748a7f01ce29dc0658a5700e2008c05980350092036455c80a30ca2190c0928c83157903660748a7f01ce29dc01180350092037c00d8c83157a049431f864f0cba02664fa8113078e107c1b2408b80ca1fdc025404d809604ec06c817a8097004c53280f101de29fc0a18099157a012c20c8cbd156d012e0a1808b01e203bc53f804d157e026455e838100962994012804901be004c00c8a05140e045c0b0806514860fac6248c4b0762295c55b803316aa190432c867502d604020a1c0f101de050653f82b514c9022e0788a65022e022c0348a6501e203bc53f8161148602cc6458a57016e05cc548408b940a281c0458aba822b04541c28abb018202ec5218a5707b63062078ca77006a013455f8099157a0e040258a65004a012406f80f1157210840a18a91028a2adc0a080b316fd051604c8abd009a2afc1c08a6503862a9c25282c88283013455f8099157a0e040258a650092006c0a28abb134a0e2c0a08ab10bd20eec65b83ff0692112c2b584a309d21b720a2c013028a312c5214145809a2afc04c8abd006a0e04025804901be308c61f4143957e2af41c0801302c603440a18a43072e019462540f194ee004c0788065070a0e0c55d8ab71972051404c8abd14ca106401a804d157e0e040258025009200645aa86410cb219d4621816b868209f425184a5034a2a9a0a2ca05140e022e060808a81e329dc01a804d157e026455e838100962994078841f028605d45484143804a0124009801b02ba058c0688a7f14862aec0b58145091e1912078ca7701e2006c01a804d157e026455e83810096299401280490cc62d5408ac365079a262c55d80bb14ad03c653b804b047d0266025804d157e2994012804901be05d4548809915720e1c0788abb018a0dfc08b80f314ed03f602480df01e700d414340f1802629940ba80d1152102660098a6502ea2a4404c8abb01a3058c52180ad81aa0fb204cca6502ea2a4408a80390092013455f83750096299401280c50541022e05d8cb11485012e532811f14ee03bc53f8b2314ca047c53b80f102522ac40958abd024e2a44025811d009a2afc0098011003203443258387071a0e4455c8ab715760c9407984df01161af433a833d0946129455381a503460fac1e1828f040e05b2045cb83055e2ab2026c099154e299404580fd01fe06540568a4302c229fc07780f701ea29dc0268193157a050c22c4193809a00d40128049003628145038419196e2adc1dd834b1576128c25780c106fa16cc5aa86410cc619b40c98aad0996179c61e84b5157102b6009801101a2025c0de8abd083202b20dec3950cb5065607e80250092037c009801b152205740b18a7f148603bc0b58a77006a01340a28abd185a2adc0ca8abb06ee2d543318c9b083e098a0cac0d5077a302438e4145883232dc056c3c1156d022e04c8aa714ca004c056811714ee022c548815d02c629fc5218145157a05ac0ca837d06f22aec55b83bb180d065608f8035004a0124150416b8166031461383bd1575051608f80df08b208fc0a2865f1562195c140810081172994056811714ee0264553808b195605ac22c8abc82d7036455d80b3023e00d4012804901be0df45aa8659020209f41408c671561022e5328099015a045c53b816b1486047c01a8aa7004a012406f814302822af455882970502040432c8671011606540c784a3155a08ec5a88ab881170124045808f16aa254c1be8ab715760eec46e844711bd06be10c850f044505ae08f8aa70092037c00980110c960344578814302821c740fc8abd15620a0408086550cb21974338818f155a2c442668c3d1571045e00880ef14fe05740b08a91148604d432540ad80ca0db41c48393072a0e3c55c8abb157a2adc095804d015a29da026c395157a0e3c55b838915720c941c98abb06da01940098421009a1aec65980f3878e0f2465f40ad804a01240098a05140e03bc53f81611486312404b8a57076206ba04cca65004a01240098011140a281c04c8a7701de29fc0568117152204d4079816b02c2290c32580d11892025c1de8cbd0712295c1d88abb156e2ae40d7c0bb0d4505ae09a801b172e2adc20c8abd072a1162079ca05140e04ac0948abd156203cc2198cba822f299404c811594ee03bc49340ad813229dc1b681bd1572045c55b8379157a04e421884508133299402480130036047c08a8ab90712045c55b809906f20ddc55e8abb02d62a44159823f0cca19ec15b8a5707a20d9c05684bf099a08940d78aac856f047c1bc8abd00360ddc55d838902d62a44159823f0cc6194c21780470026)) (q (ReplayFast.packedGroup 6 0x2a060a5816f14ef1b845f14a43849e08fa474c8e9117213845214a57861e2e8a521c52109bd281e2af84ce872f14941cb49eb8a8601fc5f244df84a6137a396c5bb09c2148439685f1058a0a644f5829a8e5b1cb439387030d9e12a420e818901f60a7a22ac54709ba175422a49f987c611045654281858e0a02213c42704c527d6018802f097927ae07d8189083a2cf4254442f861e10ba4d2c5bb0da21c042f885ef09aa163c5bb84b6931724fc5d44665880619924a9c73b0e02131a08cc119081a03e2363c74506721b1a4a3c4eb077d1c6622086750e32106a496c31b1501249e18c8a5e91bf179c1a548d182922f8a456c59d0936111a453c0790135012e1c0804a8feb07a417f45938a06164c16a472b849a0872174c2ed05d209bc17f47238a7a0f1238ec16314c91c6626a8333096d19e60c481fc856b17ac20982b487d7078412a86ff07d6128a230caef169210140a5846089a700fc02084d2835306a433c86628dfb0b1c26346f9915a093c46846dd8a46303a262c54709ba1754262453f8a7e12ea36dc4dd0baa17b2364c1e904e10b660a582d9176a1a7a0b2c31702c91b0e58d810a8cb7135432d46bd82960b6618181e305b11aee29584a68d630b1c35841cb83960a5a35bc4090b6519d62dd867488ab115438245058dc61a64230c4610a0a0b62263c5bb098d1ace2b483a90a391ac61358bfa8d5f06cc15d4433877e10cc0bb45a78a4212a42d386fd0b222d245778c8e8d4713b427b85e500d232a233ac5d70e5519c62c882848cdb0ab40de431d863a0dc2332c441083910562dd84148cbf143428d8220871f00bc01581ae86530a0c5e9833d06520e3a32ec28317a60e3e1c783468cb71534382415b8132056a32cc5cf17bd13f619c84fc8caf14dc57f4655811e14c40ff464f80ce018412f464b832e0882320c1e904de0bbc175463f85de2ef22eec261156916f61638ab08b4f1484628458d80f2025a1bec1e906f915ce3fa8077044113f629084e1056a1be42b844e981a6027226fc54d0ae1113e393868f0509066e29e84b7033612e2185c30b089d03c60788a90899b005c59b40f181e2290a265c3990a39131e2eb84410bdd12fe0e781b4896b229c5ae44b381aa03b2258c09902a512be2b18b168487036c13340858a3a02140a980ef04862d7c15c44ad815603d2255cb410369128e29281fe83a312e425e838f15b62e940e8445598ba17aa0cdc19b15cd11461bb8446889701dc04d444784de111c0748aed0e0e0a6a223c26f18aa068c03381d517d110ce0ee838909ed061e1368197030d10c60d985e5077e0aec26a82c50bd910be0f78b1883db094c1dd418783da06c40c343ed8a4e16fc25443e18a560f821f5c15f06410f861278b4f16ad0f3e1d28b2a87970ddc33e43c383ba13da1ddc5490a4231e42708c4c8767093c0ef8b92872f0784598438b83d22b921c3c1e50a7214721b2c177077e0e241b2437d84ea0baa1bbc0150032054a1bac55504a61abc30e437397aa2da4389437184d6316211ec4e104790dbe3008bda86a718045f7414f8c02053a1a2c12f06890d2e3008b9c8493173c124434180c230ba19dc5c11789039659f833a81970394065433f89fa16320e5c1cb0e45024605f8090867b126c65a42c98baa2e9a15bc3d5162503661d380d8823704cc08d418f8372063a15ac52118a50ace28585a68543074c6064233839a08ca147c07516e90a1e1c18c748507173c5e4428184a608fa138c30d15c904ee139813a8493067c5e483c118dd09062de8282847f0c0c18e8a3084771a843a08608844705dc0d98b5a843307645b741bd827a06f20e1c0d5013906f64968ca8835700d40928642832b06845ec81a28327156c13240cf819e0f545b0416b8a72161a0a2c0d301d9050e06a83bd184d020e04280830a3904ee138801e8243156c1d085370a39045e1358a31193e0a1208ac6011781044e066808082032cb42b940fd870a0d9a07ac2490a2a0902079c73d0e0612aa076c07715e1037e2ee84410e31036604980d183d6021a064c18d154d028e1a884d90d91012e5aa86db089901260248a7701ce29940778a7f009605745e68a90809b02ac05483c7044a06aa024c04b00ce01ac026841f009204940514049809a012c035841f00ce0124051c4551579026607b8c348093013420f8035009601ac02480df0036108455c8365022a0f3455d837d013229fc0748a65004a0a1a04cc04d08422ae400d804b00d6107c1b2898b14ae0f1c08a80df13d627d2026c04d15222f34025408b840e1472026c0350092037c00d8121009a29fc07b80f501d229940128099157603140458b7e8133013453f80e914ca004c068404d824200d406f8c9b0cc6012c03180490026006c0ae815f14ca290c07580ed1896025c55b83bd00522aec062808b16a9012e02580e914fe013454880a31576026455e80d901aa057c521409981fa013454880f314ae02dc0518abb0096039c53b812101d229fc01a804901be006c0648ab9128e2adc014837912a618fc331864f013103260268a9101e6295c05b804b01ce29dc09080350092037c61d866312a6032455b40fd809a2a440798a57016e028c55d804b01ce29dc09080350092037c1c2839107162ae455e8ab71876254c33140f381462aec0798c8b148503ce025804d1522) (q (ReplayFast.packedGroup 6 0x27d45ee44b58c260c2a196c3b3049e0cb2257c04910ed0cfe18285d30bea0b1c135833f082a1a6c3a48500867f140c19f44a386e222ca24ac04910ee20c42198861080a052c282874717e111863098a7c889f0c1c411423b84761c4a219c30510ed0e1e2ae8386885f073412f4425809218b21c5c5fd0ace2d321b2c5cb09790d66240836480930d64319847100920d6631488750b760e2c1ac86090e761c040fe43978fea0bb21c5c5bb06b2182439d80fb8bc6189c42c84030bae03ea1acc47f0c5211d21a5c5930e3d0b6e275858685b3228c37e889683fb20ac37e8858833b098c1b88ac50882239a0cdc9010dfa236a0b6c3031045043e2208ac481f71c0436b8441098e0b140878424810b0fc41d083c4809316ec31984730a820124042844501f605b40cd88ed058e03fc0ce827a833705bc22285bb03362254292825508aa23ac0fe83bf09aa124c37a86f30e161c042ba867507ca239424188e083fb225412a852502de22e42a681df09261bd4342870b03fa23a438281890b962d9a0b6c445080a05b4416827b8b760b1c07f841d0daa1b4c349872f0ce105b6222816f033605b453b814902962fcc412416d833611140b7863302da2fe40a48a7681f703ec4338829033711142dd82c701fe066c0cec58f0b2a113c2f740fb8c66067441680fb155a20da0cec44502de0744202863300fe17f40cd819d188e209a0cec405033605bc3198aad02d9066e0b784450b760b1c07f841d0daa1b44369863b0de61cbc0cd849482db207c0ce8824810b21840248633010a23cc16380ff01f62434556816d030f0c3c0f7861315c905b6458863311aa0984127861302d902160248085105603ee0a584050b761a32042c04908e618cc07d8613010a11040c386330c2609ea168c25504a6224213dc2610c6609ec46d889b058e03fc12a816d82da2ac213dc5e304ea0c341388bf70e4232940ba827b01fe29944938a6c84f71ebc473860d069503ee319827b062203ec418427b809218cc63e863300fe178c2fe86c911b622fc16380ff04a618340b686c314cd05b664284b514c903ee179838a810b101431985410bfa16ec07d816d0ace0c440c382f717e607bc0a4845f0dca1b4420e80ff112e1154478849d036602120c3c30b106105b607d863304c2184c30688310bfa09d418682710a3205d42138aa1158a0c6455e40fb956a18ca024c47301f605b4433816d088a18cc2e68541009205bc2f1826d04f6061c18884930dea1bcc37d86850e1218ec168852504aa07840fe832303120b14257829c85a31c042dd82d105760b1436d89a5086622aa168c1a7036613144554187888a05bc13d85bb1032061c181882084f709b42f186330b9a17f403f82f518b609ec200872d10c5061e0f0825506421aac35486a70d0a1b4434c84a30dfe0b540b08595083901260b684450c6615042dd816f0bc609b40c380490622059444c849308aa1bcc48387010862088c2eb88fe809318cc222818702de0984168825500920b1419186ad08a6124a168c5e30b9a22643c7878d111e0bc4186825317ba05d4549418784da178c2e685fd00fe0bd456d827b18b62414200872c82db11145408187088a18cc2a0816d106d0746370839e830f11145408186833b0c0c12984611695066e191856d0be1061e20284450c6617342a085bb02de178c136816d030e205c12a845503360b14024826106220aec0d98834809309b430985cd00920a6a0cdc5bb06461aa438089a50be21384419418784da178c2e685fd00fe0bd413d872d1065012612a8a9100920d620b6c26d0bc61734178830d02da0b14494416d8b9a0bc455b416585e210ba07dc4730336218443884050c6617340c382c50296178c136816501f60c4458b82bb08be158c0d381b30dce0a743428709031213141cb88ae81f709b420285cd05b2184c07d416584da178c0a582d10c6617342fe807f05ea05b413d82990536196c0ce84e102aa1a8c54340fb83c214940a582c505320a6c0c480fb166219fc34384610cd205920c3c4050c6617342a085bb0bc609b40a585a70622117c37386e50dd61a1438086a1098e1b6c0b681870a4a09540f081fd05b606242c885ed086213840e8894c830f22bc11188a282db09b42f183110e42159c2e685410bfa01fc17a81e5030e27ac62d89290ce631040b6832f037a29ea2d3c14b04da178c16886330bfa169c13082d904aa184c0aa8a7e85b30b6444845a78296173403f82f504f6196c27085a703121a0e14c81bd053d196e16c88d284f719640de8ba082b7020c0ad419b8c661734239854103361f9c3f4894b12060bc41378a5715b6196c46788a904c2094c29281df009231540c481fd0d061c042638ab91265066e31985cd08e615040cd890d05e209bc3fc82c504f51fe63fc87fd0bc62adc186844117ba24e20cdc19b1062196e16286330c261734137827b8bc60c34494419b8c6611cc3098abb1062110431986130b9a15042fe826f14ae2b6c2f1830d04e22fdc390827b0a3207d40a4844718b602645f189f517361b9c0cd88a311921c2c32d4adb8b9a17f403f8bbd0c8218843128acb810612c255dc5cd0a8220c455bc30d17ee18fc13d8149156e111a55cc5e1061a0d4a55bc9a50dca2f8a338c6710bdd1a36358868d1692117a55ac831155b09d418682f31785) (ReplayFast.packedGroup 6 0x2ca43a3869905aa09a423e85b311c6172c219852911dd06660cc863101f6114403f85ff03ca157412c8b8d13d62e541d683af03c2183c2d941e184ee30820ccc45101f6006c318807f0a8617fc0f286b30aba09644f58b950436087c0cc817f0489066603f85430bfe172c0cc85b304f20b420a6c01b0092247c19f88dc821f03fc08b88228113006c163882a803703ec22885ff009209b411c82d90b9a150c03f82f50c62006c0f4863f0c822b7c0a6846908d62c3c151857b0536087c1a08c26803708e416c80fb05ea114403f81e10c62012400d850504c603ec2dd849510da0224189810e803709b432e8ba10cb2006c166810685b318b411cc26d01f611442ff80490bc60ca40fe816d0b9a0bd416c8401047218a41da826310da0ce42808ac8876b245448c891d08821cb21b8c5390622079412c8b6b0902306410f42d980fe0b62168c51b075a0ebc339801e81f703ec168861305fd0cf62f085b285a30b4407d82f102d90cb6228847f0c590b4607d819d8c260bf20cdc2c70ba61c6a07dc81b08a203ec13a804915be026c0cd850504c6023c2808a4e8337012422880fb02da066c18584090bce1314168832d089e0672196c91f12a2080447b419d88a203ec0b682d1009209d456f84090136179c262819b061606741db808f12da0c763068c0485a309d40f084a10a3222b4175419d88a2012446c82d112a20cb447b419b88ce2fda0b6c04908f503ee0cd889b009205b407d819d04c62404220889b11f2023c527809d0136112c600806100262a145508107055b0574537419d8c2a12540248451033a236c2e982c70e3622fc2f3840911f217d42ff83b50402242424d85cb128e16cc485826909322d1420a8748833b179c20488f90bfe078419e849f033a24220cdc81b01f618540cd863083c317fc20485e70639066e0f080fb067e1414156819b1176155412786190cfe19520cdc2ad01f60c140f0816d0a6a066c28285310866098c2e984510bfe01242e6826d0b1e230c464855b0882023c5108370855b03ec19f882b009203ec0b6853503361414212826308a205d4257885908822a84156846307ed0ab62ff85a3055a1acc1178abd06362b02257c6150919128e017802d053d109607d830503c205b429a819b0a0a14c421982630ba611442ff8049142e2b14220850312421734136855b0752163c28e88c903e2026c0478a4a833705b42dd804908a217fc07d8305067e10242f3819b07ee1092219c55307363042212c4af01f50fde2ff833d063a127c1a6842514310c762e68c328337174c46e85cd04da0cf42d98919093a14ac48d8bb1168905b62ba80fb81f605b418e819a86e3229c527431d8c521144024850508fe120413183f710e220fc4fc885882db03ec22885ff009205b448f890f11660c7447b808f05a2098c49e84410c6218445108a4f013613a403c8abd0aba093c46c42d18bfe10242f382d0863b16ec1b8869b0d221ac2168c91f0b9a09b419e85b312a2127c0cec339069a28620b6c04902da20ec0ce82d1113622fc127831d04c624042208abd07c718a4130431d913622fc12784510bfe10243148261121a28142a682d909fa236c48482c70b960a8c55842d188a20c74168826311461104314826107c622c2168c891081218a413088b105020b4444b8a0505b10c7618e82630866093c31482610a022af2219c26311921104314826111aa0f8e1688abc863b1144204862904c20c741278a0505b212e4415431d84c223541688a0505b222ec163831c85b3173462d419d8c5230dc31485dc82db1144024831108fe18a424083f70a0a098c5628ac3088224e41f1892081f703ec0ce816d106106763168627033907f623f84508397206c1278822833b114423f8263021f140456240fb8a0a16ec08788750a5a1cec38080fb0336114423f81fc81f703ec0cdc433121d03ee228847f01f5043e28284510b76043c296873b0e6a1c0457781cb0b2a066c18884a3121d066e228862d08fe066c0ce82d88b2b23dc46d8897062211fc0ce41cb8b761414228810f0a5a1cd4577873b0e021cf438181cb098e169c3a285ed0b221654188890f18b222ca2cac595158e18b431984eb08fe24d22d3c4d5077e16562ff862d0bc611fc2318937067a0b2449a41cb88a20b140e583110c59072e136862d0bc60aec58b847f0236072a087c959062211fc131810f1275164e1838bfc876f174c44e88dd11820b1c38d43b58c2a18c2044c529067214d42fd855d04b227ac0f28399076e087c0c48089076a2f822c7c1e10aaa1c6c1278619058a19fc33c82988aeb18543164505809220ea25cc2c7148511460248472884b0ce4436434b86961c9a120c26b0bf20b1c2eb8441080616ec26387270d1e1c7c12084970932287c0c4895112ae18c430784eb09710d2e2fc869906950126212845100923052281c8e7067e2402280c44110b1114622884710849131624d85cb15d112be19f882a892b10cc4184451895e12542128451060e12d4411445188a2174c24a842510c220ac16384c505e612d4411871b1035131613a830b1046155438d8b2910361d1c0f486e311a20baa196c2c7065911462e98495084a15042e682f108a20c0443085cd05e20c2c13a85e710461d9c3b4855506de2ca40a487470dc62f8a228c2750bce18fc39082e708a2))))) (q (q (q (ReplayFast.packedGroup 6 0x115220dc01b0fb1100e12782550f3907860f08aea87b7156c020803b07422d621dac55309290ea62af85df09a5037e2ad83a90bfe037c2c3439f8a4616dc2b78a0286eb05bc1ba43558fae1f5400f43498c0618aa19bc097013a14e403c4335946218f41d942778aaa09da195c38506d103d612680f4856b127424d84f284ef1a5c13b858b15c509de59485890d2d09160eb81a2848318dc15e422d80ee007a071c2ef01c507462ff86b6830b0f6c07a414f809200bc016829c8243012434140e3809209bc251814e8147184c56440498b6a131428381d10aea175c201844104ee17dc0248527163e090439e873b0e6a1c0c36886d70e022d2419b841b083a17bc2f5839f066a038c09484d908462d4c1aa84e302210126294857504ee141c280801b098a074457a83b50b3a166c2cc85cd0bae11042da85590092212409083f10a6e173c2d082450bde17ac16284d509b2161c441822d06921344313828707e214dc28085590b0e074420f832b030a18fc21740498882100c1cf80a30dca0124441427784ee0ad4283857503a2140426285cd0b3212042578493109112be28385750a02006c2e684810a0a131215ac5cd10d6166428082b50a0e15d40e884c50927157c29d80490e750ad643285070aea006c26285cd063a21aa13bc4c50a0e15d40e882770036110425742778a0e15d42e682b500361d0c2e685070aea16d426281d10882130c2cc888304ee1bcc24942b58a0e15d400d84c50a0e15d40e884410bae173415a888681471544051444b806e112a0e8c5070aea074400d44af89fa14ea0e8c1d10a021734257886b08fe217a257c4c50a0e15d429d873f08a611142574337866e1394253450590920c7442141d18aea140428384c50b9a16d40e88b1f0a0a1cea0e8c58f088a1d0c0e84505888a10143688505163d163e424848310bd141637885050e69130e2eb83510aa2130a2bac5cd10ae15d42808507098a11fc58f873f08a6213c425816f1775053e0a786408aeb173423a45738bae1ce225cc38906cd0c762ea831c875b12e41d6414f829e18fa0c2c5370b3a166c1f88121010a161c0c28079040a07da195c065065631aa1dac5cd10790cee2208339076a2ecc19d44c389b2130a2b7c5490ba61cf439d87350e161c0456885710bda0c5463c44b997020ed21fdc39f07f612e22a5c5d30a9515a6222801a84f709ec2a7454b963e1cd456883050c3514ee2938c0e8a0f140443988550a0e14ec434816f08fe2efc42e453b8a76141c26285270b6a181c39a8b49073e215229dc8470a0e13144398855163e120c42e873f08a610fc257453189ae2202296c5490c3914a62e686328a0f173444444c58b9e21ec2e784c510a114165a4841d02ba2f8a0a7c2e3029e15cc0cb8b3a8a0716842cc86ae898b131400d45018b9a18b2262c445098a13f639f8453095d131e2168262898b13142da8608898b173c2e6887c8973154c30b423d847a24ba087c10f047112be0b7849287cb0f9429184910e6e181a24ac5d30c2d11461cf80ff080a2b82227c5870a6a18b2225c1b916e510ce3308677114101be03780a0832708440a24113819a044c0c980ae871b0e34018803b019a0862212c2c909b22ee220ac0d304cd091622087270e5e1b8c367845317c609140ae84928137026c22581f505d510260f78bc68803250463943f987da2e0458f435988fe0d621fbc5ff0d650ede2ff865683db0c1c0f642d18a660b421dac5c10a59021629b8084875f17ec4f543ad8b8a1d121b8c52b0b8d0d2e01b8c44837f180459a404d837e01321a4c5df140d0666368870103310c7618e8b1e865b14ec4fa432989d612ea193c06107f10c7626c831c856b148427082b518ba0c9a16dc54709ba0b6a193c54b07ca15ba18ecbab15a90b6e6328ad485b30c9c1a442d58ab60f72168c55705b50b3624b85290bf215540f18506856b16e4631420f8bf60ad2101c203041e14720ccc5bb03310ad62b489ea84ff052c430427b964e2c7a13bc557009109162dd86648483125c2cb8b1e8473174c38841fd8b9a0bc45ee419988061c620b6c5e70d850536184855503c6302a08bc08302a1043e27085210ba616ec3a58749021e1c0c38084a904fe17b2087c4e1092e174c2fa85bb0e961d243818701056a1b6207dc51b048d037e08983dc811314e410f40498bae110420186d70e02108c5db86748037006c42c81990882100c13d401b88a205b400d80fb00fe102418e401b9062012408b826301f602242a1801b067e090449e401b81f601fc2a1814d0036114447b88e70ba60c14201844101be22ec2aa8b290e961d2438186d10e02131c33a84d50b76106c363833316fa23ba06fc5ff03ca1acc47185db0e921b5c211834f06a205dc47840898c5a012608b80490332022406f85bb021d066600d882a81bf03ec03f854308a217fc2dd81e50ace1acc4f58629075a0d6442c886f10e2037c41f4049822e006c07d84510b760664044823904d601241228a31119207f446b42458b761a6c35087010e82131c296893a809301242dd89151182100c2eb84c706060d2a11cc01b009216ec46e88f511ce07f64a9852c833318cc17d8370822f20c40fe849503fa05342f384510812006c07d85bb065a01fc0cc8239058e0cfc46c80ff022d08e620485ff117623dc0f185550ba6) (ReplayFast.packedGroup 6 0x252409e8c89035630bc032806b07de0f244df897f0ad615b44e1826700de09940fc89c1044a0642070c3c7135626641f783c90ada25ec5b689a0819b00dc026812f058a008c02786cd0dbe1bb40664025806a328c1c080ef041a04940738037009a04bc24d849f004a013c36686df0dda04a449880cd809a04bc01a8ca3093a25d44b983ef079215ac2b6895d12d203340ec826700de0994070823303f201fc4b3822506a2064427380f312a9039e01b804d025e0b1401a8ca30936127c644834d00d20f0443f8023009e1b341f4897502be058c0d54023804a009c01180e712bd00de01b82af137108b6059809110fe01d4625420d83b607360e6897883b7307401a40ef806a126c24f80ef03b624c44bc41db806a03bc0268ca30936127c1a683c112ee25d44b585e9091e21ca077c0ef039b013401a816302be26bc0e689d281df013401a80ef02c6057c4d181cd138903be077804d006a04a40ed89ad191201a4617815f13a1076e2f48872835726ac61789ce8253058c02640ef809a00d465180ef02c6329a092c319006903be0268035194632240348c2f02be1b2a073c965129225aa04fc03d045900e606180bd12d100de01c803713f90246062869480fb161431940718c2618ca026c03501de027c01a849b093e26041468ca313d2076c4ea81c5004e00ec01889e506fe01f43fd89e7009a276411a80c700e219bc0d589b101ce2cbc03a84b9055e275c106818e80e306e44de864d0936127c498834d12c60ec40388090809b01f44f2803b0062128424f81250182258c03a801f01ce125403e803b093e128401889e5024a03044b18075003e039c4d887fb13ce076c4ea806f13ae05f406689e906fe076458a838313c61084026412583b601bc03e89d7006e27a44f2837f13aa071401381250c8e19ec4eb89e9038a126c1438369183d04963fd89e7024a0dea03ec9e913ca0dfc4cd82cb12c603041b5807d025204ac4ed838d13cd01f60ed89d500de275c0be89e9038a009c52e806f13ae033403e834a86d70b2c4f481db0a22146424d850b093a108c2c384b9043a22d428088b6868b0ec41a6432b80de168c2d782c285970f04657423593b627a42f4823483b727a40ed89db19461fec4f385e9046a082c4ee42358a22142c21185871109076e63f828913b904c61498c8c823f126c24e858303b5027e01a811f05963074019809f0a22145c24d849f12c6008c25780b50ff627744f38ca30632134c55289e507ba278c1a6828d13b60f241d889e9026217a411a431989360a1a165c03501df1bdc64440b1807a03bc058411f82ea2774233811e846b126c24e89251246135c26d8b70839b03a46448069020d04fe01d8bd6806b00d40e6862c824f0ef423d4035893a05d44f0803502de21ba01ac12708fe12040ba89e1006a05bc42c4035893a127c1b58a27046a00d44d3811b136e126c21083511456210409f845709b20e545164235910221741a888468467126c24e894e845b039c597420d84fa18da0e7c3bd038507363098a188383250457841b98076139209ac49d093e0caa093ca19023f184c23a40e1889215a42264035806a28540708a0902ea141a070c0e112e2058c0ba89e081c300d450a811f059603844fd411f928a064c50c40e181a600d450a849d094208cc5128495062e278406dc13502f502c6250849f005608b2037c1cd046a2cfa01ac17513c201bc01a8163028625c2052c237175901be4e5806f02c225c2039c1d901b61614133406f928a00d406a86c4806b009401a89fb006e03840398a09037605d44f08127063228940378225044e26340a380a502ea107a052c073141200d44fd8025006e03840dd817513c2049c5148319144a01bc113898d044a15445d680b100ca01841e3834508b228aa037ca290aa201bc321865104ae07e40528a1912e20a3c4c6894313960b7c0ce40a5893612840fc81fb0e0e27c2039c0730d022782039c11f014a26340ec803513f6038401b806f004a126c25082a101a627c40dc8a190422064c12f89cb044a01cc36289e1024e190c32880a0814b029434089e1023f058c4b840e19452031c05d80c1141226344b880a5812a286201ac06f1452073c59f8035018e02ec5048235131901be1b6820c806b01bc15789b7023e00d40128b550cc60382037c1cf167e089424d84a10a52198c32981c1141208d44c6806f014a25c41e383c90542289c4f88455038a28b20e0c49b038227c429d817e841b126c24e807b0419154624d849d0ad615b42768a2c8a770a2450c4529855e03844db4035806e00d44fd82af136d0b2e0d38b1d058a0b2a04ac0750129141e18d89e08a0b02dc06189868a03136426b888489fb00ec01f824a89cb00b4250849f00fa03a400f44e382c625921b4c36913c50e06271838106fe28ba271c99f14650da64eb84c113d103ce29385bf01e62c7a1b3c49d093e0da423e83668487076412144d385163212242c485141d12be25784d182c6057c4cc44c58936128421744c3858e08fa25cc96313b207ec4ea421f83460a2410f44af94ba266a24ac5a30b5e127425082bd0466305a249ca1113b912164d084191411115624e849f0971110664e89dc8417126c250820b085f074c0d1442393d212144ec441f93c225c40af89ca872f0e5c173441d8f22201c40087db0b76)) (q (ReplayFast.packedGroup 6 0x1f84016802f14c5011e3bc80470ec1028e2dc800d0ba6028a05ec5b9001a174c05d83050c361d2438080a38bda0b2426a80bc808f016c02f806f08b203bc02388070f6e08040638796808f01bc016802b006215a40518a73146e184c19c808f008e1e42051c06f006203fc3d88339014503be309804c81cf1ec427087b4816f0b1405b40e1901e1e4c3d9818d07f103365f982750c7206cc2f285f281971f545c68788818314cc25e40b3971a2012052c2d708bd003602d805900ba017c006877e811b28d452f815f14b50036052800d0012001c0a8400d8eea029400687610ad2106c02d805f08b218a45c685bb005a00bc018805d0622023423d853701661f143cc880f0bf212642ea80cb04da1a2c0a7880909e60b1426c852b084a17bc0608a748197016c02e82cf05f21ee41638ac0811b0c441df8177036602342c08184817f0bf402640b380b20c442b48b8d0ace00ac003802f006214dc042808d016612ec05580be816700ac01880b3181e1cd439f8b4908a612441ef83c50732119456b87ed063a1faa05fc537005600c42bf858101f60f12046c31100b2001c1df81b30b0212b2006c0a50ec216ec02d8059005600c402e805f017e1f0418885e308b2106c2b480cb00de204400687cb011a14f40bb89f515fa16841e2822307ad003600480070016003459084f10fde12041aa40cb8bf216ec016803100ba017c27b8805077e125c40585d509b22b5453a8acf01832a345668727082e0b4c38f40bf8ec2006c3b0805900560034018805d00be02fc372873b0dba030427a84f700de05dc1ac8afd0fe61014377845d0f9e0e6439140c18ec202fc39d86dd0e2e016c02f8459088a03042708a8d00562944016816114e903060178031077e030428f852509761e4440480c78c26011a060c445005600bc060806f1002107426e854703ca150c39585708183017402f880f1012175416d808d07ce1f3a05fc7610e02030405f40c58f7e01bc3e240c18baa137456a40bf888a16ec05f80c109aa13841df880100de203a060c3110ae617c4162876f00ba017c1df8177036613dc15c806f08761f9205fc05d00be0c4422285bb0a46303c1f2873f08a612441f380bf0ae617c416280c1077e05dc0d9850309ee0ae44fa843b0a7a1f1a060c7d309061f8a05fc05d00be135427083bf100202343e440bd877e1f7205dc2c5058e1ea405bc26d029d02d617980468167149c2978790814b2fcc2338bf30012001c0a94095892e1c3c33f8b9281232eac2f8408d805e00c429e84f5097501d62f3804904da0742037c5cb06590136024826d0945011e0f285430ce5011601f803d0b6216941614043807e00ec28d8513049500e61c182d8806f081427f400582ea0012012caf3130e02ec5064005800a00942d685af093612840228039008600940028037130202e44ec89dd0422073a022c025000a01140a189e4808b009405980bb018e26044ec80a50655010e0028013015900e64f280bb018e26044ec8075006e0a3c15080f903f200e401289d500de275c0be8045016609f4026818e8073321424a40378056128424f813e800b00e405f8091012a013c09a8005141626cc05f8a0f084200944ec80b30fee02fc05a89870166008c19989a1090a058404689c3161a0f1c5b04005892a00e405a80250166001403786c51301001624a8095006e02440278135004a010c02380450166008c05b86c513ce275c1b489e3064a10841ab86670d8200140d640b7892a009405986c51361013e2d185ad009e10f204ac039017e030401280b313ca28343628494812300e404880c1004a279405f8c69141902460598b91072200e405f80b5004a02cc4c089d907aa16141fe404f870a325201cc02502ea258a012c039017a25b401c80bd004a02dc4ae806f12ce21fc01b8979009e25cc2608023093612741058965094a21e2035c96102ba257a01cc025018a00e4048809514390136324866a80731284012849b054202dc0118037009a26544c184a5007201ac4c980cb019a0abc1548988819b264c4c785a30b5a126c4be843d0842216a065c0b7009a01ac01c898f0046009401b89950942126c1508983094a02cc4c284c10196076428885190b0a090c132807f04960c4431540cb9326265424d849d131217a44ad406b816e013401c898f0046009401b89950942126c1508983094a00ac059849d072230ac06589850982200c03540cb807e01aa01cc3cd007101ae10c8494809f0f4401c404d80ea00941ea8b628073127424f80fc806f0e4c08f403583520442012c0c3018a141401c8c8b1419008e01a87fb006a126c24f828d006a126c24f8931009a0094011820d038a03bc0db81c7006e27dc10584e3133900de28c849b0a1612844f6821f18fd009601180ef006a013424d849f126204f461781cd129207144b2815f137d008e077803519460e04026849b093e008c5178025126204f44bb8c2f13a2032c2b189ba804b008c01a849b093e26b41a683c1025225da011c023006a126c24f8025069a00d4651804d091e0f040b18974804b0134011848f01de00d4651849b093e329c498813d0356057c4ba4023806a126c24f8345006a328c026822d006a328c1c080ef041a04940738037009a04bc162802503b6008c066804f0d9a057c03589a912562732035cca301c2) (ReplayFast.packedGroup 6 0x1bc02d8059005a00ac0bc8a8f012229240b18a6a81230b1c016802b00620244534816314890246163802d005600bc2528a6102c628fa037c02f006201bc055876a80df170c16384d50ec215a40488bec809b1de4023c613016601bc301800d00b60164015802f00ba017c314804d09ee099416781af016e1e5c02387810f061e54163825309c22aca05bc06f016618a4309804d005e003402c805d04ca100c05b880701921eda05bc61300ba02cc02f806f0c5213dc006805904ca01342018abf00b60b3c2de80e6816b00b40158a3a816702cc04a87ff02de016c02c817b001a1e843cd8a9b049e184c54840b3812a02cc3dd82f5009902ce04a827d0ffe05bc02d805902f6017440a82cf058e184c54a40a58092316a04ac0c700de025405280cd0ba602d43a587470e9a1a1434c863b060e02cc40280c5016e1f0405e81e301be1e52062c0b3019a003402c805d012a099406380a5005e2ccc3ca819b01c21ed2059c0cd001a016402e809504ca031c03780a5016600bc0f680ef018a2ccc3c8819b01c21ec2077c0a5019a07b418385d3016a1d3431d87470d321d2c34280c700de025414087b1017a0fac3c840cd812a029444283070a5a031c0378807001a016402e809504ca0294017874b0d0a03343e18b330f2e0ecc3db80e185e20132066c095110a0294063874b0e9a18ec3a386990d0a0c1c51887b7017a0fac3cb40b78ba6025405287c1016e1ed2065c04915d902de135814c812b032c05280b3012a03342e980e10f7202dc38d40e1812a01bc07080ef0f6103860528307019603342e985930e9614ac0ef824f0e9a18ec34281f9001a2a6c016832103fe184c38e40cd812a0294065830703be02cc06685930e961d1c3a686850d3218ec409806f100e1edc02682f10f86037e1f086fe819b02cc40985d90a6a01bc2fd8095014a0c1c06581df03f2155400680070016201c40687b70a5612742ab804d05e21f0c0fb84cb1821025606581f9001a2a6c052824f060e077c2aa80b30bea00bc0cd80cd0bb2204c2fd806f0a6a201c406852b066a063424e8557012a1f0c5538aa907320b7428e40cd814a032c0cd80b30b261d2c34283b3102601bc40340cb814a02cc06580cd0a6a013406f80e1071e19cc12681e90f861e8c2e98307058e2b4c2c940e18196029402687830f2e174c2c987490e022b642b4878a81bf032c052804d01be1e0c3cb826b0ba6053206fc0b3014a032c0668535071e00ac017865f00fe0134037800d006203843d887b70ba6164c3a587490dae16042c283c50f4a0b341ce839b0f5a1e9c06f87a9069e11f42b48b250f55038612680a506121554135823f14620b1c0a6869d0ba21764344880d0456069c2c08a96819b1e64409838f0a720934339804d03d21ee426187c48197184c063c0b30ef102f6006805900ba0bd4132838e81770c240f18276816702cc3b040a38a66028a05ac593014902ce052830717da1cd45688bfd0ba61dd2052c00d0ea9028e01780310651011e3cc806f0f21003600680b30eea02d439d87010176028a006c0b3014a003402387750ba600ac01880b504f613e439e87350e062b4411c83b5017a13541df880b0fda1f4c04287c906720cec0118add0fc601d43d940bd801a011c3ba85d3016a1cd4568861b06021cec380873d0e0602cc2db827b092e02940fc86030bea1aec2f685eb058a104c36c82690862053c07040b5808e02942978a030ee902ce052800d008e1dd42db85d30c06185427d873b0e6a1c0456882390a9e2fc41da8301060a02cc26a85ed058e02f43158533016902f63df8801019a1f4205ac02f0062251c34587b2816700bc01883bf10162004055c533097502960238775001a02d4052839f09aa137405e40a5816a003402387750b6e174c01780310f2a0294055879109761a2c26a84eb0f061e4c16385ed18c21c92055c0a5016a1e54059800d008e1dd42e98059000e152c27c827b0f2606cc3c2878d093a2e240f783f70155029605a87950166011c3ba85330a6e02943c383ad09aa136405ec3bf0f2502d65c6800d0c2a0d2402340b38eea011c006802f00621e2c5c687df073e1354270853f0fb502960598790808f0034015802f008e031c07980bd0fc21f343cb847103ca31bc05a87f105ea1f0c20287b702960c1413580a4817b011c06380f301f603f400685d300de02f405a878b0f2203fc3c380c70f2a1e2c079800d005600c4238878d010a0fec06540ff821e003205ec0f300de011c06380fb01fa02f4163805d00b60b3c016805f0f7e1e143de8b8d0f8213dc27080ff14d502f6006833f017a1f6a07ec06f001a00ac01787b10f061e940f28b8d0a8a087405a87b5049a03f43d140fb81e601bc063804d05e20bd43c2878b01f61e4207ec305077503ce0068615018e1e645c6862a818f1de402380f3018e017402d80fd04fa0b3c0c6802f0c260b1c55540c781fa063430980c681fb003407e87e10f9a1edc02682f10f860c1423887f102961bfc34f86e917c503f6309804d0f4a03f418587a281fb00342e983050c361d1c34c86ff08e2052c3d640fb84da053c162800d060a16e400685d301f6186a079c06f001a1f6c40385bb0ba603cc3d8804d05e21efc1368305029e186c16280fb8e921c042b485ee81e701bc403800d0fb60cfc25a87be818f))) (q (q (ReplayFast.packedGroup 6 0xad40d28029024e26e450d8a23136a288450984930842071402540018016042c0758013003204340308067190a300c31b85ff040203940ed8097189211c4319812f0c5a15641c3847f02f6008407f800081cb002c085840f021a019c64286370bfe1194107860d0d86187c0728630841f2e7c100817500160836601818f0c5a11fc010400b84022e7c0ba818504022e7c0ba8465036a17fc005847f0c5a18c42a184710c1a0e1c189820d0a2a15ec2bb821b041e081404b420f802e0054082893f03aa0d1c63b420d82ea2e7c10081b5001611fc316863108e217fc2328387062605ec102833680172e7c1008175036a002c104c1750042074a103c58d040b304c082400b88ca17fc4c5826317a2321c263842b08fe18b43188471070e0cdc18985570015080630982fa81cb0e1c18980e4836b119c04640ff98e206d207cc0f9110a214c416886701fe21120ffc5590ab6122a0fec5e7057d07ee03484f283d307a427f41f78b3e16ac2d285ad0d85072606981f6838b07240e28aaa83ef00dc2c641f180a602f2092c10d0216018415840c1824a030427941438286221206fc0bd01bd012e2f4804a83a7074c550418f9542063c542400180022af20e9c2ad1509057e4e489df02be25ba0b3c16713b900065608a7914b20004557418f82be293a0aeca4d1506057c0e9410582ba063a01bc0d3006e3102054cc130c6e04f408280a883a7184c54f408f83a6023c44f411380aa014c167811281ff15a407f41ed84a20402054c2c3057a24fc05441e3849e22920f0c275072d074625f82c281cb039415c417d950e05f455141818c2602320aec18102ba07420efc3db0851076e2ff850d0a260e942c6412b80460ccc09541d383a624442228916839b07345504081875e02020bfc4ab02fd074e221843f1225063e54e818f152907464968a7e839b2b1418b8ac0838703540e184ff058100e601c82d106b9071e0248c32837f06fc222843f119906fe4638443118901b61fa83f300d906ee0348326836f079c00f41b3832e04820d7c3950722161a0d6c25b04ba01b2080c52302021c5208ac363022902de17080b68357031c2d941a98bc218c20a3cc19028e32bc14783a1041d069e12982551119068617e82fb042a00aa05cca8b14a60f2454440ab812602ac2a282090a39000605c8000833708dc399417d82ba29c2084c10901d605f20c8c2e905f9048e548829514c900060918000831f0c54548418d84da011a0c5c5fd096102ae2d785ad015506164cb89dc8307031c023406b895e258c268806a8303299418d8a6682fb2c141cb82fa82f70814109851c82f314345e7414384aa050a045c2170115058e63b818302c505de15285b30a3205da07cc0f910f6137443c4177848e2cfa07cc4e10a6102ae07c80aa82c712842d9416183a6076414b414f83a60764015414d84aa094c447414384a6224a09fc04901422bdc27a413b89ea0ea4036411183f6044209cc13908ad04d62fe85ff091104be313862c8257142c28b83c4819309d4064408d971e0232000c227000104a612a888a824b081c0c081a0823f052c41b411984fe20c208ac3a10ac20f72089c03d007e0ae2088c4a51039043e287850909f9040e122805881ff172422840fd88d6054a07dc1210092019c0ea8ca9008d03ce07481528143075c0ee802a806b179c2f2835c800709b402c4001837610cc32880a10002000c01a401b90e6006c42740ef82de1182073c103008d03862b1802a813f187c3614007800e027a06fc00703c1033600381fc8193001c46f40c7800e04ea062c007189d030e003836e817f001c1a940bd800e2e6a05bc007037d02d6003832e8167001c59c40ab800e2cba054c007160d029e0038af8803f001c00f406d800e01b2051c5fd067902561838374804f009c22540918c021022004c3ab001101be13c811880bb01245e5405b8092045202cc04905310136024829e808f012414d40338092111a018c083160500be0248c5e805b08c4089402b80920a72010c0210ad221cc21f885c8043213c425844310a9003609b8437054d002e15c8beb057900260f880a7010d001e00687550012001c3ad400980160024018828306061dac005826d029e0b140268b1f0e8218ec010831e8013001c0058047017d001e04a877d0012178c003400980160124016802f15da0bbc0068755049e1d42003c00b00b2016c024802d005e2bb40b8800d05de2a6c00480070042276405a811508d2054a010c16f0ecd002e00580470c65002e3ac80950efa00bc018802b0156017402d82cf009a00840158033001600340da879f100e149c02f87c306060dca02fc5e3061a2e1a019c00d0f3e156402f849d0146177c2678807163e1cf439a868515de0ecc51887970f8614e4585830d04ea0f5c21d82bc8057003402e805b059e0134010879f005600bc26a8033100e2e2c58f87970e6a14e45778a310f8607a42c0821c806700343cf85c3001600bc018805d0a66028c25e81b50b32168415d8301061a08ec3e140218b8615ac163806f0a4e2c7c39e873b0e821c0c34887010c76024426a85ed06e20fb425385f10b22175c0c58379050a04ac20c85810afe02cc18f8323001a016c02c8021000e02a40bc8a55153200cc1148256816704ac0b1802b0042290452380c3091e1d3c3224091858e) (ReplayFast.packedGroup 6 0x9bc17382eb0cfa190402486b50cda00d400184b7085d009e00280070002009c13782e70c4e009c0038005000209bc0248601084e063c175864101e207bc000804900561224245847307b60322015c075039606fc127889e804f00040048629010900260028007011a009c004802b0c5a17ec0de85e7091100ae00086bf091100263138005000e023431685fb0cda00040248007000a18b42fd8027011a09b4213826d0092122424583130bce07f421a81b10012025a013c005000e0234000802b132201d40038026805700041398007009217fc2138075004f00140344007800e18a41484025889e037405382d4800f001c00284670002012400c8b9f091203dc602401982aa309458c4007800e03a40ab846703fe00c429a853708f1001e0ab8005000201240da8b9f03fe0f2c5b2805d019600640128007085d00960ab8203016a0a8a00cc1d5173e0b8c0ab80050002012404481a3000f14cc01880f7054500160ba80710c26001400c85190b5e0004012820b000e08440c9819105560382003c019004a082c00280230666145c28c850b000200ac003803d00fa0f1423c8477010e0644013819a807b04cc003803d00460ccc28b85190a16097412c81ad00be0f1423a8479004e02bc043405f87e60adc23c80d0805700f42d7806b0136053c0158479026e01b2012c0050032146404580b1004a017c014c007012611dc316847f0235009e23e811a804b001400c808b0162000402480290b4614442d685190b5e16a4285827d08ea049c2c380a10c5a04bc15a848103220bb41b68c1903f208540d08177004a020400d89e713e628040b480268117006428c80010522022c02fc12f032100a6288850b00510016038805f0c52000404f828b00be006428c800503b201f404d82110326034c17e825f061e064204dc0230666145c28583c508f201aa002c001013e0a2c14480190b46144428c85af0a161274250812f0152161c04d80050c0a02ac056c291032102ae28885170a3216a4285821d195e0a4405540a9803204bc2d185110a3216bc24e84a101520bb40678247000902a600c809f00020a2428c850b05fa049c10e409f80be00642d180010c5204bc58b409b80ae015415a408b8a32142c10e829300d50066000808b05e218b430f801900b5022e045819c812f10f40f88ca8811f01d423940358a3614542f3803507ba1232014c42d0051022e00082f5010a18b2025c07500950216052801988c611d2005c5ff08dd0006000801900161274285849b0b5e1464288808505d60b94045814501da12cc032806309e6324a045c00b0a3216bc000808505ca01fc09740858c26002c2d780010c5a189c148839680170004005808b17ee022c042800b00320004047860d04ea026c175847103d2122402880c8811f0004005837d0117184c042c00b000204bc0f0404f8c3e026200cc0010032013c2d7851905da0bac186805e809f02140ba804f0032000413a83970c62187c0c080a9048102160278c9081030084037c47f08e9013e00c8001009e18a431381e0809f006402f8175011a0004316860d009e00640ba808d180601a6010818e80bf184c316404f83ee3012025c489168e1232014c1af02710066000800b0a320064318807104e100660ba800b08ce144400c80290c52122451c8637160a2c04636806900ce013c15a8495089d00a630980198002002c2338b6500460ccc2d185af0b3a11e40428487003204bc05f40198002002c2338023066611e4042848b0256033c28c850b093a12842ce82df05fe2dac03e821d18fe05fc02f400b8002180423382910c1a184400586310c3e188c565400b85221844306846706ee13345b280010c0207fc314808301be1222002c1d1057900060ba8b9f00020bdc0028167024a0612002c00105ee2e7c0ba8005001617ec00c80290a82049431886270c4601e401b820515e100a600c800b0bf6001400086310c22188c4534019801617ec0008005051e2e7c29a801903fe070c453807915e231cc03280630b0e183431483c11882030424481150915006629a85fb05ee11c4092809d09d2229c60985590aba0c4c025400b8c66000400282f7173e05d4092862d08ea11ec2fe8559076e00dc27f8c13025e0412002c00105ee2e7c0ba815f011a0014319860d013e18c2002c00105ee05d45cf808d02be00143068629001605b4244400b800a2e7c00082f702ea18340468c03031e057c238810d0d86006c005815d091e28f42f3808e801706ec23e8020800b11d400082f702ea2e7c106808c80032e7c0ba8201000200144e389dd02de0462002c0050bf6002c000860d08e6043436180610c3e18c4244848b03fe10e41d083f107ba150c2fd83d90101002e1008b9f02ea06141008b9f02ea023400080050bf6150c00586290c4e188c0e4807900320f041dc8c410116079c1b280290412120c0ba804b127e01bc08983c3003e02f40be833106c203e2025c175020900a6002854304022e7c0ba808d0bf6002c31386230392262c082401982ea2e7c04681c9040d002e0028201173e05d404681470a8617ec00086310912122c0ff81c900f202b40b5847307820ee408a8c4701160b54189836506b601ec082400588ea00061008175001618dc086810b180632140348067023a0064000849b004601fc159800506ce)) (q (ReplayFast.packedGroup 6 0x18c4012802f0ace07941d7802704920e8c1d3817918de00f40cb800d0046177c096823d00a21a040738b1c804701242fd804d004606043408042805f11c42b58631004a0bd402485fb00aa015c025819f0686092401780448097213c0b7884d0bf6012c02783030d4a1af2027c8fd11f614842dc84e109be1c5c35c84a90312013a025c84f02de012c426405788e215ac3188025109e05bc42682530097012c45e40558ad6178c318405182de2a8a005c56b00a20bc431881650015014e28a86251631002e005884f02de05d403b4051905e213c0b7805108e22132028c45b0097052c0ba815508c10096024802480570164246400d801e00aa003c0070019011600380748087001c0c14041800e038a01fc007019900f600380c68077001c062401f800e030a008c0070179003e00380b28013007c003c0070036014c028876302e604d400482630c4e187c3bb8005008a110c0e64007800e020c029805100820044007803b00aa015c00483a908fe04ec01e81590ee61ddc3b887650eba13740a580b9010100f60218009810618c2003c083000e014402b83fd074200242a0803f00be1d5c3b9805300aa00f43bf8095003500fe0298051001205cc008800f02a2021a01ec03f007a1d9201fc08300a2015c24083fc807b003c008845b02a6014c0288173000a041c042400981061dcc041805100ae0ff401e804b00120f7c029803f007601543bd877f0eba148c2a480bb020203d43ab404b8106120424187730ef61d743b287630a46182c03c403d8106001c028805707fa0f7c044803d0aca1dcc3bd8757009601cc3a94089810618ba004c0830ee6014c02a805100ae0ff40448b6509021dfc008800f02a20b8c003830107a614b400487470a8214f431a877b163e1db2044c05300a205c404380830c4e18ba043c0530022041c3098085811a0ef4214408380a2014c0b88002807b0c3c01e408189061d7a021c5e3061a020201ec043021e00f2040c2750e4101160298055059e0114035407f83c6232a006c049018e003203ec16f0035009617883cb0a8618fc3208b65004901ee0ba800280f3052c203407787c62a42027c26d009d01d60f581b680e715340f64071829a1be2005c25302510026004800a80df002404740038012000a036c009036501ae00481c680d3002408b40678012062a031c00901f500b6004802c80bf0024048405d8012080a02dc009014501660048074809f0024090404d8012056a025c0091685011e0048082807b00241c5403980120f3a01bc00900b500d6004807880630024654402f801200ba015c0090e1900a600480a4804f00246204025801202da011c00916350066004851c801b16cc004c00d001201443628b7a801b003403f800900a2003c5788009000a059c2338b64801b00242d185af025e1c82004c009001a035c06d8681092900360068009000a16bc000801900b2131403f807c80330034004801900fe01ca00cc019001b003400280090b5e0004011807f098a016409e840102ce00ac00440238002003400280090b4614642d7849b093a128401481670542034c02c813d0c6604bc2b182c30e520702006c005001a002200cc07d001100362d7849b0942000451c82a1009900260ba8009004e0034309807f0032073c220894900690066004800d0c26142c28885871922008a006c49b093a00345e68030801b009c0048613006e325c24e849b09da18a401c84670372009400c800d03f62c12012c49d093613b42888517027a0774012848a8073009c004861302ce00de03f849b093a049400c813d00f601940e0400982ea0022018c6f709e500a663d812b08f10026004812f004700c44ee4009804e002428c812f09a6008c056812f004e1464285802918f60872011c0230666168c2d685a909361674149816300ce0422014c5a30a3216bc28582ed05f60a4c0144009804e325c0048519025e00dc0c8400980460ccc28b850b001231ec1e24037806e04c42d185190b5e142c014c21d00520af201bc1dd13fd009e0ba80050b5e009c0238000804f00142d7803900fe00dc013804d000100d601a8a04806f00dc37b8bcd056900de002803900fe00dc2204039800a0a440c240378b5e126c2508245009a3282006c5af00ce003201ac023093625b44f78111144500c63988a168057119c01183330a2e142c148847300fe04ac63580ec804f008c199850b094207540ca40198b5e126c250807f0c26040a006c1d700b22c12004c61308f1001e02b805107fd000e00080050012000c02485fd000d00265c280050006000402480078ac600340c640038006001c2ac85fd0012001c2fe800300320014314861f0c4e01bc1318021158a2af40e98315037a2b0200cc001000a009c2fe80490c3e189c04c805b08da0062013c0770bfa01240278150800f001c2fd85ff08e9001e0018001000e00242848515009607fa004c0d3006e0cda003c003189200040248009004e09b403a80068013312400080490912123423284630ab6077c00482d5089e0e24316853508e201e4453833700720a0c03184f309920d7c0d540278af2002606a83bd066d001e2458473086a0ee416a4003800a000c314800708ea11fc13180688007009c0028007011a0004316857b0b0a16042be80090c8209bc17382eb045e193c2fd80491952) (q (ReplayFast.packedGroup 4 0xc07683c100ca0d045d78411027d002e006814900020124002803d030e00242a08003001601ec003804300e200e40a1400d800a2fe401e4009800200142a082f1009209bc03d85fb001200dc01f801f01ee00640298630801301ec0d4400582ea000c0aa8009000a00f4006807b000e13bc00080490bf6187c018400d800201ec003808d02c21052004c07b0c62003400280f10282000402485fb0c3e188c0208008801b001c03d8003003600bc0774009800e17ec04e8af10a8200d2003c00502ea001c131800900fa2a82004c021000f0004006863104da0bd40248543000617ec01285e100b60554003840d08160024008847300c600ec06c800f0059003600a854305ea003401385fb002e004c0f5803b044215ec02e800f00dd005617a800d0a86009c2fd8022801b17ec006800985ea000c2fd85a5081a102c0038009012611ca003c01d002a001a001c00108c600a4001802a807b01ec318400382ea000c5cc4019807a0b8c02380fd003100e620381990dc900be01782550071010e0d3807e807b055c0344007807a001c0368010808301840184039823e219a017c81702962062012c2f50a86009402980390081002e03d885300160ec4239402783ce192a011c011001b179c035400b800220e42b585410bf6002c17a8471109e) (ReplayFast.packedGroup 2 0x1ec3198001000611ca000c001000a0bc402480030bf6150401e8053001a001c0238b190c42019a003c00d000e01ec002800105e200f40c3826102ea000c0f981f50066002c00480f30245002600281f300020bc4003800d006601ec01e800904de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19626 : (runProg 6 (evenMask 217) (s19626,get4 s19626 0) p19626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h110 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u128 (R u111 (R u110 Z2483 110) 111) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19626 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1101 u30 30),Z6430,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2083,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z7343 u30 30),Z1302,Z1302⟩,(R u111 Z2441 111),Z3528⟩,⟨⟨Z464,(R Z5552 u112 112),Z464,Z464⟩,Z1553,(R u53 Z2729 53),Z3778⟩,⟨⟨(R u65 Z843 65),Z6042,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1838 4),(R u128 Z2903 128),Z4122⟩⟩,⟨⟨⟨Z35,(R (R Z4929 u15 15) u79 79),Z35,Z35⟩,⟨Z1127,(R Z6550 u30 30),Z1127,Z1127⟩,Z2198,(R u128 Z3244 128)⟩,⟨⟨(R Z302 u15 15),(R (R Z5154 u106 106) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1340,(R Z7448 u30 30),Z1340,Z1340⟩,(R u121 (R u117 Z2551 117) 121),Z3596⟩,⟨⟨(R u4 Z551 4),(R Z5718 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u53 Z2754 53),Z3837⟩,⟨⟨Z911,Z6122,Z911,Z911⟩,(R u117 Z1900 117),(R u121 Z2934 121),Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5006 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,Z6818,Z1176,Z1176⟩,Z2245,Z3352⟩,⟨⟨(R u4 Z347 4),(R Z5251 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1392 91),(R Z7692 u30 30),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2623,Z3649⟩,⟨⟨(R u68 Z589 68),Z5803,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1738,(R u117 Z2787 117),Z3879⟩,⟨⟨(R u4 Z982 4),Z6242,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u110 Z1968 110),(R u57 Z2952 57),Z4406⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5029 u15 15) u79 79) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),Z7084,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2320 u46 46),Z3425⟩,⟨⟨(R u1 Z389 1),Z5365,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1485,Z2677,Z3733⟩,⟨⟨(R u14 Z657 14),Z5966,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1805,(R u117 Z2844 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u53 Z1032 53),Z6318,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2032,(R u121 Z3037 121),(R (R Z4578 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z6462,Z1110,Z1110⟩,(R u121 Z2121 121),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z228,(R (R (R Z5054 u15 15) u79 79) u124 124),Z228,Z228⟩,⟨Z1325,Z7381,Z1325,Z1325⟩,(R (R u111 (R Z2450 u79 79) 111) u112 112),Z3540⟩,⟨⟨(R Z490 u106 106),(R Z5566 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1568,(R u117 Z2737 117),Z3789⟩,⟨⟨Z864,Z6058,Z864,Z864⟩,(R u68 Z1854 68),(R u57 Z2914 57),Z4146⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4944 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,Z6606,Z1137,Z1137⟩,(R u111 Z2220 111),(R u128 Z3292 128)⟩,⟨⟨(R Z328 u79 79),(R Z5165 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1372 91),Z7503,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2582,Z3616⟩,⟨⟨(R u4 Z560 4),(R Z5756 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u65 Z1694 65),(R u53 Z2759 53),Z3860⟩,⟨⟨(R Z938 u27 27),Z6142,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u117 Z1911 117),(R u121 Z2939 121),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5010 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1180,Z6837,Z1180,Z1180⟩,Z2264,Z3359⟩,⟨⟨(R u68 Z361 68),(R Z5278 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1409,(R Z7743 u30 30),Z1409,Z1409⟩,Z2647,Z3690⟩,⟨⟨Z599,(R Z5817 u112 112),Z599,Z599⟩,Z1761,(R u53 Z2808 53),Z3883⟩,⟨⟨(R u4 Z990 4),(R Z6256 u30 30),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1984,(R u57 Z2956 57),Z4494⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z7120,Z1235,Z1235⟩,(R u110 Z2328 110),Z3456⟩,⟨⟨(R u65 Z418 65),Z5391,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1497,Z2692,Z3739⟩,⟨⟨(R u14 Z771 14),Z5982,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1815,(R u117 Z2848 117),(R (R (R Z4096 u15 15) u79 79) u112 112)⟩,⟨⟨(R u117 Z1058 117),Z6342,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2052,Z3072,(R Z4624 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4714,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z6486,Z1116,Z1116⟩,(R Z2131 u106 106),(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z251,(R Z5066 u112 112),Z251,Z251⟩,⟨Z1330,(R Z7424 u30 30),Z1330,Z1330⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3566⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5663 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,(R u91 Z1597 91),(R u117 Z2742 117),Z3806⟩,⟨⟨Z887,Z6078,Z887,Z887⟩,(R u68 Z1862 68),(R u57 Z2922 57),Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4972 u15 15) u79 79) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,Z6666,Z1158,Z1158⟩,Z2224,(R u128 (R (R (R Z3315 u96 96) u112 112) u124 124) 128)⟩,⟨⟨(R Z333 u79 79),(R Z5174 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1376 91),(R Z7633 u30 30),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2601,Z3620⟩,⟨⟨(R u4 Z566 4),(R (R Z5780 u106 106) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1706,(R u53 Z2763 53),Z3866⟩,⟨⟨(R u91 Z954 91),Z6174,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1924,(R u121 Z2944 121),Z4290⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,Z6876,Z1186,Z1186⟩,(R (R Z2290 u106 106) u112 112),Z3385⟩,⟨⟨(R u68 Z371 68),Z5288,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1447,Z2661,Z3710⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5842 u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1782,(R u53 Z2818 53),(R (R Z4050 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),Z6274,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2010,Z2999,Z4530⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5038 u15 15) u79 79) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R Z7135 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u110 Z2382 110),Z3493⟩,⟨⟨(R u65 Z427 65),(R Z5398 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1533,Z2715,Z3759⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5998,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u4 Z1825 4),(R Z2881 u64 64),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z6370,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2059,(R Z3078 u64 64),(R Z4638 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4913 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z6538 u30 30),Z1123,Z1123⟩,Z2151,(R Z3233 u64 64)⟩,⟨⟨Z277,Z5107,Z277,Z277⟩,⟨Z1336,Z7438,Z1336,Z1336⟩,(R u57 (R u53 Z2518 53) 57),Z3591⟩,⟨⟨(R u91 Z535 91),(R Z5687 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u32 Z1614 32),(R u117 Z2748 117),Z3829⟩,⟨⟨Z897,Z6106,Z897,Z897⟩,Z1871,(R u121 Z2930 121),Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,(R Z6769 u30 30),Z1165,Z1165⟩,(R u111 Z2232 111),Z3337⟩,⟨⟨(R u4 Z340 4),Z5200,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1388 91),(R Z7645 u30 30),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2608,Z3641⟩,⟨⟨(R u68 Z581 68),(R Z5798 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1729,(R u117 Z2783 117),Z3875⟩,⟨⟨(R u4 Z973 4),Z6206,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u110 Z1959 110),(R u57 Z2948 57),Z4306⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5022 u15 15) u79 79) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1212,(R Z6996 u30 30),Z1212,Z1212⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3417⟩,⟨⟨(R u68 Z378 68),(R Z5297 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1471 u30 30),Z2668,Z3721⟩,⟨⟨(R Z650 u78 78),(R Z5852 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1790,(R u117 Z2834 117),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z6302,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u111 Z2018 111),(R u57 Z3010 57),(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5042 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7252 u30 30),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u110 (R (R Z2399 u78 78) u106 106) 110),Z3503⟩,⟨⟨Z436,(R Z5525 u112 112),Z436,Z436⟩,(R Z1548 u96 96),(R u53 Z2721 53),Z3763⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z6022,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u4 Z1833 4),(R u128 Z2893 128),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨Z1076,(R Z6410 u30 30),Z1076,Z1076⟩,(R Z2078 u112 112),(R u57 (R u53 Z3123 53) 57),(R Z4658 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4676,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6442,Z1103,Z1103⟩,(R u57 Z2086 57),Z3158⟩,⟨⟨(R u65 Z218 65),(R (R Z5049 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1310 u30 30),(R Z7356 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u111 Z2444 111),Z3530⟩,⟨⟨Z469,(R Z5559 u112 112),Z469,Z469⟩,(R u32 Z1555 32),(R u53 Z2732 53),Z3780⟩,⟨⟨(R u65 Z845 65),Z6046,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1848 68),Z2904,Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4930 u15 15) u79 79) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R Z6562 u30 30),Z1128,Z1128⟩,(R Z2210 u47 47),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R Z303 u15 15),(R Z5158 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1368 91),(R Z7451 u30 30),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2560,Z3613⟩,⟨⟨(R u4 Z554 4),(R Z5740 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u53 Z2755 53),Z3854⟩,⟨⟨Z913,Z6126,Z913,Z913⟩,(R u117 Z1903 117),(R u121 Z2936 121),Z4258⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5007 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,(R Z6819 u30 30),Z1177,Z1177⟩,Z2248,Z3353⟩,⟨⟨(R u4 Z351 4),(R Z5261 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1393 91),(R Z7735 u30 30),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2634,Z3651⟩,⟨⟨(R u68 Z590 68),(R Z5804 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1744,(R u117 Z2788 117),Z3880⟩,⟨⟨(R u4 Z984 4),Z6246,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u110 Z1970 110),(R u57 Z2953 57),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5030 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1232 u96 96),(R Z7085 u30 30),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u111 (R u110 Z2322 110) 111),Z3427⟩,⟨⟨(R u1 Z395 1),(R Z5366 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1487,Z2678,Z3735⟩,⟨⟨(R u14 Z663 14),Z5970,(R u14 Z663 14),(R u14 Z663 14)⟩,Z1808,(R u117 Z2845 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z6322,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2033,(R u121 (R u91 Z3038 91) 121),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z6466,Z1113,Z1113⟩,(R u121 Z2123 121),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u14 Z242 14),(R Z5063 u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1326,Z7386,Z1326,Z1326⟩,(R (R u111 (R Z2451 u79 79) 111) u112 112),Z3550⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5567 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u91 Z1590 91),(R u117 Z2738 117),Z3799⟩,⟨⟨Z879,(R Z6062 u30 30),Z879,Z879⟩,(R u68 Z1857 68),(R u57 Z2918 57),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4945 u15 15) u79 79) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,Z6610,Z1151,Z1151⟩,(R u111 Z2221 111),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨(R Z329 u79 79),Z5167,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1373 91),(R Z7512 u30 30),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2585,Z3617⟩,⟨⟨(R u4 Z561 4),(R (R Z5758 u106 106) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u65 Z1698 65),(R u53 Z2760 53),Z3861⟩,⟨⟨Z940,Z6146,Z940,Z940⟩,(R u117 Z1913 117),(R u121 Z2940 121),Z4278⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1181,(R Z6839 u30 30),Z1181,Z1181⟩,Z2266,Z3373⟩,⟨⟨(R u68 Z365 68),Z5281,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u27 27),(R Z7754 u30 30),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2648,Z3691⟩,⟨⟨(R u14 Z609 14),(R Z5819 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1762 u106 106),(R u53 Z2809 53),Z3884⟩,⟨⟨(R u68 Z999 68),Z6262,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2004,(R u121 Z2977 121),Z4498⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5034 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z7126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u110 Z2330 110),Z3488⟩,⟨⟨(R u65 Z421 65),Z5392,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1498,Z2693,Z3741⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5986,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,Z1817,Z2859,(R (R Z4098 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),Z6350,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2053,(R Z3073 u64 64),Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4722 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z6494 u30 30),Z1118,Z1118⟩,Z2138,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z264,(R Z5070 u124 124),Z264,Z264⟩,⟨Z1331,Z7429,Z1331,Z1331⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3570⟩,⟨⟨(R Z515 u15 15),(R (R Z5669 u106 106) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,(R (R Z1603 u79 79) u96 96),(R u117 Z2744 117),Z3823⟩,⟨⟨Z888,Z6082,Z888,Z888⟩,(R u68 Z1863 68),(R u57 Z2927 57),Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4973 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,Z6682,Z1160,Z1160⟩,Z2225,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z334,(R Z5177 u112 112),Z334,Z334⟩,⟨(R u91 Z1377 91),Z7641,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2602,Z3632⟩,⟨⟨(R u68 Z574 68),(R Z5789 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1712,(R u117 Z2780 117),Z3868⟩,⟨⟨(R u91 Z961 91),Z6186,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1937,(R u121 Z2945 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1191 32),Z6930,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3386⟩,⟨⟨(R u68 Z372 68),(R Z5292 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1459,Z2665,Z3713⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5843 u112 112),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1787,(R u53 Z2820 53),(R (R Z4052 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z6286,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u111 Z2011 111),(R u57 Z3000 57),Z4534⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z5039 u15 15) u79 79) u112 112) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z7147,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u110 (R (R Z2396 u78 78) u106 106) 110) u112 112),Z3495⟩,⟨⟨(R u65 Z428 65),(R Z5399 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1535,(R Z2716 u124 124),Z3760⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6002,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,(R u4 Z1827 4),(R Z2883 u64 64),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),Z6382,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2068,(R u57 (R u53 Z3110 53) 57),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4914 u15 15) u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z6542 u30 30),Z1124,Z1124⟩,(R Z2157 u46 46),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z279 u78 78),(R Z5108 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1337,Z7442,Z1337,Z1337⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨(R Z541 u79 79),(R Z5688 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u32 Z1623 32),(R u117 Z2751 117),Z3830⟩,⟨⟨Z899,Z6110,Z899,Z899⟩,(R u53 Z1874 53),(R u121 Z2931 121),Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4995 u15 15) u79 79) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1167,Z6781,Z1167,Z1167⟩,(R u111 Z2233 111),Z3339⟩,⟨⟨(R u4 Z341 4),(R Z5201 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1389 91),(R Z7646 u30 30),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2609,Z3642⟩,⟨⟨(R u68 Z583 68),(R Z5800 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1734,(R u117 Z2784 117),Z3876⟩,⟨⟨(R u4 Z976 4),Z6214,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u110 Z1961 110),(R u57 Z2949 57),Z4310⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5023 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,(R Z7058 u30 30),Z1221,Z1221⟩,Z2295,Z3420⟩,⟨⟨(R u68 Z379 68),(R Z5333 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1472 u30 30),Z2670,Z3729⟩,⟨⟨(R Z651 u79 79),(R Z5854 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1796,(R u117 Z2835 117),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),Z6306,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u111 Z2021 111),(R u57 Z3011 57),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z7295,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u110 (R (R Z2400 u78 78) u106 106) 110) u112 112),Z3505⟩,⟨⟨Z440,(R Z5545 u106 106),Z440,Z440⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2724 53),Z3764⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6030,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R u4 Z1834 4),(R u128 Z2894 128),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z1088,Z6418,Z1088,Z1088⟩,(R Z2080 u112 112),(R u121 (R u117 Z3136 117) 121),(R Z4659 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4678,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z6454 u30 30),Z1105,Z1105⟩,(R u57 Z2089 57),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u30 30),(R Z7357 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R u111 Z2448 111) u112 112),Z3531⟩,⟨⟨(R Z487 u78 78),Z5560,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 Z1557 32),(R u53 Z2735 53),Z3782⟩,⟨⟨(R u65 Z849 65),Z6050,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1851 68),(R u128 Z2905 128),Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4938 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z6570,Z1129,Z1129⟩,(R Z2212 u47 47),(R u128 Z3246 128)⟩,⟨⟨(R Z306 u15 15),Z5161,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u91 Z1369 91),Z7468,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2576,Z3614⟩,⟨⟨(R u4 Z555 4),(R Z5744 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u1 Z1663 1),(R u53 Z2757 53),Z3858⟩,⟨⟨Z914,(R Z6130 u30 30),Z914,Z914⟩,(R u117 Z1905 117),(R u121 Z2937 121),Z4266⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5008 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1178,Z6831,Z1178,Z1178⟩,Z2254,Z3355⟩,⟨⟨(R u4 Z352 4),(R Z5268 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,(R Z7736 u30 30),Z1394,Z1394⟩,Z2635,Z3674⟩,⟨⟨(R u68 Z592 68),Z5807,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1750,(R u117 Z2789 117),Z3881⟩,⟨⟨(R u4 Z986 4),Z6250,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1973,(R u57 Z2954 57),Z4414⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5031 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1233 u96 96),(R Z7108 u30 30),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u111 (R u110 Z2323 110) 111),Z3428⟩,⟨⟨(R u1 Z398 1),Z5382,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1495,Z2680,Z3737⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5974,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,Z1813,(R u117 Z2846 117),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),Z6326,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2038,(R u121 (R u91 Z3040 91) 121),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4698 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6470,Z1114,Z1114⟩,(R u121 Z2125 121),(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨(R u14 Z243 14),Z5064,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1328,Z7390,Z1328,Z1328⟩,(R (R u111 (R Z2452 u79 79) 111) u112 112),Z3563⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5568 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u91 Z1592 91),(R u117 Z2740 117),Z3800⟩,⟨⟨Z882,Z6070,Z882,Z882⟩,(R u68 Z1859 68),(R u57 Z2920 57),Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4948 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1156,Z6622,Z1156,Z1156⟩,(R u111 Z2222 111),(R u128 (R (R (R Z3313 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z330,Z5168,Z330,Z330⟩,⟨(R u91 Z1374 91),(R Z7568 u30 30),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2599,Z3618⟩,⟨⟨(R u4 Z563 4),(R Z5774 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u65 Z1700 65),(R u53 Z2761 53),Z3862⟩,⟨⟨(R Z941 u27 27),Z6150,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u117 Z1914 117),(R u121 Z2942 121),Z4282⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z6842 u30 30),Z1182,Z1182⟩,Z2267,Z3375⟩,⟨⟨(R u68 Z366 68),(R Z5282 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1423 91),Z7789,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2649,Z3696⟩,⟨⟨Z644,(R Z5838 u112 112),Z644,Z644⟩,(R Z1763 u106 106),(R u53 Z2810 53),Z3886⟩,⟨⟨(R u68 Z1002 68),Z6266,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u111 Z2008 111),(R u121 Z2979 121),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5036 u15 15) u79 79) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7128 u30 30),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u111 Z2334 111),Z3489⟩,⟨⟨(R u65 Z422 65),Z5393,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1499,(R Z2713 u124 124),Z3756⟩,⟨⟨(R u14 Z773 14),(R Z5990 u30 30),(R u14 Z773 14),(R u14 Z773 14)⟩,Z1818,Z2878,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),Z6354,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2055,(R Z3074 u64 64),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4726 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z6502,Z1119,Z1119⟩,Z2140,Z3211⟩,⟨⟨(R Z275 u78 78),Z5080,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1334,(R Z7434 u30 30),Z1334,Z1334⟩,(R (R Z2480 u46 46) u64 64),Z3585⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5673 u112 112),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,(R u32 Z1611 32),(R u117 Z2745 117),Z3827⟩,⟨⟨Z890,Z6094,Z890,Z890⟩,(R u68 Z1864 68),(R u57 Z2928 57),Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4974 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z6738 u30 30),Z1161,Z1161⟩,(R u111 Z2226 111),Z3331⟩,⟨⟨(R u4 Z335 4),Z5179,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1384 91),(R Z7643 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2606,Z3633⟩,⟨⟨(R u68 Z577 68),(R Z5796 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1720,(R u117 Z2781 117),Z3873⟩,⟨⟨Z966,(R Z6194 u30 30),Z966,Z966⟩,(R Z1949 u46 46),Z2946,Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1197 32),Z6935,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2292 u106 106) u124 124),Z3412⟩,⟨⟨(R u68 Z373 68),(R Z5294 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1469 u30 30),Z2666,Z3715⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5845 u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z1788,(R u53 Z2821 53),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),Z6294,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u111 Z2012 111),(R u57 Z3001 57),Z4538⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7165,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R u110 (R (R Z2397 u78 78) u106 106) 110) u112 112),Z3498⟩,⟨⟨(R u65 Z430 65),(R Z5401 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1544,(R Z2717 u124 124),Z3761⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z6006,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,(R u4 Z1828 4),(R Z2885 u64 64),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u117 Z1069 117),Z6394,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2072,(R u57 (R u53 Z3116 53) 57),(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4915 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z6546 u30 30),Z1125,Z1125⟩,(R Z2159 u46 46),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z280 u78 78),(R Z5131 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1338,(R Z7444 u30 30),Z1338,Z1338⟩,(R u121 (R u117 Z2544 117) 121),Z3594⟩,⟨⟨Z546,(R Z5689 u112 112),Z546,Z546⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u117 Z2752 117),Z3833⟩,⟨⟨Z901,Z6114,Z901,Z901⟩,(R u53 Z1879 53),(R u121 Z2932 121),Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5000 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,(R Z6783 u30 30),Z1169,Z1169⟩,Z2239,Z3341⟩,⟨⟨(R u4 Z345 4),(R Z5225 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1390 91),(R Z7647 u30 30),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2611,Z3644⟩,⟨⟨(R u68 Z586 68),(R Z5801 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1735,(R u117 Z2785 117),Z3877⟩,⟨⟨(R u4 Z978 4),Z6234,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u110 Z1965 110),(R u57 Z2950 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1224,Z7070,Z1224,Z1224⟩,(R (R Z2316 u46 46) u47 47),Z3422⟩,⟨⟨Z384,(R Z5356 u112 112),Z384,Z384⟩,Z1475,Z2671,Z3730⟩,⟨⟨(R u14 Z653 14),Z5954,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1802,(R u117 Z2836 117),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R Z6310 u30 30),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2026,(R u57 Z3013 57),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5045 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,(R Z7297 u30 30),Z1288,Z1288⟩,(R u111 Z2438 111),Z3506⟩,⟨⟨(R u14 Z453 14),(R (R Z5548 u106 106) u124 124),(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2726 53),Z3775⟩,⟨⟨(R u1 Z814 1),Z6034,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1836 4),(R u128 Z2900 128),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R Z1098 u30 30),Z6422,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2081 u112 112),(R u121 (R u117 Z3142 117) 121),(R Z4660 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4682 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z6456 u30 30),Z1108,Z1108⟩,(R u57 Z2095 57),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z225,(R (R Z5052 u15 15) u79 79),Z225,Z225⟩,⟨Z1316,(R Z7360 u30 30),Z1316,Z1316⟩,(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3533⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5561,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u32 Z1562 32),(R u53 Z2736 53),Z3784⟩,⟨⟨Z859,Z6054,Z859,Z859⟩,(R u68 Z1853 68),Z2908,Z4142⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4941 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,Z6602,Z1135,Z1135⟩,(R u111 Z2216 111),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z323,(R Z5162 u124 124),Z323,Z323⟩,⟨(R u91 Z1370 91),(R Z7502 u30 30),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2581,Z3615⟩,⟨⟨(R u4 Z557 4),(R Z5755 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u65 Z1689 65),(R u53 Z2758 53),Z3859⟩,⟨⟨Z917,Z6138,Z917,Z917⟩,(R u117 Z1907 117),(R u121 Z2938 121),Z4270⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1179,Z6833,Z1179,Z1179⟩,Z2259,Z3357⟩,⟨⟨(R u4 Z353 4),(R (R Z5274 u106 106) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1407 32),(R Z7739 u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2645,Z3677⟩,⟨⟨Z595,(R Z5808 u124 124),Z595,Z595⟩,(R Z1760 u106 106),(R u53 Z2807 53),Z3882⟩,⟨⟨(R u4 Z989 4),(R Z6254 u30 30),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1977,(R u57 Z2955 57),Z4478⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5032 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1234 u96 96),(R Z7118 u30 30),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u111 (R u110 Z2325 110) 111),Z3430⟩,⟨⟨(R u65 Z415 65),(R Z5383 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1496,Z2690,Z3738⟩,⟨⟨Z758,Z5978,Z758,Z758⟩,Z1814,(R u117 Z2847 117),(R (R (R Z4094 u15 15) u79 79) u112 112)⟩,⟨⟨(R u117 Z1056 117),Z6330,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2044,(R u121 (R u91 Z3041 91) 121),(R Z4622 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4702,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z6474,Z1115,Z1115⟩,(R u121 Z2128 121),(R u128 Z3197 128)⟩,⟨⟨(R u14 Z248 14),Z5065,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1329,Z7400,Z1329,Z1329⟩,Z2472,Z3564⟩,⟨⟨Z493,(R Z5571 u112 112),Z493,Z493⟩,Z1594,(R u117 Z2741 117),Z3801⟩,⟨⟨Z885,Z6074,Z885,Z885⟩,(R u68 Z1860 68),(R u57 Z2921 57),Z4160⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1157,Z6654,Z1157,Z1157⟩,Z2223,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R Z332 u79 79),(R Z5173 u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1375 91),(R Z7592 u30 30),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2600,Z3619⟩,⟨⟨(R u4 Z564 4),(R (R Z5776 u106 106) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u65 Z1703 65),(R u53 Z2762 53),Z3863⟩,⟨⟨(R Z942 u27 27),Z6162,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u117 Z1917 117),(R u121 Z2943 121),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z5014 u15 15) u79 79) u106 106) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1184 32),(R Z6843 u30 30),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3382⟩,⟨⟨(R u68 Z367 68),(R Z5285 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7810,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2660,Z3708⟩,⟨⟨Z645,(R Z5839 u112 112),Z645,Z645⟩,Z1765,(R u53 Z2817 53),(R Z3947 u112 112)⟩,⟨⟨(R u68 Z1004 68),Z6270,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2009,(R u121 Z2981 121),Z4506⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5037 u15 15) u79 79) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R Z7132 u30 30),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u111 Z2336 111),Z3491⟩,⟨⟨(R u65 Z424 65),(R Z5397 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1531,(R Z2714 u124 124),Z3758⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z5992 u30 30),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,(R u4 Z1822 4),(R Z2880 u64 64),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),(R Z6362 u30 30),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2056,(R Z3075 u64 64),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4907 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z6534 u30 30),Z1121,Z1121⟩,Z2145,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z276 u78 78),(R Z5081 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1335,Z7436,Z1335,Z1335⟩,(R u57 (R u53 Z2512 53) 57),Z3589⟩,⟨⟨(R u91 Z522 91),(R Z5677 u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,(R u32 Z1612 32),(R u117 Z2747 117),Z3828⟩,⟨⟨Z895,Z6102,Z895,Z895⟩,Z1865,(R u57 Z2929 57),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4975 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,Z6743,Z1163,Z1163⟩,(R u111 Z2228 111),Z3333⟩,⟨⟨(R u4 Z339 4),Z5183,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1387 91),(R Z7644 u30 30),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2607,Z3637⟩,⟨⟨(R u68 Z580 68),(R Z5797 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1726,(R u117 Z2782 117),Z3874⟩,⟨⟨Z970,Z6202,Z970,Z970⟩,Z1954,(R u57 Z2947 57),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,(R Z6972 u30 30),Z1205,Z1205⟩,(R (R Z2293 u112 112) u124 124),Z3413⟩,⟨⟨(R u68 Z377 68),(R Z5296 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1470 u30 30),Z2667,Z3719⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5846 u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1789,(R u117 Z2833 117),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),Z6298,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u111 Z2014 111),(R u57 Z3002 57),Z4540⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5041 u15 15) u79 79) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7228 u30 30),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R u110 (R Z2398 u78 78) 110) u112 112),Z3501⟩,⟨⟨(R u65 Z431 65),(R Z5402 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1547 u78 78) u96 96),(R Z2718 u124 124),Z3762⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z6010,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,(R u4 Z1831 4),(R u128 Z2890 128),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨Z1070,Z6402,Z1070,Z1070⟩,(R Z2077 u112 112),(R u57 (R u53 Z3122 53) 57),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4921 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z6549 u30 30),Z1126,Z1126⟩,Z2189,(R u128 (R u111 Z3243 111) 128)⟩,⟨⟨Z281,(R Z5148 u106 106),Z281,Z281⟩,⟨Z1339,(R Z7447 u30 30),Z1339,Z1339⟩,(R u121 (R u117 Z2550 117) 121),Z3595⟩,⟨⟨(R u4 Z548 4),(R Z5692 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R u32 (R Z1629 u30 30) 32) u64 64),Z2753,Z3835⟩,⟨⟨Z908,Z6118,Z908,Z908⟩,(R u53 Z1885 53),(R u121 Z2933 121),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5005 u15 15) u79 79) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1172,Z6795,Z1172,Z1172⟩,Z2243,Z3351⟩,⟨⟨(R u4 Z346 4),(R Z5228 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1391 91),(R Z7650 u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2613,Z3647⟩,⟨⟨(R u68 Z587 68),Z5802,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1736,(R u117 Z2786 117),Z3878⟩,⟨⟨(R u4 Z980 4),Z6238,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1966,(R u57 Z2951 57),Z4398⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5027 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),(R Z7072 u30 30),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2318 u46 46) u47 47),Z3424⟩,⟨⟨Z387,(R Z5360 u124 124),Z387,Z387⟩,Z1476,Z2672,Z3732⟩,⟨⟨(R u14 Z654 14),Z5958,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1803,(R u117 Z2843 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R Z6312 u30 30),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2030,(R u121 Z3036 121),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5047 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1290,(R Z7333 u30 30),Z1290,Z1290⟩,(R u111 Z2439 111),Z3527⟩,⟨⟨(R u14 Z459 14),Z5551,(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2728 53),Z3776⟩,⟨⟨(R u65 Z840 65),Z6038,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1837 4),(R u128 Z2902 128),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R Z1100 u30 30),Z6426,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2082 u112 112),(R u121 (R u117 Z3148 117) 121),(R Z4670 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19626 ok19626)
