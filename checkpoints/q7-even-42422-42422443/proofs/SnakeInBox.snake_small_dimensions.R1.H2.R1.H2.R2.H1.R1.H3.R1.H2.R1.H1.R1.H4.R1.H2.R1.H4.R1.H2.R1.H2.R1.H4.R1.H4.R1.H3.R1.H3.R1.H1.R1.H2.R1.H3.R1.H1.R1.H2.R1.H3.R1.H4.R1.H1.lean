import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s41116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 720660606801412122) (lf 90117)) (node (lf 7046897705) (lf 126451891093509) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1008923970718318646) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 6789122472035066576908) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7010591498306157215776) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1135001672419491884) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223377) (lf 1035940071326990412) (lf 6510223377) (lf 6510223377)) (node (lf 8523735143) (lf 8559964868217642598414) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 918833289090400308) (lf 1044931877553012784) (lf 810731505810817156)) (node (lf 34638441930791) (lf 8043699246124900122670) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 9298140914424935563348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528440164409) (lf 7010438369321756573716) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2214813719) (lf 112158239719429) (lf 127558248792168) (lf 2214813719)) (node (lf 12819308721) (lf 9298077846437966217268) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956382669815962) (lf 138000520937520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 6789095455934860443670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3211609) (lf 7010555466210603302938) (lf 1597603)) (node (lf 3959808043) (lf 783720896786710572) (lf 3959808043) (lf 3959808043)) (node (lf 981896882577490058) (lf 139646433427510) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1108016365720617126) (lf 7674638245168773726220) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5301739535) (lf 810742499852582956) (lf 8560145022098342395936) (lf 5301739535)) (node (lf 3288719405) (lf 8486484153190006341676) (lf 3288719405) (lf 3288719405)) (node (lf 6107586627) (lf 9371909871923351961676) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 6789122473134578204686) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1135006071204577332) (lf 999903583229427768) (lf 2214797335)) (node (lf 66524279136281) (lf 8265096203806836424750) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068439) (lf 1008923972329013334) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 6493974571253223391252) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 138547525812302) (lf 270361) (lf 270361)) (node (lf 945866985711370435) (lf 963869284357554228) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202833862875) (lf 120960238510160) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309861) (lf 7674566193072293806102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3539297) (lf 7674701303260138422298) (lf 1237127)) (node (lf 33538124849165) (lf 9297969755648862617644) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 102262635085882) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 990896381021896716) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 1035922479140667399) (lf 855774093315112996) (lf 3288604689)) (node (lf 3959840787) (lf 810743595673223214) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 963886874261880910) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 792711603769704462) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 123154362794038) (lf 120959432949820) (lf 12416458905)) (node (lf 1126004372998078634) (lf 1008901982096457774) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769369) (lf 1135026961187274842) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783983) (lf 990883187419037716) (lf 17114783983) (lf 17114783983))) (node (node (lf 10773132748219717271556) (lf 1008923970718318597) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212113) (lf 6124985642184786214924) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 7674638250666331865110) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3506545) (lf 1044957169676255258) (lf 1646737)) (node (lf 1062944631225090188) (lf 8486340038001930223660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 9298140900131284402234) (lf 43435743043599) (lf 43435743043599)) (node (lf 893005) (lf 7674512145478718750734) (lf 893005) (lf 893005))) (node (node (lf 10134659219) (lf 954858787440328750) (lf 120957419618342) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1035923578652377134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 1135030259721961550) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443416757) (lf 7969849201842958352398) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983751221386) (lf 102262634921989) (lf 990910678028714046) (lf 981886983751221386)) (node (lf 1564735) (lf 7527109350565335220276) (lf 1564735) (lf 1564735)) (node (lf 1558312547387064346) (lf 138003474399246) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3449251) (lf 972858889278554132) (lf 3449251) (lf 3449251))) (node (node (lf 127005338443943) (lf 119855828107354) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 1135019264605519926) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 7674521151578461880332) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 990896381692985366) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7674566195271317061658) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144040758250029158) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1144031961552699446) (lf 5302231115) (lf 5302231115)) (node (lf 135805726957799) (lf 7969714092754625363980) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5167751181) (lf 3473789) (lf 999900283083882528) (lf 5167751181)) (node (lf 96218744414351) (lf 8265096202707324796972) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 7896161338824648720460) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523735087) (lf 6789095451536813932558) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087250813060) (lf 963869285229969460) (lf 7674728336952530599984) (lf 954862087250813060)) (node (lf 30239992635415) (lf 9298077843139431333934) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 9298167936022699835476) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 999881590580625428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128791) (lf 1144026464464650316) (lf 4228128791) (lf 4228128791)) (node (lf 1564833) (lf 1008905279020580916) (lf 1564833) (lf 1564833)) (node (lf 121510733455565) (lf 972878681226281016) (lf 121510733455565) (lf 121510733455565)) (node (lf 3391773) (lf 7305604289999667413014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 303109) (lf 3391835) (lf 828746997858500634) (lf 303109)) (node (lf 12550774955) (lf 8043564137036567134252) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 7896125300132025040954) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032745) (lf 7010591487311040937996) (lf 8121032745) (lf 8121032745))) (node (node (lf 783705509597364358) (lf 918828887084204039) (lf 990906277968871456) (lf 783705509597364358)) (node (lf 3288702993) (lf 8486511174787770613804) (lf 3288702993) (lf 3288702993)) (node (lf 14295916739) (lf 9298140910026889052236) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 7305631307199385174030) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 112155286749189) (lf 999913478834225208) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 8043744282121173909550) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 9298194958719975735382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065690684) (lf 7674566191972782178324) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15100813457) (lf 981901275925528660) (lf 15100813457) (lf 15100813457)) (node (lf 11953868501719538221060) (lf 981883682867068980) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1144037465621479638) (lf 5460875833932270125068) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3457383) (lf 8560145018799807512602) (lf 598057)) (node (lf 90673421238057828838834188) (lf 94563234922540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8265096210403906191418) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 7969930265536739541004) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 1135001673023848492) (lf 7969930278730879074340) (lf 10805715087)) (node (lf 12550824099) (lf 8264952088618760306734) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 1135023662652096590) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 999895883829346318) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 138547391594550) (lf 120960775290940) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1135002771931463726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509781) (lf 9298194964217533874272) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114718399) (lf 990888684977258516) (lf 17114718399) (lf 17114718399))) (node (node (lf 11611185315) (lf 117655797940229) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 981886979388424246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 7010429357724455305228) (lf 15101321433) (lf 15101321433)) (node (lf 3211577) (lf 7010591492808599076886) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 6789149504627947126816) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 918828887218683948) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758518798) (lf 9298167921729048674362) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315497005) (lf 5903633721598635327502) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 1008901980485435397) (lf 999917875672842278) (lf 10403111059)) (node (lf 101716973625493) (lf 7527109347266800336942) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 138546787582030) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 990900779202691086) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911067) (lf 1144016568860000314) (lf 8560226106682844512324) (lf 4093911067)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 122610379350227) (lf 972858890016981012) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178761) (lf 7674701299961603538964) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 1135026961925505114) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 119852807864374) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 5903651734897633214476) (lf 843875) (lf 843875)) (node (lf 3260741) (lf 990900779739562006) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 8560009910810986151962) (lf 1138823)) (node (lf 12416589993) (lf 138547525812344) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1144034160575987766) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288167) (lf 738667308729532428) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3383707) (lf 972865486348320800) (lf 112711552868493)) (node (lf 131404458745999) (lf 9371900847131911159852) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 954875279242330188) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 7305604285601620901902) (lf 17114718383) (lf 17114718383))) (node (node (lf 118207768879251) (lf 1008905279020367879) (lf 999913478297354288) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 981880382318821422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 1135023662652391508) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 693635710502256660) (lf 1024123) (lf 1024123))) (node (node (lf 4228079631) (lf 117656804573262) (lf 4228079631) (lf 4228079631)) (node (lf 104465954111648) (lf 7896161325630509187124) (lf 104465954111648) (lf 104465954111648)) (node (lf 139103322218709) (lf 118753900298300) (lf 139103322218709) (lf 139103322218709)) (node (lf 3522845) (lf 999883789738131478) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1351813) (lf 3539291) (lf 999900282681229338) (lf 1351813)) (node (lf 11745452171) (lf 9371729710346070769708) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 918836586618650682) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909421) (lf 855760899175579660) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 963864887183458348) (lf 122060555943968) (lf 1187857)) (node (lf 11879702673) (lf 9298194935630231552044) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 999887087736193038) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 9060335670) (lf 1044957171689521208) (lf 5973155865)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 9372081014206750490710) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 8560009907512451268628) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11208532131) (lf 1035944469373550597) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 1008905280631341108) (lf 13758931139) (lf 13758931139)) (node (lf 1843297) (lf 639588116927201292) (lf 1843297) (lf 1843297)) (node (lf 3440943) (lf 999889287296352278) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3457387) (lf 999907979262738458) (lf 1384583)) (node (lf 97318390243469) (lf 1008900880973873196) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 9371900854828492554298) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 999917873928011788) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 990888686185218086) (lf 11879456909)) (node (lf 31339638579221) (lf 9371756733043346669614) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 1135024762163740750) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566549) (lf 990893082621181966) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107389979) (lf 918836587491065914) (lf 127558247841852) (lf 6107389979)) (node (lf 4094124077) (lf 98961281433652) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905638600) (lf 9372081019704308629600) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089213) (lf 7674674278363839266836) (lf 2089213) (lf 2089213))) (node (node (lf 12148088997) (lf 1135024762902249558) (lf 12148088997) (lf 12148088997)) (node (lf 127008023044291) (lf 1144016568389681206) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321377) (lf 999880490532110348) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 999900282412793878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3375481) (lf 990883188224344096) (lf 10403029131)) (node (lf 34637770743847) (lf 8265060173910305767468) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 9371981919621785370682) (lf 5436465229) (lf 5436465229)) (node (lf 16980484301) (lf 675618013457858574) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161240211) (lf 1035923580733145134) (lf 8560118009296671146032) (lf 14161240211)) (node (lf 1098979476296319140) (lf 8043618181331607306286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 8265105231896812109908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 990910674807488526) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764557) (lf 954875280114745420) (lf 122060556255302) (lf 2214764557)) (node (lf 69823216672815) (lf 9371783757939645825076) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733439131) (lf 138003608682518) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 999913476418306068) (lf 3293449) (lf 3293449))) (node (node (lf 2751782949) (lf 1035951066443415557) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 139646433083446) (lf 13490512069) (lf 13490512069)) (node (lf 16443580581) (lf 7010456379322219577356) (lf 16443580581) (lf 16443580581)) (node (lf 3260743) (lf 990910675344359446) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 990883187821690906) (lf 1335435)) (node (lf 3154485291) (lf 139647037456504) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1144037459110920246) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365787996358) (lf 747674507984289804) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 918828891447050372) (lf 3506559) (lf 7674701306558673305632) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 963864886311043116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933395) (lf 8265105227498765598796) (lf 5704933395) (lf 5704933395)) (node (lf 1657385143260479568) (lf 999883789201260558) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117657945956486) (lf 98964972961844) (lf 120958627577912) (lf 117657945956486)) (node (lf 31339772813353) (lf 1135002771931119662) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631447) (lf 981902374564741206) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 999883789603913748) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580436119566) (lf 8053702661) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14161584323) (lf 954862085102796852) (lf 14161584323) (lf 14161584323)) (node (lf 1135030266232520908) (lf 120959030550590) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3522847) (lf 720658407778156566) (lf 3522847) (lf 3522847)))) (node (node (node (lf 188423) (lf 3440993) (lf 120956614311962) (lf 188423)) (node (lf 1417261) (lf 7896017206044386557996) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 963872580610670650) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 120955674787852) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 1008900880973791237) (lf 792723698397610020) (lf 5435957263)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9371981929517390020684) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 747675607495917582) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 119855693643830) (lf 122058541875260) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 981880384332185646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 9371954915616207143002) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884832141374) (lf 990882087907393556) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013854883) (lf 1135023663256404052) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 9298194940028278063156) (lf 14295834821) (lf 14295834821)) (node (lf 193520556703776) (lf 999877191997177868) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309873) (lf 990883187553255446) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3408241) (lf 990910675612794906) (lf 1384581)) (node (lf 792728653582860428) (lf 7527109346167288709164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 9371909862027747311674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 6124985643284297842702) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 918829986595848197) (lf 990893084231794726) (lf 14027202705)) (node (lf 33538661720085) (lf 954858784151748654) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237829) (lf 1135026961187029070) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549845) (lf 120955809005582) (lf 16980549845) (lf 16980549845))) (node (node (lf 102264984453258) (lf 981886982408585274) (lf 999907981678657598) (lf 102264984453258)) (node (lf 68723570810925) (lf 1008905279020384308) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627771322520) (lf 855760901658624012) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 1008926172358901850) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575462789254) (lf 981896874993221686) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15101305041) (lf 6124994649384040972300) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 122055857504278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 7674638256163890004000) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 9371864818334892130348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 954875276826361932) (lf 5436448841) (lf 5436448841)) (node (lf 909415) (lf 7674521152677973508110) (lf 909415) (lf 909415))) (node (node (lf 5704687637) (lf 1135002772669693998) (lf 936845484885508144) (lf 5704687637)) (node (lf 1098979476296204436) (lf 9371783754641110941742) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106587207) (lf 9371909876321398472788) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 1044957168870948878) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279039888104259596) (lf 981896878013235276) (lf 122060556337232) (lf 1279039888104259596)) (node (lf 17114325179) (lf 8043699249423435006004) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 972865487086747680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 1044957169273602068) (lf 3178773) (lf 3178773))) (node (node (lf 3288670245) (lf 123154362990688) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1035944469373550646) (lf 14027399365) (lf 14027399365)) (node (lf 129757942939812) (lf 999883789067042828) (lf 129757942939812) (lf 129757942939812)) (node (lf 3391821) (lf 1044957169407819798) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 7010483408616565243930) (lf 90119)) (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1035945568885194806) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 720652910220017676) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3391869) (lf 7674674284960909033504) (lf 1155085)) (node (lf 97318524477583) (lf 1144008871808450604) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 112158239735884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 5903651735997144842254) (lf 7449927759) (lf 7449927759))) (node (node (lf 954846693886673028) (lf 98964972617780) (lf 7674701315354766327856) (lf 954846693886673028)) (node (lf 34638441930775) (lf 8265060175009817395246) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713690646) (lf 9371927890719907987540) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528306077785) (lf 7674521155976508391444) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214813711) (lf 112159112495180) (lf 2214813711) (lf 2214813711)) (node (lf 12819308705) (lf 9371864822732938641460) (lf 12819308705) (lf 12819308705)) (node (lf 123709890978005) (lf 855780692867924016) (lf 123709890978005) (lf 123709890978005)) (node (lf 3211543) (lf 693636810013884438) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7674638252865355120666) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 7527055302971760164908) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 1144052852273938486) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 990888684440387596) (lf 1908841) (lf 1908841))) (node (node (lf 5301723147) (lf 94566925910060) (lf 990899680899006496) (lf 5301723147)) (node (lf 3288719401) (lf 981879284820557868) (lf 3288719401) (lf 3288719401)) (node (lf 6107586579) (lf 8265123241897275113548) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 720654009731645454) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 990899682509619256) (lf 3825410071)) (node (lf 66524279119913) (lf 954858786567913518) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 9298167937122211463254) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 6789122476433113088020) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 794657) (lf 139646903238734) (lf 794657) (lf 794657)) (node (lf 1613893) (lf 9298122882434240004148) (lf 1613893) (lf 1613893)) (node (lf 140202833862871) (lf 120960238706768) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375405) (lf 7969714098252183502870) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3359079) (lf 7969849208440028119066) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 9371756731943835041836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 1135009369000886330) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 999903580276637708) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 94566053412869) (lf 936838887815741476) (lf 5436088337)) (node (lf 12550840499) (lf 7822230230848925761582) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 981901273039798350) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 7010555459613533536270) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 126450682740741) (lf 972891874627551292) (lf 14563942553)) (node (lf 1126004372998078618) (lf 9298167915131978907694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103971162662587912732344344) (lf 1144034160576233562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783967) (lf 6789194534027151147028) (lf 17114783967) (lf 17114783967))) (node (node (lf 10773132750418941878276) (lf 1008923970718318599) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 56630687948871) (lf 918836583665713206) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321437) (lf 6493920523659648335884) (lf 15101321437) (lf 15101321437)) (node (lf 3359031) (lf 990888685111476246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384601) (lf 3539313) (lf 6789140497428692369440) (lf 1384601)) (node (lf 1062946280693858444) (lf 837764096744439852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322920481182758551622) (lf 9371927876426256826426) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 892973) (lf 990873291411587086) (lf 892973) (lf 892973))) (node (node (lf 10403094675) (lf 963865986695086126) (lf 7969849215037097885734) (lf 10403094675)) (node (lf 101716973740197) (lf 95665565122606) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1144037459110920270) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 990896381156114446) (lf 2023543) (lf 2023543))) (node (node (lf 981886983751221386) (lf 102263507845178) (lf 999917877283455038) (lf 981886983751221386)) (node (lf 34638576148527) (lf 837768491972378676) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558312547386998810) (lf 122055320952846) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3482023) (lf 120956211658772) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427555) (lf 1135026961187028997) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1144026463994478646) (lf 7047028807) (lf 7047028807)) (node (lf 15101272225) (lf 7969669056758351577100) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 999903580947726358) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 7969714100451206758426) (lf 1138821)) (node (lf 11879653541) (lf 138546787581957) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 1008926169741606966) (lf 5167996995) (lf 5167996995)) (node (lf 131407277777095) (lf 990879888347234316) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 855771894291857440) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 8486457131592242069548) (lf 105015105904783) (lf 105015105904783)) (node (lf 123159329734800) (lf 8043735291414593568844) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449731119) (lf 693632411967373326) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 981883683739484212) (lf 7969876242132420296752) (lf 1237015)) (node (lf 34638307581975) (lf 9371864819434403758126) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 9371954912317672259668) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164280) (lf 5903651739295679725588) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128783) (lf 1144026464598868044) (lf 4228128783) (lf 4228128783)) (node (lf 1515697) (lf 98964100202548) (lf 1515697) (lf 1515697)) (node (lf 139103053766869) (lf 972878682836893752) (lf 139103053766869) (lf 139103053766869)) (node (lf 3440925) (lf 7674539171474529533974) (lf 3440925) (lf 3440925)))) (node (node (node (lf 565253) (lf 3440987) (lf 7010591495007622332442) (lf 565253)) (node (lf 11611234443) (lf 8264925065921484406828) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 8043699252721969889338) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638257865) (lf 7231952416195958210572) (lf 15638257865) (lf 15638257865))) (node (node (lf 79174434898054) (lf 94566926106668) (lf 999913477223612448) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 1008900882584829996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 9371927886321861476428) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 7674566188674247294990) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 112159112134710) (lf 990910677626060856) (lf 5972893717)) (node (lf 12416622761) (lf 8265105211006091182126) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 9371981935014948159574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 7969714097152671875092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 981901276059746388) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953868503918762827780) (lf 9298140896832749518900) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 139653010940122) (lf 5903597691702104670220) (lf 139653010940122) (lf 139653010940122)) (node (lf 3522861) (lf 6789140491931134230550) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 990899680496353306) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 954857684640120876) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 8486457139288823463994) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 990906276626694156) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 999913477492047908) (lf 11879456911)) (node (lf 12550824083) (lf 8486313017503677579310) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 1144030862041055310) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389599349) (lf 828740400788733966) (lf 8389599349) (lf 8389599349))) (node (node (lf 483355) (lf 138547525812278) (lf 122060286918716) (lf 483355)) (node (lf 33539064504365) (lf 1144009971320422446) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441764553) (lf 9371981940512506298464) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114587327) (lf 999895884231999508) (lf 17114587327) (lf 17114587327))) (node (node (lf 12148056227) (lf 117656670634070) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 1008908577555300406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 7231790286609372577804) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227961) (lf 7674674279463350894614) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138699) (lf 3506547) (lf 747685503100567584) (lf 1138699)) (node (lf 34637904994343) (lf 7822338316140471222316) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 9371954898024021098554) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2072813) (lf 6124994650483552600078) (lf 2072813) (lf 2072813))) (node (node (lf 12013723795) (lf 1008901982968873006) (lf 122060555993126) (lf 12013723795)) (node (lf 134702591025317) (lf 837765193437495342) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 139646433427534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 999907978457432078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111373) (lf 112159112151116) (lf 8560262135479863541828) (lf 1812111373)) (node (lf 69823216705583) (lf 8486340042399976734772) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350219) (lf 120956211978260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 990896381558767636) (lf 3211529) (lf 3211529))) (node (node (lf 1035923583082487942) (lf 1144034161046044762) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 123151745400886) (lf 5973352521) (lf 5973352521)) (node (lf 15906709701) (lf 6493947545257412608012) (lf 15906709701) (lf 15906709701)) (node (lf 3342661) (lf 999907978994302998) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 738675005310926874) (lf 1204359)) (node (lf 15637815465) (lf 139646433427461) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 1035951066443415606) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 7674584201973245181964) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 3408255) (lf 120957016965152) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 8043744281021662281772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 7674539167076483022862) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83573018345606) (lf 1008905281637974068) (lf 999917876343930928) (lf 83573018345606)) (node (lf 93696104730989123407757334) (lf 1008901980485697582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1144030862041350228) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 7010456383720266088468) (lf 1040507) (lf 1040507))) (node (node (lf 4228046863) (lf 123154228576334) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 8043735278220454035508) (lf 4765294659) (lf 4765294659)) (node (lf 139103053717709) (lf 14764761148) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359007) (lf 6125039690877872898070) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3318163) (lf 855768595756974106) (lf 1613957)) (node (lf 12550758563) (lf 6862999537914772619308) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 9298077849736501100602) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893027) (lf 882782497342455820) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 981879282806915077) (lf 1044956070567280672) (lf 1140973581)) (node (lf 11879686313) (lf 9371981911925203976236) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8560009904213916385294) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 116557158711350) (lf 936853181466918972) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 9371909855430677545006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 8486511200076538052698) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 116556286296069) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 9298167918430513791028) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 7010402336126691033100) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 6789149499130388987926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3539307) (lf 7969930273233320935450) (lf 1646727)) (node (lf 130304007577765) (lf 94566053494828) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 8265105217603160948794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 122060555780108) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 95666437537838) (lf 999895885439959078) (lf 14026940557)) (node (lf 33538930286629) (lf 837765192095285294) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 1144031961552699470) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566517) (lf 999900281875922958) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107389979) (lf 102263507501114) (lf 7674728344649111994430) (lf 6107389979)) (node (lf 68723570860077) (lf 954862082686631988) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905638552) (lf 1135033558257041510) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2089185) (lf 7969822183543728963604) (lf 2089185) (lf 2089185))) (node (node (lf 12148121765) (lf 1144031962022789206) (lf 12148121765) (lf 12148121765)) (node (lf 963880284776317062) (lf 112155421147190) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709890961617) (lf 8559955859918876213260) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 855766396733718550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476770955) (lf 3408249) (lf 6789194540624220913696) (lf 11476770955)) (node (lf 34637770711055) (lf 8486421102795223040044) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 1135009369001230394) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 7010438366023221690382) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 95665565057029) (lf 855780690384879664) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 8264979110216524578862) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 8486466160781729382484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 999917874062229518) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911061) (lf 963882479369502796) (lf 990910679236673616) (lf 4093911061)) (node (lf 8523341879) (lf 918833285265195060) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 972862188551864346) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 999917874464882708) (lf 3326217) (lf 3326217))) (node (node (lf 3288670247) (lf 123153356161029) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 963886874261880886) (lf 14027399367) (lf 14027399367)) (node (lf 15637979301) (lf 7674539165976971395084) (lf 15637979301) (lf 15637979301)) (node (lf 3293511) (lf 999917874599100438) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 999890387076431898) (lf 1597579)) (node (lf 3020251171) (lf 1144052852743716988) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 1135033558256894006) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365787996326) (lf 7010510422517748121612) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 918828891648401540) (lf 3539327) (lf 7969849211738563002400) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 9298122878036193493036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 1657385143260479536) (lf 8559982882616152113166) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117657878806662) (lf 98964099989511) (lf 122058139205688) (lf 117657878806662)) (node (lf 31339772813337) (lf 1144009971320078382) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 9298140915524447191126) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8559982885914686996500) (lf 2089211) (lf 2089211))) (node (node (lf 1288063580436086798) (lf 8926462030) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13624729795) (lf 9298113875234985246772) (lf 13624729795) (lf 13624729795)) (node (lf 1135028616763703500) (lf 138003474792510) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3195173) (lf 7010483406417541988374) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3473761) (lf 122056125939738) (lf 319495)) (node (lf 33538393350181) (lf 8043591158634331406380) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 981886979388588090) (lf 121509793849541) (lf 121509793849541)) (node (lf 909387) (lf 122055186415628) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 1008900883457245228) (lf 7674638258362913259556) (lf 2214731789)) (node (lf 3691421747) (lf 810743594062610478) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 1135019264605880396) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 7674593210272011567118) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 123151745204229) (lf 1044939574134423612) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 9298140893534214635566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769429) (lf 1035947769116541018) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884832075838) (lf 6494001592850987663380) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 801734203301724323) (lf 1135023663390621780) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14295867589) (lf 9371981916323250487348) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401054597152) (lf 5682263784414951669772) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375413) (lf 999890386807996438) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3441009) (lf 999917874867535898) (lf 1646725)) (node (lf 1062946280693907620) (lf 837764093925867564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 8265123232001670463546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126030764565676202) (lf 6493920524759159963662) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 7674638256168252850316) (lf 918829990421299246) (lf 8560118003799113007142) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 963865983540707374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 1144034160575987790) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549813) (lf 122055320633358) (lf 16980549813) (lf 16980549813))) (node (node (lf 119857170497674) (lf 1008908577555300357) (lf 7969930293024530235454) (lf 119857170497674)) (node (lf 8389107765) (lf 98964100005940) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 936825694951440396) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 855765297222090772) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199971) (lf 1035947767908483077) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 1008918473160097846) (lf 1646665) (lf 1646665)) (node (lf 123709890896033) (lf 6789077436038792790028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 1044917583901851670) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 990888685782564896) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 981879282807193644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 963882476215320652) (lf 6510223437) (lf 6510223437)) (node (lf 1040495) (lf 7969669057857863204878) (lf 1040495) (lf 1040495))) (node (node (lf 83418980840614172431630340) (lf 1144009971790233646) (lf 972874282441343024) (lf 83418980840614172431630340)) (node (lf 34638441930803) (lf 918829986730311726) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 5903633724897170210836) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279055281669750804) (lf 1008918475643289676) (lf 1044957173300133968) (lf 1279055281669750804)) (node (lf 17114325167) (lf 8265060178308352278580) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 120957017284640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 5903651740395191353366) (lf 3195157) (lf 3195157))) (node (node (lf 3825541157) (lf 1135030260326170720) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 116556286296118) (lf 14564270277) (lf 14564270277)) (node (lf 134155989450916) (lf 8559982881516640485388) (lf 134155989450916) (lf 134155989450916)) (node (lf 3440973) (lf 6125039693076896153626) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548875) (lf 3408207) (lf 7231844337501482516506) (lf 548875)) (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 117655797940278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798886) (lf 7010483400919983849484) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020005387) (lf 3416479) (lf 7969822190140798730272) (lf 3020005387)) (node (lf 131403519221903) (lf 7896161321232462676012) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329734856) (lf 1135019264605536332) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449927727) (lf 6125012664882062114830) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230218758660702340) (lf 98965106835508) (lf 990896383437815856) (lf 7822230218758660702340)) (node (lf 65425170178103) (lf 8486421103894734667822) (lf 65425170178103) (lf 65425170178103)) (node (lf 12618104419007622332438) (lf 8486511196778003169364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528305946681) (lf 7969669061156398088212) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128795) (lf 1135019265209892940) (lf 4228128795) (lf 4228128795)) (node (lf 1564857) (lf 954862082686828596) (lf 1564857) (lf 1564857)) (node (lf 123709890977997) (lf 936845486160740400) (lf 123709890977997) (lf 123709890977997)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3277145) (lf 990888685379911706) (lf 106501)) (node (lf 11745468587) (lf 7822203208151649861676) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 918836583800078394) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032807) (lf 999895883695128588) (lf 8121032807) (lf 8121032807))) (node (node (lf 5301985295) (lf 837764097616855084) (lf 990900780410650656) (lf 5301985295)) (node (lf 3288719377) (lf 9298140892434703007788) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 8486484170782192386124) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 7010483402019495477262) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1144013270459334708) (lf 990900782021263416) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 9298113871936450363438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571270) (lf 9371954913417183887446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 720657308266528788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830169) (lf 139647037456462) (lf 6509830169) (lf 6509830169)) (node (lf 97926090784102505085681668) (lf 9371909858729212428340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612375) (lf 120960775381080) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391789) (lf 990879889018322966) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3408231) (lf 990896381961420826) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 837764092583657516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 1144016568389845050) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133264657432618) (lf 7969876222341210996748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 94566926450732) (lf 120957285400612) (lf 5436219409)) (node (lf 12148170915) (lf 7896017207143898185774) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 1008922871206674510) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 7674638246268285353998) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 8926462006) (lf 120960238354492) (lf 14564139161)) (node (lf 1126004372998013082) (lf 9371954891426951331886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103972048106303450790821912) (lf 9372081016405773746266) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783935) (lf 792714902304587796) (lf 17114783935) (lf 17114783935))) (node (node (lf 95119098552483) (lf 1008923973335646294) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 102259816349750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212065) (lf 6789068428839538032652) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 999895884366217238) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646745) (lf 3359091) (lf 738678303845810208) (lf 1646745)) (node (lf 1433647) (lf 9297996777246626889772) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 8486511182484352008250) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501005) (lf 999880490666328078) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 963865986829303854) (lf 990896382766727206) (lf 12013707411)) (node (lf 101716973740181) (lf 1135002771930923054) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 126451891093582) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 999903580410855438) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813717) (lf 1135009369605242938) (lf 122060556189758) (lf 2214813717)) (node (lf 4228341815) (lf 7822257255745224917044) (lf 4228341815) (lf 4228341815)) (node (lf 12765696388194831515674) (lf 81370504724500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 122055723286548) (lf 3514795) (lf 3514795))) (node (node (lf 783718705347707014) (lf 1135026961791287386) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 116553870327862) (lf 5436416069) (lf 5436416069)) (node (lf 15101206689) (lf 990874390789013516) (lf 15101206689) (lf 15101206689)) (node (lf 3178821) (lf 990899680227917846) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 990879889286758426) (lf 1204357)) (node (lf 12416524453) (lf 138547391594616) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 119854821228598) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777063) (lf 999887087601975308) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112709673787531) (lf 3539325) (lf 882793492458733600) (lf 112709673787531)) (node (lf 105015105872015) (lf 954857687056285740) (lf 105015105872015) (lf 105015105872015)) (node (lf 123159329702032) (lf 8265096220299510841420) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114718439) (lf 7010456380421731205134) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 1008905279020367877) (lf 7969930285327948841008) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 954858784151945262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1035944470581657684) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466033208) (lf 6493947549655459119124) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812127759) (lf 116557292929102) (lf 1812127759) (lf 1812127759)) (node (lf 1515681) (lf 1135006070466002996) (lf 1515681) (lf 1515681)) (node (lf 139103053766861) (lf 114355853721660) (lf 139103053766861) (lf 139103053766861)) (node (lf 3473693) (lf 7969687076654419230742) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155205) (lf 3473755) (lf 7674674281662374150170) (lf 1155205)) (node (lf 11745452195) (lf 783720901215895596) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 8265060181606887161914) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257833) (lf 7674674273965792755724) (lf 15638257833) (lf 15638257833))) (node (node (lf 95667176464518) (lf 94567060324396) (lf 990910676015448096) (lf 95667176464518)) (node (lf 11879702701) (lf 9298167914032467279916) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 8486511192379956658252) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7969714093854136991758) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 112155286749191) (lf 999917876880801848) (lf 3825475609)) (node (lf 12416622745) (lf 8486466139891008454702) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 1135024762164019286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 990879888884105236) (lf 16980549853) (lf 16980549853))) (node (node (lf 2617548835) (lf 1008922873689800788) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 9371927873127721943092) (lf 13490495683) (lf 13490495683)) (node (lf 139653010940118) (lf 6124958620587021942796) (lf 139653010940118) (lf 139653010940118)) (node (lf 3359023) (lf 738672806287671318) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187975) (lf 3391851) (lf 999906879751094298) (lf 1187975)) (node (lf 97318390292621) (lf 963864884029079596) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 954865383637680186) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 999913475881435148) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 1144008871808172039) (lf 6789194543922755797030) (lf 14026940559)) (node (lf 837768498751226002) (lf 810743598491795502) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510599237843) (lf 1008923970718318670) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131093) (lf 7010591488410552565774) (lf 8121131093) (lf 8121131093))) (node (node (lf 745499) (lf 139646903238710) (lf 14899970108) (lf 745499)) (node (lf 4094124085) (lf 9372080992216517935150) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764505) (lf 1135030259722158176) (lf 119311441764505) (lf 119311441764505)) (node (lf 9408965512754617893054) (lf 828743699323617300) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 117656804851798) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497987) (lf 102262634922038) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101321425) (lf 7674512144379207122956) (lf 15101321425) (lf 15101321425)) (node (lf 3277113) (lf 7969822184643240591382) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006739467) (lf 3539315) (lf 7010510433512864399392) (lf 1006739467)) (node (lf 26941189316623) (lf 7896125292435443646508) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1035930176930496570) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 6493929531958414721038) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 1008901983103090734) (lf 828759092486406192) (lf 14161207443)) (node (lf 134702591025301) (lf 7822257252446690033710) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 1144052852273938510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800679) (lf 990906276760911886) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093861909) (lf 112155421147143) (lf 990906280519008326) (lf 4093861909)) (node (lf 8523341883) (lf 837768494790950964) (lf 8523341883) (lf 8523341883)) (node (lf 122610379350171) (lf 122055723606036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 999903580813508628) (lf 3227913) (lf 3227913))) (node (node (lf 1035923583015338118) (lf 1144034160575987719) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 8053702710) (lf 7047094345) (lf 7047094345)) (node (lf 15906709669) (lf 6789095450437302304780) (lf 15906709669) (lf 15906709669)) (node (lf 3162439) (lf 990906277297782806) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 6494001596149522546714) (lf 1597575)) (node (lf 15637881001) (lf 139646903238776) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 123153356161078) (lf 6107521035) (lf 6107521035)) (node (lf 135805726941351) (lf 999889286625263628) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918813498284261508) (lf 3441023) (lf 122056528592928) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 8265105209906579554348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 9371900864724097204300) (lf 6107603027) (lf 6107603027)) (node (lf 7315529777) (lf 7969687072256372719630) (lf 7315529777) (lf 7315529777))) (node (node (lf 963853893275631750) (lf 1035926877187244037) (lf 855785088431390776) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1035923578652573742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 9372081013107238862932) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 7674539170375017906196) (lf 1007707) (lf 1007707))) (node (node (lf 1288047087359016974) (lf 123154362794062) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 13356277955) (lf 8265096207105371308084) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197329612) (lf 936853182742134846) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3408159) (lf 6493974572352735019030) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3375457) (lf 936833390257602586) (lf 1105927)) (node (lf 12550758539) (lf 7527082324569524437036) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 9371864826031473524794) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893003) (lf 936825693676208140) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 981879285692973100) (lf 1044957170078908448) (lf 2214731791)) (node (lf 11879686289) (lf 1135001672419835948) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1035940072535146572) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 738668408241160206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 116557292929078) (lf 972881979022753852) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 8265123225404600696878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 1008926171352268890) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832141422) (lf 738671706776043540) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013838499) (lf 116557159006292) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 9371954894725486215220) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556769360) (lf 7674485122781442850828) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211569) (lf 747680005542428694) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3285391) (lf 990906277566218266) (lf 1187973)) (node (lf 130304007577741) (lf 1135001672419295276) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 963872582892437562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 1044956069225103372) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 95666571755566) (lf 8560081975002093977638) (lf 11879587985)) (node (lf 33538930286613) (lf 918829986595913774) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 1008926169741606990) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 855761998687207438) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073868947) (lf 954865384510095418) (lf 999906882167013438) (lf 120409073868947)) (node (lf 8389107771) (lf 963869282075590708) (lf 8389107771) (lf 8389107771)) (node (lf 977398781112287384) (lf 9372081023002843512934) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2072801) (lf 990893083023835156) (lf 2072801) (lf 2072801))) (node (node (lf 6641602578041397330052) (lf 1144031962157006934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 954875276826345526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101305049) (lf 5682272791614206427148) (lf 15101305049) (lf 15101305049)) (node (lf 3440955) (lf 936831191234347030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 792721499374354464) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 918828890037256236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465225) (lf 1144016568390189114) (lf 5436465225) (lf 5436465225)) (node (lf 15906480301) (lf 7231799294908138962958) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 95666438078510) (lf 882802288551755824) (lf 1220629)) (node (lf 9002839869819446395028) (lf 837765196256067630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 963886876543598676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 122060555796494) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093911053) (lf 963882479503720524) (lf 999917878491414608) (lf 4093911053)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 138003474497562) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 122060555845652) (lf 3195149) (lf 3195149))) (node (node (lf 3825541159) (lf 123154228772960) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 981901273039798326) (lf 14564270279) (lf 14564270279)) (node (lf 134156258181316) (lf 7969687071156861091852) (lf 134156258181316) (lf 134156258181316)) (node (lf 3342663) (lf 122060555862038) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 6789194537325686030362) (lf 1335443)) (node (lf 3959791659) (lf 1144052852877934716) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1144040757645852726) (lf 14698504387) (lf 14698504387)) (node (lf 1071984270166769830) (lf 792710504258076684) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1171471) (lf 9060139013) (lf 990896382364074016) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9371909854331165917228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 963882478497087564) (lf 5839151171) (lf 5839151171)) (node (lf 1657385143260282928) (lf 6125039686479826386958) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1253401) (lf 98965107179572) (lf 1044936275599523896) (lf 1253401)) (node (lf 66524279136309) (lf 7896161322331974303790) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 9371927891819419615318) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 6051252713483388846100) (lf 2056411) (lf 2056411))) (node (node (lf 1288063580033433614) (lf 9060679758) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161600707) (lf 9371900851529957670964) (lf 14161600707) (lf 14161600707)) (node (lf 1135030266232471756) (lf 122058542178366) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227941) (lf 7231844335302459260950) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3490145) (lf 1044919782925107226) (lf 581639)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1008908577555464250) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 1044912086343712780) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 1008900880973791239) (lf 999895885305741348) (lf 3288473613)) (node (lf 3959857203) (lf 6862999539014284247086) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 1144026463994839116) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 990883187016384526) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 123154228576310) (lf 936856480001851452) (lf 12416393365)) (node (lf 105015911276699) (lf 9371927869829187059758) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 9298194960918998990938) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640382) (lf 747678906030800916) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1351717) (lf 1144030862511161428) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1135006070466347060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401054597152) (lf 5903624713299868942348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 792716001816215574) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253521) (lf 3457393) (lf 122060555894810) (lf 1253521)) (node (lf 8707655931444491223180) (lf 7896044227642150830124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 8486484160886587736122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 666610814203101198) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 95666437734446) (lf 855775192826740774) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 981880382318624814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1035951066443415630) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 1044913185855340558) (lf 2007253) (lf 2007253))) (node (node (lf 119859250946194) (lf 1008908580038639674) (lf 990906279982137406) (lf 119859250946194)) (node (lf 8389107757) (lf 1135006070465806388) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 122055186735116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 882786895388966932) (lf 3293443) (lf 3293443))) (node (node (lf 56628540137507) (lf 119854821228549) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 1035940071326974006) (lf 4899528773) (lf 4899528773)) (node (lf 15101304993) (lf 675616913946230796) (lf 15101304993) (lf 15101304993)) (node (lf 3244349) (lf 7674701301061115166742) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11476885643) (lf 3187075) (lf 999895885037305888) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1008900880974069804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448785) (lf 981896874993238092) (lf 5436448785) (lf 5436448785)) (node (lf 909391) (lf 990874390923231246) (lf 909391) (lf 909391))) (node (node (lf 117110136283283) (lf 1144009971924451374) (lf 120958090706992) (lf 117110136283283)) (node (lf 31339772796967) (lf 7822338317239982850094) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788998) (lf 8486484175180238897236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 6789077440436839301140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669750796) (lf 1008918475777507404) (lf 122060556402776) (lf 1279055281669750796)) (node (lf 140200551866543) (lf 8486421107193269551156) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029609626) (lf 138003474546720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 6125012669280108625942) (lf 3277077) (lf 3277077))) (node (node (lf 3825606697) (lf 1135030260460388448) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1144030862041055286) (lf 15638012101) (lf 15638012101)) (node (lf 134156257886372) (lf 6125039685380314759180) (lf 134156257886372) (lf 134156257886372)) (node (lf 3457357) (lf 6493974574551758274586) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548899) (lf 3440975) (lf 7305631313796454940698) (lf 548899)) (node (lf 12416524455) (lf 1144040757645852677) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1135024762163740726) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 7674566187574735667212) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3020038157) (lf 3441021) (lf 990893083829141536) (lf 3020038157)) (node (lf 105015105904807) (lf 8043735273822407524396) (lf 105015105904807) (lf 105015105904807)) (node (lf 1008921229187940496) (lf 1144026463994495052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735119) (lf 6493947546356924235790) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 954862085975212084) (lf 999903582692556848) (lf 954862087049461892)) (node (lf 31339772698647) (lf 918829989548884014) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 1008922872817385556) (lf 122610110882003) (lf 122610110882003)) (node (lf 66527500640313) (lf 990874391325884436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214780943) (lf 1135019265344110668) (lf 2214780943) (lf 2214780943)) (node (lf 1564849) (lf 981883680853704756) (lf 1564849) (lf 1564849)) (node (lf 139103322218715) (lf 936845487771353136) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375389) (lf 7231817313704694988822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 172037) (lf 3359067) (lf 999895884634652698) (lf 172037)) (node (lf 11611234467) (lf 7895990184446622285868) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032777) (lf 828739301277106188) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723237347941498886) (lf 918828890909671468) (lf 999907979665391648) (lf 81605370723237347941498886)) (node (lf 3288703017) (lf 9371927868729675431980) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 981896877006602316) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 7231844330904412749838) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 102263507337270) (lf 990906279579484216) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 9371900848231422787630) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8191327264458147414166) (lf 1035945570093285462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756220) (lf 7010483405318030360596) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6509830161) (lf 963886877550231636) (lf 6509830161) (lf 6509830161)) (node (lf 11953832472922519257092) (lf 8265123228703135580212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123160269373654) (lf 122060287008856) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440941) (lf 999887088273063958) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335897) (lf 3424615) (lf 999903581216161818) (lf 335897)) (node (lf 90673421238059478307651596) (lf 918828887084285996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 8043735281518988918842) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 8560172032700990390284) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 94566053412871) (lf 122056797028388) (lf 9731956877)) (node (lf 12148170899) (lf 8043591159733843034158) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 116556286296142) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1126035163149123762) (lf 990888684574605326) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 7969822190145161576596) (lf 9060679734) (lf 122059749982268) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 9298194936729743179822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103972048137830297584074776) (lf 1035951067651424352) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114718431) (lf 7010555462912068419604) (lf 17114718431) (lf 17114718431))) (node (node (lf 99517413499043) (lf 1035945568885194757) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 954865381221548086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 666609714691473420) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 828744798835245078) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646761) (lf 3391859) (lf 6494001599448057430048) (lf 1646761)) (node (lf 26941189349415) (lf 9371783753541599313964) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 1008908579166224442) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389500973) (lf 5682272792713718054926) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 981880385204600878) (lf 999903582021468198) (lf 14161191059)) (node (lf 99517816152213) (lf 1144009971319881774) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 1135033558256894030) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147495) (lf 999906878945787918) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813709) (lf 1135009369739460666) (lf 7969930296323065118788) (lf 2214813709)) (node (lf 69823216705591) (lf 8043618184630142189620) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765696388194831515674) (lf 1130511268542185492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 1044916484390223892) (lf 3383707) (lf 3383707))) (node (node (lf 8486285992611741450374) (lf 1135026961187028999) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 117653516173366) (lf 5973286981) (lf 5973286981)) (node (lf 8302034753247350751392) (lf 999881590043754508) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195205) (lf 999906879482658838) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 999887088541499418) (lf 1335429)) (node (lf 15637749925) (lf 138546787581959) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 1135026961187029046) (lf 5167996939) (lf 5167996939)) (node (lf 135805324288199) (lf 8560009903114404757516) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 3359103) (lf 936836688792485920) (lf 112711552835723)) (node (lf 131403384938639) (lf 9298113870836938735660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229187940496) (lf 8486457149184428113996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 7231817309306648477710) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 1008905281503756340) (lf 990906279042613296) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 963865983540903982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 9371981933915436531796) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496542763149099064) (lf 6789095454835348815892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228079639) (lf 117656670355534) (lf 4228079639) (lf 4228079639)) (node (lf 1450145) (lf 1144013269854961716) (lf 1450145) (lf 1450145)) (node (lf 123709890928845) (lf 114357464334396) (lf 123709890928845) (lf 123709890928845)) (node (lf 3490077) (lf 990876590483390486) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3490139) (lf 990893083426488346) (lf 1220741)) (node (lf 12550791339) (lf 9297942734051098345516) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 8486421110491804434490) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541313192) (lf 999900281741705228) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95667109314694) (lf 954857687928700972) (lf 999917875270189088) (lf 95667109314694)) (node (lf 11879702697) (lf 9371954890327439704108) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1008918474770874444) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 990879888481452046) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 8926117942) (lf 122060556140600) (lf 5972959257)) (node (lf 101716906541208) (lf 963865985822670894) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798001593970114710) (lf 1144031961552978006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980484317) (lf 999887088138846228) (lf 16980484317) (lf 16980484317))) (node (node (lf 3422855203) (lf 1008922873824018516) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289283) (lf 8486511179185817124916) (lf 117111747289283) (lf 117111747289283)) (node (lf 139652943790294) (lf 6493893502061884063756) (lf 139652943790294) (lf 139652943790294)) (node (lf 3408175) (lf 990882088041611286) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3441003) (lf 990900780007997466) (lf 1253511)) (node (lf 95119232770189) (lf 981879282806997036) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9298113878533520130106) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 8560226075896518934540) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 1144008872412823596) (lf 792724797909237798) (lf 10805715085)) (node (lf 1482805) (lf 9297969756748374245422) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 117655797940302) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131061) (lf 7674674275065304383502) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959644171) (lf 139647037456438) (lf 127558113624124) (lf 3959644171)) (node (lf 68723570860085) (lf 837768490630168628) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509721) (lf 1144037459111116896) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114833121) (lf 7010591491709087449108) (lf 17114833121) (lf 17114833121))) (node (node (lf 11611218085) (lf 1135024762768031830) (lf 11611218085) (lf 11611218085)) (node (lf 127008023060679) (lf 1135009369000722486) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 990873291277369356) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309881) (lf 990893083158052886) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 7674593220167616217120) (lf 9597722763)) (node (lf 34637904994319) (lf 8043699245025388494892) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 9298194943326812946490) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941677) (lf 6789077437138304417806) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 1035923578652311557) (lf 7674674293757002055728) (lf 12013756563)) (node (lf 828761849185206420) (lf 7896044228741662457902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406036) (lf 8043744303011894837332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 999913476015652878) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093861901) (lf 112159246368844) (lf 999917877820325958) (lf 4093861901)) (node (lf 4228309039) (lf 9297996781644673400884) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 972859989528608790) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 990906277163565076) (lf 3260681) (lf 3260681))) (node (node (lf 1384489) (lf 1144034161180262490) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 138546787237942) (lf 7047159881) (lf 7047159881)) (node (lf 16443580613) (lf 693631312455745548) (lf 16443580613) (lf 16443580613)) (node (lf 3211591) (lf 999913476552523798) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 7010510430214329516058) (lf 1204363)) (node (lf 1400875) (lf 139646433427463) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1135030259721961526) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 6789149493632830849036) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 1044923081459990560) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 8486466138791496826924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933443) (lf 8043744298613848326220) (lf 5704933443) (lf 5704933443)) (node (lf 7047094321) (lf 990876589946519566) (lf 7047094321) (lf 7047094321))) (node (node (lf 963853893275631750) (lf 98964099989509) (lf 936849882932019256) (lf 963853893275631750)) (node (lf 1515577) (lf 95665565319214) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 8265123247394833252438) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 990876590349172756) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580436119574) (lf 126450682937349) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 13624713411) (lf 8486457135990288580660) (lf 13624713411) (lf 13624713411)) (node (lf 1135030266232520916) (lf 972881979761164350) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3490079) (lf 6789122477532624715798) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3408225) (lf 972862187813437466) (lf 122887)) (node (lf 6862972516324592599178) (lf 810742496161595436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 954865381221711930) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 972854491232043020) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 981879282806915079) (lf 6789194542823244169252) (lf 3288473615)) (node (lf 797232803100295312) (lf 1144008871808794668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 9298194953222417596492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 7674584203072756809742) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 117656804573238) (lf 120959030247484) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8486484154289517969454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769431) (lf 9298167939321234718810) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 7231862348601457147924) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 116557293224020) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1035926878395613236) (lf 13758963909) (lf 13758963909)) (node (lf 193520556769312) (lf 990869992742436876) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244337) (lf 7010510428015306260502) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3375473) (lf 999913476820959258) (lf 1253509)) (node (lf 130303739076749) (lf 1144008871808253996) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9298122885732774887482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 5903624714399380570126) (lf 2056363) (lf 2056363))) (node (node (lf 14027071633) (lf 837765197128482862) (lf 828753594928267302) (lf 14027071633)) (node (lf 31339638464533) (lf 95662746550318) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 119854821228622) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072821) (lf 936826793187835918) (lf 2072821) (lf 2072821))) (node (node (lf 120409073868939) (lf 981886982274367546) (lf 990900782423916606) (lf 120409073868939)) (node (lf 4094074925) (lf 981883680853508148) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 1144052852273938552) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17047716064) (lf 999900282278576148) (lf 17047716064) (lf 17047716064))) (node (node (lf 1368103) (lf 1008926172224684122) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 963882476215304246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 5903633720499123699724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473723) (lf 120956345876502) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 7010555469509138186272) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 9298077842039919706156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223439) (lf 9372080998813587701818) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 7305586271203111387150) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 1135002772535476270) (lf 891809487940714544) (lf 5704458261)) (node (lf 1098977826827436180) (lf 9297996778346138517550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 9298122900026426048596) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1044956069359321102) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093812749) (lf 981896877879017548) (lf 8560262142076933308496) (lf 4093812749)) (node (lf 12819325103) (lf 7896125296833490157620) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 138003608715290) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1044956069761974292) (lf 3244303) (lf 3244303))) (node (node (lf 7046766631) (lf 123153356161031) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1008922871206674486) (lf 15638012103) (lf 15638012103)) (node (lf 134156258181284) (lf 990876589812301836) (lf 134156258181284) (lf 134156258181284)) (node (lf 3375437) (lf 1044956069896192022) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 792718200839471130) (lf 1597587)) (node (lf 3154468899) (lf 6641611587432091074604) (lf 3154468899) (lf 3154468899)) (node (lf 14698504331) (lf 138546787582006) (lf 14698504331) (lf 14698504331)) (node (lf 1108013067185733798) (lf 7010555458514021908492) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 3154255887) (lf 783720902088310828) (lf 999903581618815008) (lf 3154255887)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 9298122895628379537484) (lf 5839151123) (lf 5839151123)) (node (lf 1657384043480219696) (lf 6493974567954688507918) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 990896383974686776) (lf 1677910037)) (node (lf 66524279136297) (lf 8043735274921919152174) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976533143) (lf 8486511197877514797142) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 6125039689778361270292) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 138547391594574) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 972891875365814352) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260709) (lf 7305631311597431685142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3514795) (lf 7231979445490303877146) (lf 1171591)) (node (lf 33538393350157) (lf 810742498980167724) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 1035930175722340410) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 7674701295563557027852) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 1035922479140667397) (lf 828752495416639524) (lf 5435957261)) (node (lf 3959873587) (lf 7527082325669036064814) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 9372081008709192351820) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 999890386271125518) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 123151745204231) (lf 972885277557686332) (lf 14563877013)) (node (lf 105015911211163) (lf 8486511175887282241582) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 9371981937213971415130) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 7010510426915794632724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 1144030862645379156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1144013269855305780) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 6051198665889813790732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 7010555464011580047382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1044956070164627482) (lf 1384593)) (node (lf 1062946280693907596) (lf 8264979109117012951084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523106831) (lf 981886981401952314) (lf 44535523106831) (lf 44535523106831)) (node (lf 1024109) (lf 7010429358823966933006) (lf 1024109) (lf 1024109))) (node (node (lf 1543675923) (lf 95666571952174) (lf 936839987327369254) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 1008901980485500974) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307415701) (lf 123153356161102) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 7674701296663068655630) (lf 2007221) (lf 2007221))) (node (node (lf 119859250946186) (lf 1008908577555300359) (lf 999913479236878398) (lf 119859250946186)) (node (lf 11658900734477227950124) (lf 1144013269854765108) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1558312547387064394) (lf 936826794463068174) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3416479) (lf 936830091722719252) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 119855693889626) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 112158239719478) (lf 5436416071) (lf 5436416071)) (node (lf 15101272273) (lf 7010438364923710062604) (lf 15101272273) (lf 15101272273)) (node (lf 3309885) (lf 7969849206241004863510) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13624369291) (lf 3219847) (lf 828750296393383968) (lf 13624369291)) (node (lf 97318524510351) (lf 94566053691436) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223433) (lf 1008918473160114252) (lf 6510223433) (lf 6510223433)) (node (lf 909359) (lf 999881590177972238) (lf 909359) (lf 909359))) (node (node (lf 117110136316053) (lf 918833288956182580) (lf 122057602334768) (lf 117110136316053)) (node (lf 31339772796951) (lf 7896125293534955274286) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 981901275053113428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139654554501334) (lf 675621311992741908) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1279055281267048460) (lf 1035940071326973957) (lf 1044957173837004888) (lf 1279055281267048460)) (node (lf 139650796044462) (lf 918833288083767348) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224362949183415074970) (lf 936839988602601510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326229) (lf 6493947550754970746902) (lf 3326229) (lf 3326229))) (node (node (lf 7046832169) (lf 1144037459715145824) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 981902372551442486) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 6789122479731647971354) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p41116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e4942c2cb00454a0638f928d068d49a633d9269248949be3aa8bbca4d3224c3af882917164a045bf928517524a24208926f0bfa0eec934528d8292158a945d24711294a263368b7ea50f1aac39a5285a5022dfc38f81e1083248ea940c1e125014a0e37787348ffb217c3fe528188e2198c33d92810d3a215c3b3888f248b491439a5281881211c433d829f05422b341bb8299013a119c5ad88090de21d8c44b8734a4ff198c2388409011210c293ec69b24f7220c4428858a4f3465442b52778cc648cc34d87ad1122215a93ac675241949ce206871324e3224c3af8829111e1d9c44087230d4a157a937c6dd24d149b633d926b8e261cda934d1971731492e1bb8acca47719b432d48458dae19ac2fb47d3837207b230ac22f05311186337920c83c311845df884503c20dd456641e18c2a11845df924b177a080c10481e1176e48ec3af88830fa52116323861524962ef432988450cce484451f5267a46a223a422c6470c2a0824101924b177a21142308bbf248a1c4410286770ca61cdc447876711021c9412d925586ba28fa422c6c90bed1f4e32f87110c8e17dc364872288c3492c5de86150406081433b86530c8e075c48e86910d1a2e2c5668bb70cbe2d6c0f681b906de11845b6837924c1118637a871104420afc230833306a64952230c5e90fa61f5c3af87630f5e2114428827d0c0e1184322524b8c2a080c104924ca48f21dc423523384320a8413a4615a48e06c430a8ba924662b340f1869117162efc2088bb724761d7c414919717321b7492552618ca6193c1a05233923a09949198bbf0d1a07aa8ced19d0c89497e1e18606a4672e2c9239245036219dc0eb8b5b06e2497c0529232a4bf194c323829f05424952922c6f116b53a06322882d10be21423d9c7150abe1a943934615a48e06c400e80190cee075c48e9245176e183430b86150d1e1a345668b8b177e2d6c1ba87130de2497c39f888f112e1d9c3b188570f6620249308ba1015e046c052810d1d0248cc13e869724c5499615f8332a4c718dc321869d04d2119a930c59f1762029423b827d0c86119a92fcb5b0de21c4c1ba86770c8e1cfc44c87650f2e497c35c85f6a4bb052492e525f96b6194432785810292495c5d0925d814a496e086819ca4b3088415f833aa4af2474292852f24a704e40895245a48a1bd45ad524b8c8e4922922d24b177a17fc2f49247036219dc32381d7248a188c317860507fa210c2fe87670d92494a92ac25b147d49169258bbd248e06c432392450bed494e44092518cbe493e3888722a48b17fc48e9245177e1a440f5524ba48e06c4925524d8c8e490239ac7130e69492e2ff86470dae49262fb91a90bf9491e48e922ca48b1b2437687130cee197c39a888f0ece490e4408722a4771bb438986772475490636b85f6a47b48f4413523f911e48f644887f6a477224c39a5239895a14ba91bc827246b224444052338e261cfc917827aa463217c3d9522f8f66217c44b4115815e02b400b805d022948b60f2868f03d148ae02181e50d1e000a193c327009648a63e6876f90aa1dba17cc39507a90bbe17786bb05f1489e256857aa44b039c07286c6a4470b0c1a052218462196a90fc3f30911487635f86c50a49486e283850d0d8d0f5e30983f707ad486630b865aa42f06c40ea92158dbe0bca907c045241d484e906865b0e3a058a908c2050406096a907c39b07a5483638f82290cb50f5e02183d6a417038c080520983fa0c92903c0e3027a0402902c2250cea106432d43d783d200841eb451d8a3a145c363520387e61232900c04507ee01a28ffc0f1005a040c8fec4a702b547ee38d86f90d8d47e607182e9020147de04980950cea096a3cdc385071641da049c02d0125001643f879a8007080c02181b103d1000600280030002012c1e287690fdb21f43f647958fa622143ca51f58ece220439551f38e221f443ec87670eca220441785610ac61a9431a872aa3e30da40528198a3df0ce43598564a3db1c4c37883730e7d47ae2008068a3d347a439588810ece1f4443283330c821ad28f4c6330c6e479e35a833323cb21a443b87d4a3c712b438e8581083a0f528f0c8910fa1477e38982bf0de20cec8d98736a3bb46fc2da51db912220d2245c75f1125121624280610915476623784090861475e3628580a30f461c2c051d58e3e08a41a251d38e261f4c3ec875f0eca224c41787350c76158a8e8c6692359473e339825ea39b0b0c17b51cb8a6616d28e4c71d083215fa8e3c7130d0e104439a86ab0abd471638c867108321cc435c857ea34b05348d251c38e260db40a58351043a0cda8e0c153067546fe8ca8834a37b04340cb51bb8762008a8dcc1d3236f0eec2fe51b58da6199c1ac8724a35f1c4c0a591af0ece220439386a10d4e1ce419a91b3912646c644287d2a35f1c4c3e8888f066a1ab439c51ad811209228d5c2bd066546a61fe862e8703096c1c082f0a34f1c4c41388290ece1d7c44088930e4618c439a51a5881a158a8d1c7130e72224c3af8829081a19a48d086af0abd4686389868904321cdc8cfc64511264676442884ca3371b2c3328724a3330afc19c51978e2a12542af51959122223a8c9c6d90e6146463b28898a31f15fc8c6c6c5068d462e044817ca31315fc8c3c4b3096a008a8c2c58b0af1460e20483c308c5) (q (ReplayFast.packedGroup 6 0x4a463b387a2a4df19ec92147b38f661cd28c6c67b0e69214642886448aa71c7c36282c905964a442c041e1a31a07842a99138a4af022471d473d8966008a0f0d18d0e7a2ea40f0871f123a24643a98755177e2ef4389867b0cbe0d7451f822923aa0d0436282c9248a4a5444785790ece160c92b518d83c249bc39e8ba903c21c448c685830b0a2e645bf86d10cca1c8c4408767111e4b128c6d24b0e7a2ea48c6815725714b1e3688b98a573099448e92c6a31b0d840f092db0e7a2ea49768bbd03c21c4c8c685830b0a2e645bf86d10cca1c8c4408767111e4ae28c6c73d17521c7c2be857b0cb24632977c75f11054bb60f0871f0b0e15f42bd864b0d721cc2975c4710d391cf60a6873c8f671c5444788930ece1d7c44088290f6618d439452718e2a10343329270a5d31c7c117837706894b9e117865aa5b71d4c5df52d18776114a921c71525aa490c943529fa53e2072967c6bb0d8a13ba961c71f045e0df434892c28e7b1c540f0873d177a4b543a98bbf250e197c33d9243904e1cd43b386a124854aa64488826a50f1c542b185610c764a1a8ebc7151052220c967473d8eaa0786968873d1752053438a8bb1034607842a98751177e19ec39d888f11261d9c3af8835105216e42b0847b092a4aa239ecbb10346078448c92d10b1a2dfc48d873d147e02640448e0d0aa60e24721491b8e3e055c20f91d725bd1cf611492d103c21cb42c68b7f25b62ec40d1871f123a246439e86c505920b2c0118b5b083a196c2c08677067a246c969c751177d246e5d881a31236245c9228373111e427c3b3838f071a20d488392d322411cf6114871f068e0d040aa85710ae60d8490986c70cee1d243718bbf0e7a4b964478767106a4b8e2dc846f17154b86389873aa5bf1c7c11a8157068d4b76030806503554b6e33581e0a5b320dc2dc52d19762068c858855325970e248b252c586c20de45df92b98e722d6a3e9c6870e7507860f0855386c21f4a0f0c1e117622ef4388891b122e0de41c38389070a2efc5ad8739111e1d9c41a81a320fa4b4c84441e183c22ef48ea8553147d15760d1909e8aa7199c6ce90470e221c7c1a283430ca6196411786bf0d8a1604566874d16b62ea45df86f10e7246848b2888f0aba1d9c2a9925791024b2c5cc41e1977a05245d881e117524b54968925722ca4b14388859922720d7451f92750cee4ae439d8bbea5af029477247398de21ce296ac711111e224c3b3875f110220a49675257a5a21f4a0f0cbbd25a21f4c0f0483d8eca20f23e9c7d3159a0dbc5ad47d38e3e08bc1a086bf16b60dcc5df86910e9907865d881a302aa055c0a4871f123a246448d891722ca427c2b8838f071a44e4883912106ba28fc11483410d7e0b240118b5b25a620d43b38793032e06640868307013a2e84873925707a2078414c87d2a5a707f42dc85b7018a0fac0989229809648a419452d186c205245de871117620de45df8377159a1a2439d88990eca1e5c966c1a325994b3e2b185610c6a1a9439152cd83324b260528b8aa58b4b149648379177d4b2e3688722a5934b141b08bbd00fe101c0a48711123a0ddc56686890e76224c3af88290ac62ea42b992c7971602bc0528ef4a58b2ef49628bbf258e0dcc5ad52c78e224b1c41388290ece1d7c44088930e721cec35086310e454b1e203814922ca158c2b98ba8a58b1964328871f25871d3435f8340a58303a408d52bf977e4af65ad92bb8cf647b295cc7150cee1a443468b8b159a2edc20884770bd2158c4138829105a1d9c3af876310ae201442892630c8a197c95552b78e661d5a95ac1df16b54ace39a88930ebe20a4958c563255f10445c552ad8a6613fa955c75117794aa65cc859316fd4a9e18b829f0721154e1178acd0d1208a451f871516b60dc439f913911261d7c414855f081a2dfc2c9835d177915462a880650aa54a9625484ab00454a8e91a87ac9f6f04341b781df1f6d14b63a98bb08a4f14b435e8526a5431a2438986f106e21cda94fc87711294a7638986ed0d021cda94dc5e90c0d4a6610482030bed212e3b3884b0c891cae395864511022244425482f8eca20ba946c66524e71c4c939872311021d9c413888f238d49ce20886870e261a8435287350916157a934c88510510a061408bbd03c249a40d889190406075423082290cf6247494682cb16b61bc49498b7f24e62ea494bc41f252149ce32f867b24e61cd2946c4070e261c7c48e8919068e4914449875f10524a549468ba8a52b01fc0aa9291883a008a140d2690362246410181d50cde0784230871f123a1b5c39881e517164a4414082cb0cc22dfc949c41b082e008a140c919123a49a40d8820303aa08a40f084610dae0794337871f0e62101c33d871316b61bc4949834506c20a0439b825f111e020c21f876716fe1fdc2388430a527101c38981490ae62ea42b187350917122c414529184521c7c1a08347050215cc03f825f087e1084947c01f02b50e7e03f839f01e2008a934c1d724d208a41178a3f159a19ec38983750e7648bc91952818ce6096a934d269147e0784230928116fe19845c5847124d228fc33d864b248a223c3b388570d3a0a7c12d5281a4d228fc38f81e10cea4a0432d841917514a065c5841124d228fc33a867b0e261c7c0f0891d1232196c20d8417248a224c3af88292502) (ReplayFast.packedGroup 6 0x2aa04bc02d012d026e016809a820b00bc08241138082044a084c02f0211075601881d4877b00cc1de43418e3e0d021a1c71f06850d1638f8344868f1c7c1a351b58e2246d2398c7190e614c9601f9324a63f1c4498f531d8e224c7297ac71d25e91d663ac8008a65702a403c932980f6196a993c56d02b91f463e8889110e21c228c8c23504661b1c257c4af0962008a405d0cf21da0c1c7de473f8e261a1c233873f2322202a992c0cd26414c8e1cd83d4a64301ec055531f8e2a1c5c630531d8e2a1c4c6a2531b881211bc2335319894a13c298bce411ed605c484e531587ea0fec1d0531382ca05c46fb50059eea05c47294f9d9dca457c22f91589d4f3a9c7ce818d20094c468068fa5031a3aba987c0110026056a8fac71123e9220e2f486850dea4c3a3b0c76111054c3e0ef86048e6f1c4439b5291a5221f42392c7110e494c369848f108f53217c3d4530b8822465a393c7110e4d46ae11091aaa46b126c2b047378e4a48d439b480990be2022984d3071c0605ac800530782ca05c46f751f5a3ea1f42982c2cd0d8d4c0e38b822106c60cca8f2d2310fad211e8f286b48f5b22443d64807908e21dc403486f8d02180a3b6c86f0eda012a3c0c87d0f01219e44288670d694c0627d89908ef721fc3bd52ff857a0afc5ae52fd861e22543e3c8770f8d21a643b88690d691ef644287bc904721bc41152fb90061f5a3bac87f0ee94be60a180d500d14bde06b8068901b0e8c260479d901e13123b7c04b0ede2092391c82310de20320afc86f0f3905760af801702b9159e8cb86d10c6a1c8a27ac337256a159a276c4ed0d7213d295fc2cb05924a4a95ac7db0fc620c2957c71706ce1ce28edc5b9104f476c41351a58dee4692944c10d1056141440ec877103946162539184909b19f42388645109a118a8f7c71702a247ba932c7e30fb5223e156829490930ab414c480390be21223b3c71706ce4992140c717057e0d9419941e19006223c448888103c22efc1408b6d0cd61d9c5de480383c24afa39bc88f0fa2181e38987370d5a0cca0f0d2ab10062ea430385a117622e2c23b81e116da1d7c3b3460783c22db440186071751475e41b85b6976f4784440460796b61d9c44088910fa20d545db821d0c0d2ede15f87170c9619243239199066605241b085810d7a1d32401c1e116da1d445de87671102224441392af0a591d9e38b865d0e520d4c303c66f147d14b638b81530ac50786296864d0c0e2ea45c584110c9607845de87110cba11dc3b391d70ac62214413885911221fdc44087290cda19bc5bf8a3f0cfa476411f869c8ecf1934303814d175107861408bbf03c21d3c5d841e18c0e2ea40f087150cba19c43398b7f147e103423d808908621fdc3b38827029a158a0f0c281177e078438f87470cb5181e1408bbf0c0e4aaa3b0c885106d181e97b860705022efc0f085a117622e2c23b865d0c8e1d84944475f91061d7c41b87628ec30a045df81e10b4a2e845c585a11762102495a87671006118c8c183bf176e1be43b052b583c20a045df85a1176220d43b1c1a30b711d8638886210c32075c311869910ae216442e87670ebe1d8c3e18803110620ec23387230b72061c35086a703160c545ad4607a5ee0a045df81e10b4a2e845c585a117621c7c48e891924962b3405292f90cb61a345db84770bd20f0c3798469100e1d8442392b50c0d4be60f0891d123215ac2bb918ea4971c7c1be869124954bde33e8b8aa497196c2bb841f083a492c1a4525f9102224440152458bd2497a140cb8b0d0e0a04414875f11264912962c767111e4af2958c6ed0d021cd2942c0cb0155492e1649284a34b043418a473b8786180a140c281177a1c4c0f091a502921cec2b68ba90ac618d431d92428e7746940a4871303c2492c39d92b11752167c5ad837325ed4a1e96a9286a4970a0495b473b8e76492a959c6bb059213ac1d78022a34b1cec9748acc85031cec566822f03c21c7c48c8377068a0d041658b5b0502469432386710ce60a7414a8b7f147e032c03b80890136056c1b9856d1c81469638f873b159a08bc1bb83410d7619ec5ad86f1068a052438981e10e6215b49598ba88ecb19a404491d88e770dd43448713234a1e5c3b288990e7549767b58173213946969628375234a49745d452f7974224745ad92c1259b04347f0525d82924b345d08b8b24ba2d6a966c1e10b3e4b345d851a5a58a0524389871f25f22ef497b875f105246942b0866b232612545cc52f786ea1a2438992f6a5f34b140a483750d121c4c96a873aa5ef224c39d52e587fa01a2962d2e517520dd434487130e76224c3af92c525ee2ef2962d2f906ea1a24389873b11261d7c41492e517521c7c33591931732125496252f986ea1a24389873b11261d7c41492e517524be45de91a5a58a12545cc8593234a2dfa97cc3750d121c4c39d88930ebe4b945d492f7829a475a972c3750d121c4c48e8919231e4b945de873b111e1d9c41a88810cbe1c8c3688b990b0616245d892e396fe068c97152e5923224748c785870b1a2ec45bf81a306ea1a2438992e50e754bd620c84a70b1215fa8c7c71f23120d1c8c782c905964a5a979c49b0abd4bc63b7804aa3131c7c32c8233046a46223e5c86f0f954bb6107862e909b213444288048f9f20cc3e752c5829a158295cc49b09fd))) (q (ReplayFast.packedGroup 6 0xa02a10c0a50d1609e2a0fc181030a3f7aa0ec11b258203ac1a1541b857e4692a0cc06700c61562a0bc39509e1505615c8340a8270294345931aa823043437b92ad89264ab2a07c6cb2695503632c825ea817043437b92b8a8131044052868b08cd501e15f8334a80b04e408c5403840e07aaa00c05f00c606aa9ffc6230bed4ff60ef90dca7f70cfc32d53f98dba13ba9fbc4a509dd4fd61c38340a7e70ebc27553f180ba123a9f7c14b06694fb616182f2a6f74dec3a653eba5823fd29f4cff3030e3bca9f3c13502254f961bd874ca7c7074c9f0c66f0bf94f7e02e8558a7bb0de49e753db8c6a493a9ecc21d066d22161b68884a3df129c97a858902ae47ba9ebc22906814f5616186c685a31fac4098869098a0b4438653d3905e226493653b78dca1b2c9db53d180f202ba9e7c22924454f3611993cb846a4a929e4c07301254f1e0e3825aa6631064998417d8f1e05f29e2c39907794f0e1bb9370a76f469c2af86350c764eda9e0c6d510d14efe29b85b6a53f4a7c27f53bda32a157c31d8734a777188c1df8618a77320bc2b053b78e6a4ed644993b3a5de493a9d8c4190cda0eec9b085c708a54e9e30c861f0c8e1a3c94c93a703c94ebe2988708a75b499c39253ab8d1e18629d4c1b503a94e9e0d885f6a74b0e541e953478b12129c9b093470776100c2ab813f09e54cde9a5846f266e222a9d1c725176e0cd29d0c14b2685207e40f884ea73f1a3437c83f5080618629cec113002e02ba9cdc7e7074d4e6610481e4a72f222c9275395a4d2157a9c9c35b0e494e46368934aa71f0e943f0804aa71b1cec384938b903221c29c4c66d076e17d29c3c86711254d6e335935aa70b01dc0545383a5de21ca9c0c0e926ff04dc089537d803e0f528ebc2150c5d159e2b391d6a6f7194c1a2537985320a6c11681e8a6ef207441553758f721daa9b9c13d02014dc61178340a6df4d8c2b1536d857a0cd29b5c34d10dd4da603b80aea68f19b49a35367a44a04029b2c1d305e14d8e91b8724a6c3129c2c483bb09d54d3e0d1814d269d159e93492ef0acd4d7e08787810eb94d7636e85f4a6b71b5c2fa53598b1e0eec25285490dba13aa968c66d25a14d5e03b9284a6ab01dc055535381d205629a8c589094e15e28c5c1a323154d3e2b0934d904e16da9a5c665249d4d2633686dd268f0eec2fa487788de21da9a1c22126854d1691b924ea6870d543928bb7066d4d0606680aca67f14ec2da533d81ae06aa99dc1830b714ce62858556a66f20f42da533589364cce206855ea66316142bc524b8ab2492a997c1fd064d4cae208855ea60f0ad41598068a5e71fac41552b381d2044a93bc6cd0a761c22931c14d24b310342b1524b8a4e14942588112a46b167c2568578a467088419d5217842618ba908c0cb015947fe10c8850a3f31d643ae51f78a6a1c228cbc40d232d47be16592b2a3d308bc92544f58e2e13d2426c4091099478e3459262a3bf1c448f451c1807e4caa8d7c40d23dd159e3888566a3570a8493b51878e3a461a8ccc031242d460e01691f68e771bcc39d4891808a478a442c355235d21fe38b91c090fb0d9c8ef48778d06460a43ac173260d21be38b91aa90db17a4437486b8e2648d2432c71525e5217e33f9232822b010408a485d8452484242ac36324b11ce638987388f370e343cd4853827a47e2421c07123fd0cde38b83368c0717a430141c1805207020dfc029037d0e9e01583a6874b00ac1d243a980560ea2045c0250115043e01c810e81f7009c07d40a7806e029a1d5c02b0755070e01481c2907f1c5c8cc43c7807a0f1a1e4c03d07910f1601e83c4879700f41e546058bd218123d2c8850f491e2644287888ff322143fc4811910a20423b9c8910ee5206644888428fe3224440c47c391221f0a3c9c8910f251fa642a87e88f3f21543cf47e390aa1fc23e0c7e30f811eae3f187aa8f331f8c3cc47918fc61e4240fc83f103d1ffe41f87fe8f2f20fc3cb478f907e1e3a428c85f10a120ce42f885c902721dc43a47bf90ee1efa3f5c87710251f863f087ea8feb1f843fa47df90661f7a3dcc8330f711e8641987a08eb721fc3ad47e790fe1f9a3acc87d0eb11ad643686b4909f21ac35a477390ca1ad2322c8530c891dc6427864480971dcc025476b8ee2012a3b4c76b00951d763b4804a80131d74004475b8eb600223edc7db0fc6226c935482986da054c19a86b30e260cdc32186ad0c7a49ac4498885105215923e9c7130fa50cce38b833286771c5c19d43358e2e0cd219cc71706711ca63888728a3371c448cd45638e2a158a2afc7150abd158638a85608acb1c542b25323808a4c8a990c03f2641494e0209252a50b00fc942522b840648aa916c0432459464e38c919285f3011417c528184524a02960c04125814cb63439282a44f1c7491352238e3e488a903c02f240d0f5e10483d6a41700bc90541e5808607920f3c04303cd07a602181e883db010c0f643d5808a0f521e9c04507a50f6602283d88e9b1c6c3a641eb808607aa2bec71d0af915ee38e857a86931c7c1a445818e3a16022bcc71d0af115fe38e857ea30b1c748c251c58b1a471204cc02d013102560168094820f00bc0834103805e040a080c02f020102be01f80ae822f010408b411b8082046a08cc041023102b601f80ac815300fc05440ab807e) (q (ReplayFast.packedGroup 6 0x34404955f984e6433aafbc2c904660d029ccc62127321862afac5fd041e17d2af9c47b08ee2bea809d0131c2205ac79a55f18cda0ec42fe55ef8cea0982af6c157285d57ae09f920aabd338ec863823d21fd579e29d95618dca55842db55e581924e1239ec65904661cf42bc55e3883216142be45538d8a154aaf0c659046608d48c355df8de249aaaeec6fd2321576e37e9488abb313c422684ee8acf14ec2b35489894a5222aebc8710e1957569d68734a5fb0aec97e473b8bd21ceaae9c1931d454cfe09a8116a3131b142b4857523120d2291bd24f246e4caa413c827267d574692795cfa7061c2299dc477082219f432f924f111222044458809255220f4233933b0ac54e5e417865f272d57363018709077e14c429255cb803a0792ae4c5a50e99571eacb8698a71b19f42f486252719571609b8118ab87206444055c1911220cc34c45538b02107c2a955bf895a1492adec1c72ad956ee2ba918eab7319bc12f55b78b26464aadac071068956ce2c59192ab6322544098708ab5f22048ca92b0aa0b089c1159504a36f1b748db55ad8b3e489aad5c10d1fa556a62cf9330ab4f4654abf55a58dae1cc2ad1c7092b430e8c31185f4ab3f1ef4439559da4d618f4199559b8f7e204c43482dd097a1c32accc70b2b2f204c42d55958dfa1862ac9c84b0f455646a6a926aab1f4f141de83950a49563615d8772ab170e8c215558991161ca2ac3c67b0cc211ec34c5585843a0ccaac1c623053e1a6aac0c623269155fe33d957d8dca1cd2abdc1d32af3096c13082b501294f2e362954b27960d1a8dcc67523710e0632f8380a37b0dcc8de55778d7e0bc2abac65f0e5155ce2cf8524aae3074c0e591bb2add55b6161956caadf106496f845b08a6034c049556da39a0bc409e8102aad717cc278556983a619bc12d4381aaca1ca4927835d0d921b2cab48a2d15ea0b0c114866f070153b6a768894aad31b2c3698accaacf139417748638f56218aab2c3550e51558e369834f0e4955868df8734aabf0efc1d0555da4f21cd2aadc47b0b6955661dd84f2a87719bca1d51918e3e4642a6dc6d1249d044600e80170222536aaabd2252a91555608b80ed81da03ac3635553845a078c3478294aaa30564a2980a8aa9f12fc06f80fa88bb191c328845688ab11743258454aa9b114421f865aaa970b241198346aa9304ec08155478cde17daaa2c025017e1d72aa1c60b07a95506201862eaa7f1b7c2fe553d897e0e4c1d2553b807a00e47f555398d1a1d32a9bc62f2a6b018c2ab553381b2123aa98c447091d54be069848caa5b0fdc1ec535188324d42542d52d0a7614dc542552d951a14cc54c552b8cea51daa94c1430aad549e033805f091954960749252a9e7197ca79552387c61db213dc3ed0d2e09d413d821f044602e48fc55218ce6112636d8730887310e4224865aaa3f04ac06f84fb021d54762208486aa37177c2ab551981de1b1aa8bc01f07a554561738100aa2717c4912551184060792a87c0e302055436309862eaa1701c404a550980fa056aa83c5df090d54161638022aa0701b4053550189ba040aa7fc48d29fb01742ab54fb80de031c05546078e2e53e442887d7112e181aa7cc6a90d6253de93594f5a3660ccaa79d27d249d06b60d681c0a5cb00cc9724d67804e00ac6b354f1895a14a2a77c81110e553b6409870aa9d71b8495284f0a9d31c543898d42a9cf1dcc43854e5857e477aa71c0b7016a41e2a70c0c301723a7a885c3eb07ca442aa6fd4dd177e1b5468954dd8d9a1b3c5ce54db895e14a2a6cc6ed253a4a2c43654d78d7e1b1429454d590262252a69c1ad037d5346019802d08ad533e1b4822123e21e5419b54cda5c2532e8df85b8a9930d74a63c6670e51499e9339426a98b076c8fc54c3827e0422a60c061035552fe1658346a97b0efc23454bb8a6603e424984c4a973033c04d54b7826a0462a5ac0c9015952ce1d08022a96301c40ad54af80ee056aa56c68924d53a960c68ea4a9571efc16e54a981f20b72a4ac533292a4ab2a53c6cb0e4d5296249944aa94714cc2db54a1845e0d22a4fc40d08655276372926ca937029476f54998cca1ca2a4bc0e9022d52562db87f11069524e15d830ea9230864a10548f9132222c970926d0c621a84927548d837a0e8c2fe548b8dca518aa44c6e10d8d521e02e8102a90b0aec434548386ea49b2a40c375290121be1a7886ea9031a24970547f8da21c9aa3ec6e710d151ee112825ea8f3089414c5477844a196aa3ac153067151ce0a69471892a1582a37c69106fa1d32a36c1d305ed46461619191244551ae3468620a8d3122c2b154678f6e1f2c19454658da64d2a9b2c6df26c9518e927926724d95186130844d0bf9517e8c88346a8bb1bf4363545b8cda516636f85f4a8af18fc2af53e58d224f92a2ac667249d514e1bb9428a8a31b2c92753938da64e4a1c0c1d307020d02a27c35523e620a2a26c68723d9512e08694498a6a13faa23c535098151161b79420a887199c1ae8242a883194c911543fa34e4a1aa1ec133022550ee0e985f6a8731bc4415882f10d2226431c91eca86f4a2c44154358dfa186aa19c5e90dea21a2a18c2c3068547fe34591fea85f08d41a2542d8c46186aa15c09d053146e636e91b8a85308bc911542786b61b4c3935425821a3f7aa11c21d06a6) (ReplayFast.packedGroup 6 0x47c06e801f0f060eac3f287e70fc21e04410877f2a9e0f4c27b810f063a15123c1c0170846025470e842921fa593c87c4779897e047c01c8027008e004c058804b0fc20eac3c185fe878f00740ea811f0072009c02383c700961f841d584230ef21e1602e832e8f070174a8380d71c3a10a487c4779802e00349008095028238740b89074878f0fdc006801f1b0202c4900814120ea02ec0618e1d21f2093caa184390911025e2f88f4503f643dc2f990f5097e047c01c8027008e005c00682cf058e074caa782f30efa1fa497883ab0162108c90080970282387405d9074878b005c009800d003a53aa0fdcf450b8e0f1c87d81fb09f6047c01c8027008e005c1c984bf07521f943f387ed078a1da21e4c4fb0072011c00b87790efa1fb497883c5878a02c40509686878f171c1e48f45080617cc87a83c70216004c006801d016201a40a2814321da202c83a830303ca02d4b3743c78726100c08f8039004e011c00e875d00961fb43f083a70752108c25c83c72cb615640d485ffad3a41d21e3c403021601740a290ed10160c0c0f481e521e617fc14683c71d82117c24490f88b8f0f740fd43c99e8a047c01c8027008e0f2487d84030be643d41c9878321fe171c02587e1075212e487e85bf0aa1171e009800d016201a40a190750176030c70e90f90b8e585422390fc8f070e4c2018039008e0374009800d09ee043c3c187850fce4bc405880690286153c83a80bb0186387487c83a7084658521e4c3c903f717cc87a4049823e00e4023801708020ff487c90f52a8a54f470e4047809259b47de96a721da0804880804707ee100c1fe90f721f643d40fd8f452d660c641e441fbad4e43b4100910103f642e40fa90cf03de00746c087e2808f5a9c8768201220207ec85c81f5219e07bc00e8d81008e1f8eb579512808f5a9c87681f5219e07bc00e804703d10f2625f83932a3e58941d44047ad4e43b40fd90b9040244042f990f51e8a07d4867966d1f7a011c2ff861321ee0f2487d96b309f60c8c3f143c9ad4e43b40fd90b9040244041e481f5219e5aec30885f12cda3ef46c096b90aaa050c83a96c10d8e03c4b5f56c1acda3ef407796bf8302407ab5cd6a721da080488081fb217200740f785ed0be207540fa90cf2cda3ef400b8013001a360425796b90d8e097c077901f030241d4b5ec1432a0d5aeeb539669858e48521e4c013001a007400b92a51e8a5a9c8768201220207ec85c81f5219e07bc2f885f309e207a4b3496a721da07ec85c8201220217cc87a8013001a007400b92a5097207d486780491b0217fc309861121ee1b1c1c980ef0752407c3f287ed0792059427b952920e95ae600e822503c95ade306862ead6b1b7427856b387260124023954f097e1df43f483a8ad63433cb57c61103d15ab6a7d9478ad4f59b47de838d2d4e41d2b55c44d21f95aa600b8092ac07580c2a156a783120e1487956a5828a0cbab51c61303d15a860f290cead3f15b42cb569d82e2599c70e569b802e02acb3f8ec0ad33051420196690aad5a5eb0381d4ad2b05ac70e9693819e5a462268094ad1b05142018554acdb07bcb4690ed026e59b2b47c0cf01295a360fd90b9040244046c081ef003a07d486781e90c225a02b36d66d065d59beb378ec0ad1703240555689819e024ab36cd812cda1b7c076568781563b02b36c0e101d2407c07586b705e659b4b42c38d20e959b609b966d0a4243fab41c4230852025470e56818be203b2b3fc18703063ef4074901eacfb12e425f83bd21e959ee1ca83f1077959e63839677871a43b2b3ac3df078959ce253857eace310a487e84d921e959be14690f2acdb060408c8fbcacd70fd41e956698b9243fab33c1872ccb53ec760566380de031c04a5661894e15eab2fc0712305597607181f0aa4700f4a91565b801a004c0345659836a0b32b2bc00b002201a2175d22502050b8e17582e30d8d54060769500890f035c243565587fe594e28583d2aca3113426c83bca71f00f41c9938eac9f10042ec848eac9b01cc03a865aabfb080cafe408b80be019c04b801b077901b603684290115592e0638092aa0f00b40678068850b0ffca83427f84fe0a1432d553d87b601843f2953d08460252a86c06300ca5432991c3f70c264c8ab24c5c50355540609c850f022d0c963b587cf064907c609f9500835b07c40d65647842a08342fb564580f209fc05453a587e24e928f5c0d923d5590e14181e7003202a26ddc02b07ce4bc2176c2ed09ce587243ac8751b7605a46e35641a32a49b2b18c0c72c6158fe018802d04c158f697887070f9a0ca2b1dc13301c2040ab1cc5d92a6158de2238094ac6b111c24247df8fbe1daab19c011009a0252b18c06f015158be0a283f50ab158b642887d7067158ae09d8108ac53038c0835605826658123ddd1e10f75589e00b8094ac4b1fa43c256238c861592979d2f3098958860a8961f89361582a7fc3ff29fd587609e8108ac37012c3f083aaac33224c8d88334aa63034ca985617a6ea0aaab0ac0d3090d584e26e94c2ac2310442b1560f8802583606c848ca8771b7ca1d476f8ede150ab05c6470c9a0a623f1c3e1072612fc1e485450fc62092b04c1b90599581e33785f4ac0b038408056038fd2209228dc51b0a461b1ab00c20703d157fe0708133022d57f60d881d4abf7)))) (q (q (ReplayFast.packedGroup 6 0x19fc13c47e98d221a3458a47e58cd656923f1d2230db6193439847e1844a0ab4b05825e8f3f1a441bd822f071e0a623c1cef309f63baa3c0c0a51cbd1dfe8de8799113647b2131c26308a51df633684588b97172c0cc45bba31a46fc2dd477981924d522ffc4ad0b4a15e22ebd2bb237a172e3cb88988b8f1adc35f82f28a8b006c00f84b302b215fa289c34d0669101606783e380e2024a1edc6f30a6a4e321e5c65f2ac50f1e11580808757088443e42879de645d422f916e84c719d4049845483f7465499641bf8206576c080410f81e2546207bc66d236d012633685f6808f093c32d4005809241d4002806300be011a024c00500be5a6a002c00501c6038480f8fbd0092060483a409787ea01a2024c00502760124b2d80e3203e03847de80c9031a3b02043c5e30355012603080050276011e87f81ab0b8a43f2003c0c92cb5001600b8f45009203a480f80f7000e43ec00284bf21ea5a5487e400581ee021c02480e9203e0014880800721f60fbc04b8f45004e011c00b83db02d6018470e90fd2d1e53ecb4884231d8243d401b961a81ef012407480dda03e3d140b29074810f02c40248013001a021c03481350a2641d2043c08700ca005c06e8e1d016243fca7d8ec1016a41d42e781aa81bb02c40599686810f06fc87c404b8fea012a024cfbd00720014880800721f60fbc04b8f45004e011c00e80f721ee13ec043907501ba43d402480b1019e032406b95230eba387476090f90eee1fb422f95030796099430096a081bb001c87d84fb000a44041f780971e8a12fc1c983a90fce2084b3c85448093012487c83f921fa176ca8e4049800a440400390fb012e3d1400b81fb00923874b4890fc80930014880800721f60504876870700ca00e41f780971e8a009c02380dd003a007c6c080bf2a8a4bc487e8781104a043c2a28049060659f491681e521e610ec22582870cb507ee01c83ef004e011c00b90fd2d22387405f92f1104a06ac2d896790a8d021e88090fb07de005c0b88263010e387487e840500c25a4207bcfbd002e03dc03083f307e243e487a9683037e001c87d8f45097e00e4002910107de025c01380472c3506fe05f80b9078d03de7de8039000a440400390fb07de025c7a2951709ee021c83a80f721fd021e0138047002e007c0b2817104c6407c70e90fd21f2021c0df85b30edd03de7de8f4521fa03dc80f816b031a0f1a07bcfbd01de4c9c9e1838921e6064caf28ec0800f001c87b83f50755001e07b907503f6001c87c426382e2387487e80d32c6d001e00b967f000e3b020fdcf4501ee41d400f81fb00ca017413190f502e23874b2890fc84c73d14013803d000a44041f18047012e030c3b487e7002e098a0fdcf45004e00f4002910107c6011c04b80f720ea030c3b487e7002e07ecb2d83fb21ea098e1c99683074d07ee0308f4503f60f6c7de41fb81ee41d4b4e8f4481ef004c006814301ee3ef487f85cb03f601a40648ec103260e2487941fb8286530207bcf4501d2407c07b816b1c3903de0a180cf21fa175c0d540979e8a04a487681272d09012609a81411015001e06680aa800b025c85c8f45000e12e407b80f903f6098c70e816b203e43f407480f101de3ef4024800521f60f262eb81430ab100160248039004e011c00e801f1b0212fcb3e90f5088243e42f780bf07d61b1c3b48005035a5ac2131c0170026033c04a826321f612fcb5590f484c7100cb5e41fba0ea05940b8901f1c3a03a4b338fbc837f12fcb3e844d21e9001e7a281fb07b63ef400385fe810f02c4061950b088e43e2003cf4503f60f6c7de811f012e42e401380471b02171c80f80f101de1de470e90fd000e596c05880d721f2021c87d85d70ab2155c26d967109b21b1c87a851107ca4e3c87b408781ae43e4058811f0072009c02380dd07d64bc43be80fb05ae59da003cf45012e07ec1ed8fbd0ef2387487e811f007242e4013804701ba00740a1814121f643b417782d701f61df43cf8087037e534c00390cf04c65a8c87b426387c20f22043c047010e02249788dbb07d643d487c84410bb62dec29f8b7e84b3096432682628ef3047c85c804701ba005c009801d2a0e033c0498141230608e4876822505ae03ec3be879f29a65a822e3c3db1f7a047c0238017002605ac70e90fd2a0e033c0498095088e5a540a181410472108c87c90f521f643b488582d72a9e1df43cf87e9037e001c1d243db802603a480f816502d641d470e81352a0d07ee03083db07ee100420183fd21ee43e487d90f5025601240fd8fbc8093100c87d83fd21ea0fdc87b8393080243e41ed8061002e13ec02487ed2cea117cb4341fb804e011c00b80e9203e05ac70e94fb012a3b042118782812f3d140138047002e004c04b8fbd01d2407c0fd85c720ea04d43bc877f02d6387487e9507019e53ec04a84472d2a0fdc760842321f243d487b878381724e3a3bfc135097217cc87a84bf21f643f420185d70ab11de66c0812b025243ec87696810a2a5a622e3cf45012e3ef40748165203d144e05d80b5078f599470e41fb812e3ef400f83db0b8e43dc2f990f507ce43ec28983d2812f007c0fd90f70be643d404b83e707ca43ec87c965521fd025e0fd90f7012e0fdc1d5c01f2ca643fa04bc1fb21ee17cc87a83f71e8a43ec25f8097078e43b43bc84bf07ee) (q (ReplayFast.packedGroup 6 0x10cc01291f8ae9f009c01584c8ae9b1894373870aae9719b42fc562780ba589aba4d225020d4c1600f802126095d1e2388824ae8b043c0ac574381ea1312ba0c4ad0d8d153e2a78146ae7f00841d89698a3ef1b348fb573da4d246c4b9dc5650c860cdab68c6cd2da1511e2499446ae6319f4b98416180e20582a77d53f074653ba846d08d02e23d72b9cc3a301ea1322a77c6cd0bee0bd431180f529dd5cde20c845b08a6173406983e32bc547de37491f690c7218c34e573590e60e8c40884c0ae67043c0b054efa9de131ab98c4710d315b0e0e9971d003655e2b5fc2252d865afc1f8825aae5f48c441982750d3650b60eb942c8f430f4431040098f420022b96c62328755cae34686f90c355ca629a84c4ae4f1c5c415883110d24994320833aab371b34acd57258c9619641305723806200b412c572183ae186ab8fc4250d395c6e00d801f02b10e661cc971aa8931ba4a24571da7c650ecb8dc3fd07795c6600f8162a8db1b7ca3657178d622142a42c6eb29095c563c7817eae2741ec76381871f855c460448669048d5c3e20484329c3f3d1c810816b1c3d5c367b18e3902e2424ab85c5351a611ebea1096fd24d21ebab84c177212510861cb8420ae0f3f640c38edaaa7b4224a9e8fd0ae0b38340bb8f2eae0704f4a87570182da3ffab7fc22905860d1ab7ec49508221592975c67d25d55bee0ef969cadf3189434d56f786fa5bd61178344ade757842a98346a3771b7c8dd444f9e9240940b58e22887b10f4227865aade320cc34e56ef892a5ba2b76c0f91ec55bae0b981751ba55ba62068564adcf593404a56e582e605d46e247c3861e1f0c43856e3ab52056ab70d57900e20982b6fc0d101355b7643987bd05b95b6e76c9093030e3f5a8ddc66d0bea46ec2fb56d3ada641d2ac5d58b0be95b66b4c96a107794a3e00d928eadaf0e5c1de56d59ffa05bc6ff56d39c3a059c80f56d18dd214d438656cf8c4606f42fb56cda0f63d240b29024ad9701141e88022ad93081c0f34e819d021592b63c0d307c5206640c8856ad8b4d54149512b80fe01c422c5123a2563d5425f9122ad87097cb318292ad8312542b256bf84be598ca3c56bbacf617d4b5cc3f72d4553bea778708ad6f196c20c841f083a5acc1de95fd0bf95ac6b5890f6ad670a54942829cad6357f430885f6a4a74874929852ea49b1b5c33596a1242e082c92656af859259441a456ab80ee0a4ab53c62f0bed5a8eafa862f0be95856afe961524995a86b4c806707fa07542fb569d8dce19e4312860527161c2ab4dc715092a219a1edc6cd07b546ee0e591baad3317f4afa81d4a35f1b943778cf48c8b1034322885124ca20b48d75395a506126c9ca8892ad2b01c404c55778d6e55da9e3c227278d5a1e09b8116ad0b0c5c38556838c461a6ab40d369015e01e41a355c5ab8a046409982f2acff1b943788bfaacfb10642be52978d8a0b1c94b8580acf3107c0115677896610742bc5671883249d2b37c021073a5512b36c725176e0a02b33c14d250d5996114825aacb75944aa55655a9da5272b16c7172c5913d60a992e124da18f431d86ab09e9594e1fb83d28b971a2405285cb24d556a625695a8aca3006400e815aa6df10349b7559385420864ac98246ab33566434d564b8032089cabc55b5813201ccada5645972610345ba564386e258dca6a949ca75b4eb4935486faac62edc4375585857a0d349f7434b857a0d2cac25637863a1bac385545f8e3e517a9fdc71f27f54a76389929ca76b197c9da55238cbe548aa30c66d28c1589635d93d69b7717646dd561b894a4fe21d2c3e707494e3e1ee938e8e7b08d439e538d8de64e32a25c6f7289550e63899438909b198442647678de21d9aa8ec6df2a3956ee02e950e8223015c08840e181c250f2aa0c2152a8154de2019536a9f315a4add54a58c7253e29d8c6f729494d1e2c793b0a3571b749a351998cfe46aa101c2032331553e15f954eaa8b1a34aa2451f8df6147a58ac0411629585610496b680db02e40364545883a1512b01c0cb2c850f1607e83c4abbf0824b51554387ee550a39dc6830e75538e05c94e2a9c30314a7053618dba4d82436c6ed10d9215638b885490a700bc42955b780de592aad2c13b2a1d54e637c9538a7c71b7c9f1522b8ce256da1f8c1b124550be61f882f88ecf0d9c3ed8766aa9f08741b38332aa8b1be49cc529d8bd2467c94e553d830e3b4a9dad3b52bbd43d616390f4aa474eb4aef551f82e23d32a8ec1d327c61134af7522fa45e5082a8cd5190cbe3422a8cc6350c62197436b87310ea2341c68586610dca32342c68cfb0e6a545e44992692a2705342b155118ac6122c935550390061812a7ec6310c6e53daa75c4030ab1147e34695390a3e1882a69c68f0c39082e10581d48ebb0fac062875ca983034c04d44e98dba17ea26bc4d709d21b1a30fc6fd0c3d1db601c81250ed95166a2c81d4a7ab032c054964526514bde118828f265147ae0669354a37f03441f151bd81964e128dbc0d3088e542a8b7c6470ca6096a885c21323d5440603f807d0cb543de94c81e8a1eb0b1401150cf836254426ddc4850b261d5a6c0d18702aa008a58ac13525ed0e96b0183a491371c7c9ea4825881210aa410d27b0d39202e1f983d48feb13b427586e124150a6e03094fc85270a6c329829284f3) (ReplayFast.packedGroup 6 0x477a9bbcc692a06616ca818c5318d21b349bb868d0df250b492853778972540c2a88c6918a62f2c3888c6b26ee30f2a81cbcb0dd631a498f86cd30ba31943ab97db2b9249445798677111218940ef9502b0bb1d5c2d29538b0b7197c62986cd18ca18948fb93b3a76621ca9bbc53509261bac9968895103a204cc1e937709fd61661ac93acb0af53ec8f58458b0ab19ec9da583d8d9a60f2c29c2252ad117fe5548a7114fa10641ed85ff1529613e44488871006204cc268c1309fb54e434686f90b4a13f4600584d8d9a189433c91f70c061c2460083bf0a621694bad56c1897215442f48d970a6a347a98fd31f0d9a12e42cb8d99309a613c24a96c10dd621a43ea882b110e61449288c68b0a30544b11d6230675613e25c85971a6e316c1aa9136b09b1b34c2698452d83305cb608bcab09b316c15f8c0ab0974abcbe688950c7221a2c24c4950d9a31a432f9847a49e515e443888110d24aa4a2b58458d9a0afc63498438cbe493c44092a92f61610624a81530ac160feb14810705960d0a9bbc2ff2da14ae6086814d25724ddc2b0583d892614d46cb8868b07754942975839841207aac1bc1df0c0960d61b29833857e1c5c24a982f82a660bc43fc5650c8618fc423887eb0630becb68558dab1a220240fc2bf0a6a124c37586cd06ca512c6cb881eb05f0d9415f81532e4d21ae3128602891721ac2459282b05b19ec941470182a22ed41a687012dfa338a380c151092a1c5407c8700af9b1c5439a88952f9a224abc7c6db2f1e0bcab8bc351043a198cb8b54e78d9a124ca7351c386da470c8d9949caf13124cbc457d380e25a3abe7d7972cf65aec2fa96cb0c165f4aad1c8130fd61b34ad184caaf0f1dcc40788712f0d568633897ce898f14d424986cd0fd6204cad084c6a9ef0dac344822129ed5686ad091f6b05744040ac561982960db4b0c926a8f3b1b3424985350ee61e72c14c2a10d35609e2458560b04b225c44a88330fd61a6cc11d5a109916086331866114e1607e434981d9056157ac0dd5c90ca217fac0cc68b0812212a8f3cd9723cd605e24a80f90d9a0af40a8834d0e021594321863f108e0ce2c0ac65304bd604e1d883a0acf359dcb3c8578ab3b22048ca91e12b39604692787270cce0d6c51e573b8d0e1cd2b56c2ad2d5a097a94dc68125355b061aa973aa7b749a497793db2d81333664c8ccd24fe2a52b76c6cd0cbe493c44384fd173e0d6cb76542d89fa221a13bc68d0cfe197c927888924622204954930b153e086415080a529e650b413b580f8a624872c06c6cd175e347c07c9728ac5f14a4b17852eb0170af411083388e030af4366882b106220bc3f587bf24ca131416e83390e021904427580986aa1c9ac03c4190bfd13f637485350926207440984fd277647dabddc6232f754a9e312974d254e1a6ac02c369014a3b82c01c6cd2da25d3468f58018cbe1b3492788871102204c954974d1a664c2c66e56a783aa5a84b535603840a580abffd6a12f2e01a2bfec36910dd5fee1509420aff332c42388ce0afef5fb45bd57f5acf6149abf9c09504b15fc644a8738afdf196420e841f2c7e008abf6c47117115fae04c969500ea15fabf4c6fb0d8d5f9e38e86fb0b4a17fc913841f2e895f9610e966cafc712b42d28580afc312e42a88cb31a4a022429a8e36afbf05947b057dd806200bc17b57db8d22572637d95c8afb341dc7df81871d855f5e35f874cafab1bf4a2f57d38456196ab9dc7272e7622028cbc82f232d5f46409974caf9f163439857cd90d249a4a2b46b58e261ad2be5c881232a5272be4c67b0cbe4eb2be3c48b26555f163ea97c48d6b529435a886924ca5f1644a959ca94b1904a5257c3891651c2be0c71b0d224b9abdfc625175d5ef68809744af770efcbce52058e361a4490257b98af21af43a657b79766521460b57b596d252145e557b3a68a4c2a3ddc7bb2b09533e0a594ceaf63316cbd7d30b18795eb659a930b1625509629a9424af573b8c7f0818721395bbe24a926925de5bbc2b293db19614ffe0de86d727fd5cce8809732af530c2443457a782ee37a2bd2d6cb27315e8e23b9172a69b4d34a3857a190061812413c477104e4c2abcfc37d26e15636375958caf3b1a3430c54e78dd2539c8fb54778ce651dabcdc83310755e6636b866b0bf95e5e01980310bf95e5637d8524af272a5430f8aa8af230a141ff93deab1703248e0480d8c46562a387c6cd0fd6204c387870d0c461aac40685f4af1f0c5cb68572989265ca2bc6c41908b15e2e2f4868308222142a3ec5e928f95e2629a9787a3ee5e16ad084c0ae73074ca9f973928d95e0e3e0888c8a370114257851b01e55e06b268098aeff4a5c36351df857e1b448ef5717ae2e0ce294bc2c5252d5df687a86c6a3bf124c8ef577baef6170c2e89092aef742542ee914caef319b422b5777a6163112bbac16b1c155dce07c8922aee30e8cb4b576f881221428efc6f723bd5db60a896fcae774784954849502a25ceabb5c16509895da602180450c415be633c96f8a9cb1baca72576780ce079aacdc6eb2b355d969bf8528aec71034218559b8576566abb0c6df11355d7e5518d3b2ebb077c42f46058cf218943738604aeb71becadf57598cde17e2babc63b08615d568a685d9228d5d4eba985dd0bb242aaba9d1790bca42c2ba8c6430446))) (q (ReplayFast.packedGroup 6 0xc7415d942701f20d6ca558886ad0b1564295536b8d8a15fa87dc6eb0f8e20745cf831d06e60c325cfd3b1173d1c06388831d06b6566a101cb2b167e124c2f48700829f0dc4a56404b829e012c10187a18ea23062101c14f0ea2080a380c5350d9a5e1a101c04b0f42080c24a82bf0dd61c5c36681510e0243ec31f86390aca20b4418972724ca0d8cb8b8b45155e479e1569852a1f7125415f871726d51e860a78751009634e402587a11a4a14d424984b90aa2053c33586d704060afc37587170d9a568487d96bf2d0a2d145da822106c60d348f350fb9a4a14d425c85510e2e2abc1a897e11b225b7ca6094e721f61a5c8a156858a6a053c3358203057e012c38b96bf28762d1431183631b2e539a3d0c14f009619ac10186cd09721f942c687a11a965a14b5f91a9168a2ed418e96faad0b1894b428cb2a35350ecb61971d27c6074c11583ad2352485c02f97f28f43053c101804b0fca163433586d7057e1c6436684b90dfa517431187a1176a0c741a680f92dba58da3d0c6fd28ba18b4311840f19660b143d09685955e08741a8808906ca0afc37583331c621f54b6f94b90722204cb4247a18dfa5afcb61971d03ca194c3d0545d8bea59ec9d3536b90d220acbb68ce28c0f19ccb5f404b84061c5c0a784b90dca012c3038c0b302e2d6433587e50b2a4dac1b58adf28ba2944112951ca8bb181c101804b18161c5c0a8867b28ba20b441892652e2e10445f5545da6162faa9b5c7170dca605c5ac8151092a1b34a4e889511261fac93491b12e7a61441a882b92e722942303c14f04060d9ca4e889300961f9430384b90b2a46c49348367057e1b949b5945d06ce0afc54f8b3529ee21541a6816902de2e9c9f181d3089a09641c78e04a6d70d9c15f936b28bb1254c28536b8972165454f82252a3a52945d34607a362553a205c495057e1c5cc25404b8096053c10186d72b4219ac205836b15be5afc5288bdb2afe225c3fe927f17d5103e256945c88172f6c330867b127624fca4e889711261ea48d881af14a25afc56f834b26d62d621a5d49d112e20cc5ed86610cf650ec160c6230d3207062388bea835f08741a8834b0c0e4744b8883330816103c0d781f903820b0400457b188321634ad086b90af1012e101804b294b0d3418e8367057e1b9438b97c5294a566a025c20306ce053c36b866b0096527444991b12a9e28f4ad096bf1592052c42a404b829e1b5c25c95a12f6a012c340d3e32e3a50ec0e991a90036017c10997f28097080c1b3949d112a204c44b883310060afc37287170d9a5ec455488bd117229c42f486812e9a50cc312982129ce0c8418f84970c061a6c38486990a7a0314238804b2ce95ed60a786d72b4219ac25c97b527c65c740e996bf2d8659ec00f80210ca64e6435f957728da0cb408157b5829e1f9436b95a10cd6080c1b387192f62527444991b1029629c415f833b10aa085c515868f090a29f432d84710ae64102bd8c2032f43087433d83510ecd553e1a8954ead7f0ab4b5f574583be1f543e3830ca77712542498d16a1c700740ac4203829e1d44101486d86e62f2a3f6c47118791d7631286eb248e204c30283010e15080e5e58c6b06e631ac3898bcb0dd6257c4ad814f0d9a527433d8897112a224c40188331026080c27b90e318ca17a4312974d0c0a21b43848321063e0bf4b4d886918b6125c3f2858d185a198434d869908e21d743f69674a1c75274449926927765ec2101c81317961bac0a786cd0972154462984930a6a5b44c1e91f71b2e0c5c17e82b90c465ed487186db0cd650ec2fb84c701ea080a9ddd49d112a20745e586eb029e4ec462984ad23be30f457980a5277630b420484710e7d4eee3358c3d014a10642c6857f30ae3b8a8efc68f112e20cc404867b095a1bf461e91df185a11c4330931f88121a649dd8462a3bf19ac36b87190832163432d857f04625d120a7c6cd029e477c98f9841182e5e846055841829e0d948ef57a18cbe493c44092a930814c7e366931f0eae0d9460b8c010dd2613cc0456c1aed620faa24d6d106065122ae7c1bd04914c7e98f8365182d4c7e366931f2fb6572433b868d2b9e2b7c609865f0c4a493ca79888904d65e82ae7c363167e270e32f924f1112221c401881313854c7e366836518321b9432f924f110246548c651df829e31a48ef931f18b62f2c3758711308a612298fc71b17961bac38886cd09724c7c2a88c53092614d4c2d86f9021a512c40d87f110e25b4418e82fb16d2219c6b786df26ef03b408d531fafb65724579868d18ca197c312924f2b86220a8efcc6b17960dcc0a749c3ae9a0c0430249c1895a1604c309226903f052c82147598fb60cea0a7d377263e1b3440f875730ca5b040a78c171802304cc0485350dd21894ae7414f8e2e0afc0a78d2330ce35220a7c2bf0dd61b341aa980923be539444488871102270c4e08d1f0932125c40188331026478432f86250cf2181434d869930061c2419a81d903ba0c840a787590eb9619e31294e6b0cb12b4bed95c90b4a19442c0814930ca305c56f865f26856196c318d4916864bee312885525f6220ac31c2bf24a222048f083550669618620c859c903f1c5c25c87572a7216942a89861182e207c69158618d9a618427e888730116186366985f857e617632f950386aa052c9d1542d86aa) (q (ReplayFast.packedGroup 6 0x22049548889246232c268bc04b029e1d4400a84b9307e12dc2cb8d9925d2052468b536ba55251c26c9c711174e364c54f4d99955a2ecc07c83571ec532c6a3897ad153e335444dc2190542511225bc0150096053c3a884b9096e1674ada981b1962226ca128ccd868a0d0c32c936a9137012c0a78751002a12dc25c859d2b6a32c4c0d979f0572226a658caad19622ecc04483571c71226e25c85510dd61b3438898111112221c3fe881d102633342499449307912de0258015096e053c3a8889b27b63664a12c015029e1b34c088889110e48c4409942530060c745648a3d175e52ce1b7975ca84b012c25c983f2a721a3437c856d2dd94f6e02597872bda0054afb814f2b92194c34683410d765cf244dc4190096053c33697c0802b012c0a787510dd61b3425c94530586488c1a1864d029200549ed86df04064ecc0e8958d27da0c5ca1288732dde226c69b54258d9a12e438598030c461be4a2e53db80960b0c1a192230ca6053c3a884b9002a167432c97b90aea17fe3a19760802b012c16183430292488c11a86590c9a514c0a787510d9a12e42ff85970dbe5f7410181d12b1a4fb418b93b3002a1be4c01887311363524b7d8b4291374bbc9ed9455153d005638f889b021e00529d9c71f0df6043ca8445ff8096488c32982c30686514c0a787512b9217fc6cccd99168517fe0a7804b2446194cae482c30686514c36684b90bfe54e43a686b704060744ac693ed062e197c9d998028bff012c1618343029e488c32995c92582108c32694532bee15b4ab793a52a8a07b42ff835d226e43841858fd69a2f1b34388865f249e221c44092a928e22e9c54f831d1b260d64357959a896f19b4afb83450686194c11a86bb0d7e0b2c68b4015896e00541d8966f2376114c20096a29b33053c3a8836f284910966cc8fe12f5243920a7c04b09721d5c0a7958f176a109433991d52c4a0524c1f80f929662d1467196ab1a7257b4057878186de1e02b55c0f905761bac36684951ab25bf4439882b2c6e1facc1154b3a7ae0b2c36282292bee1c7ca594425829e563c5da804b0eae12e4557983f01f20d5c7ad836f084a2d12ac7c14f00961d5c25c86db28a64f3c1618b45155e0d0c150820303a256341b78912ab1b038cad2885302060e44926c05d056d244e9f6838b0f3643cc0b98f4684070b0c17b80e32ad9053e0a7804b0eae57dc375871f0d9a12e4101867304524f5c8ea963f2c4a0ae435f86c505961cc4ac785952dc257b42b68573037a0dcc33d926b112a1efc40e958d0972244c5cf80232f9e0e841d6924cab1f19cc398814904525684a3081bd2afe1bac366889511261efc6ac8ba72b1b0c7407c82dea96719cc398963f0c0e0ab4a3091cf039e023caa6844d087e5a5c34796a300a60fdca594b89a8020e42101c04b0eae053c25c87132bee1bac36b866b2d425a64212867b17120d141a18653046a0ae435f86c50596345cb3d93992d4e1cd40318897112a044c2ac88030fd614ac10198373019345ebcb973f2fe52e260258757029e12e4c1f866b0dae57dcb4c87e52d421c4c3758b8905721afc3628d170b2a15b41b9949d112a20749268551173e60f407c8f5b06ae2a52926d67b3076563a6acd269092a159431f969a9713012c3ab814f097210943f2866b0dae57dcb4c96a10e3e0d0493082171a2e16549e2967b0ada1b1c1b996b1293a225c44a92311ab22e2451e4d5990261f1c37586cd063a0aecb1b830f0e1e188c08585310c3a149c37f4b8995925fec5c44d17809612e4c1f84250dae56849268d591a2e2a7a6acc4951ab149361b9949c9ab30524c134d17974e2cd41ab80f906e23d6a212c6d72bee19acb5087e50e3e08bc97493c3059610942ca96b70fc71a3c92696152d4e017cb6244258cd61b5cb4c96a10876196c347924d2c2a5aacb9e414f86e61d5c02594530fc64f3c16186db068649849118235029e345c24a81490dd61b34bf0842491db49a42b0442585860d0c0a497dd0e261bac476867b293a122c44b889511262cac401881324d246442b286fd0c7e2cfc434860505fa5d320a7c4b900964f3c16183432446085ca2987130dd61c7c2ca96952f0e15c42b6956d0d8e0dcc0de84250d5e124c6998d590d12053c44b87a910661984428840914fa360e33082a12e3e09126acd78f1c8534ce3758b031932053c37e8897195a200cc1b44258096514c9e79223042e193425c82c306865a54bc383732ada06f486784250e261bac38f86cd1a663564344814f112a2074434947d1b060a84554840f27622a526c1c633304a360c07a9387871648526acc7132f1e52746ac9386884b1c4c37586cd09721acc3588d332b1a5e3c344814f112e225441987eb0cc22144213842509821a6434e85350c46189415085f52cf65e4abc7c0891455563670d830905fa377c9bf8e289a6729c45818689029e60841508897304a1ea412181770489345e36d97dd0dd616344ec8b35153e0dc4344814f0cc60a8444b8895246220cc409885f0d36075c0ef86231a6646ec30d80e30dfa5e3c68b4d9386b246d46c9958ca9530c7415d835b29515fceb9e9769004550e6a1c8560afc3609c0a757b58dfa4e62bc3c2cb02aa0d0ab9ec66d2f2e5a9cb9f805100455ce60a081aaadbb029476a54258972154496094251a4552ae3668d51176a) (ReplayFast.packedGroup 6 0xd8436684b90e921d2c3a28d690e2e34cc2a8814f30be13f46914d33857e00541b086cd097227040a49863168621543eb87d510061efcc1b8d491a664a9c5d94d698dd61b3425c8c6915e64944444888710061efc40e8813306e31945cf8b691a66314c2498535021a47dcbdd85009a67257c4e04b9f8d9a52a24afc6df1b325f9c336859c829f053c5a1495b800200541b086cd18d6617c6a844fd8296124c29a810d09fa47d245ec2211ad113f627e8d72898f515c5da41dd910e49420a7caf3285a2caa000d2b70cd6077495b8001002a0ddc37583610dae0e14a4e88950f7e204c263814f0cf614f43808ba6898f00541b0949d0dd60b0c9b2867b098e1c0454f44c78cf6225c91886eb002a0d843808b3505420864a108cd4896f0aeca1c414f912649a415d814e83bb4adc33581dc85ff0864150824483bb4adc000801506ee1c641b086cd09721b5c3f295a1070a0e24a4e8897112a200c41987bf103a204c0ee82ff0a7a12dc2638b9e8a7b1b3418e80f92c6e5b3c16f44c78dfa19eca2e862311790bfe00a8361293a225c40187a90ffa225437584b905860bc49f69365037a03d4b1d84c72b4614c417f84ad081e1b1cb5d8d330a4e15b41a382170a7a28acc1b8aa88a7b0224334824524fe0a8458942ff9656326454a982104320a84044824483bb00541b0949d112a204c40e87eb112e200c15c82bb25be077425b840f173d077615c86b30dd61b3425c82f127da4d9486780f52c76026426483a30bea188c38582fd05fe3e4c7da81751bb1000695b80010cd6077400a83870a7922e60e993e3089a096229ec7330dd600541b086cd06fe5114c29949d112646c4aa79835153d077600092b703ba1ccc00a83610d9a0dfc29e8897112a224c419881323621b5cad0867b117222f6b1b8b7b0cc25fb434c48b9857e00541b084b90c4618942fa967b1172534c3ad81d721f522e6ac28bae8eb71a3caca41dd802a0d8429e81dd112914f6375926c83bb204c95b80010db60054ad0873306fe09941c386eb0d9a225c44988332362553c0ee870b0e120c8418f853d30a622f445c8a71304219ec34c869b08fa585a0eec001256e1b6cad088932362553c40e84b90c4650ec31293b115522a540ecc6fd28b9000600a8361293a4adc335800118b6224c93497ae800300541b0949d112a204c3df92b70d9a00045b4831d057658dc07c93ff05bd000600a8361293a225c95b86db2b4230b433088951026207441988030ffa19ec4af895b0e661c4c36684b906fe4ec462991df18ca46a4312974d0c0a53640ec81dd14be1a6419082fd24fe11e423e94330ed2000424c84970eb55116375801506c21b34a2282bf2892515e18e834d01f21eec16e5449b06a2e9aa22cb6918b60aec24a814d287150961a89710a7b705b442453bb863a5b429b5c4b918b634dc2cb815d06aa052c81c52a7863a03e41a682dca3eb088415f86eb0d9a124c43487d510aa0ccc0b6879c9b331c742079101058e05626c9c2bf0e2a60ba6b5c0eb023535a68fa83329a2f0d4cbf24cb18d9a610a3e1c7c32da125063288296927b4ec440e97f0908f19eca9144fd857e052496088551ade211a025c68d0df25c8200ac01509fa305c3a88c190dca012c605867b0e01244e15c97cc8e030534be187348097005402584fd182e1d4460c86e50e2612e4bc387010b1a24f42a88c010a6a244c5ac810701f232c46b493d705721e72489d787122524f600a804b09fa305c3a88c19127a2504380858d0cf657dcaf6978700461074372871f0972244c5ac810701f232c433993d723aa5894303856d15be0dd493588952f9e603cad14cb197b62944ada83570112371a489c75118321b6ca2993cf058655b456f8a5106860dd4150891303a25632380c01509fa1f9460b44fd802a1b3427e8c0b17d6197cbd944fd8e0200546588b59284e22244438803102613f460986e7309932c600a870100961b349e7922314a2194ca2a95c918021ba4c274701802a3064372801500961b343808b5906b61c9c44091952e762faa424c6cd2e511c06a2993cf15be2944344866706ba0dd49d644b7975e60dc564414fa8e62e9a00ac04b029e1d4436684b9002a47549e78149096e1c0469b8bb30e2a1254c1f859701f235acbdb882b2dfa3382380c4b7029e012c00a93d70d7e0b2c9e791d504522124a9c874d0c8e19dc0ad870100e2097a424c4b70096053c00a93d7059647540ad807f0e8e012c23080148f031a4442447018d9a0a7cc0094f3063a5efa25bc04b002a4f3c8ea95f7029e1d4425c983f0e0227f44fd8bb319c24a5407c84b726d21e045a14701829e012c00a93d70d7e1b1415c86bb279e1d4425c8cb12a7251bc3a686510af2167411486cd0cbe493c444888710061efc3809461037a60dc5d7831d06b60b6a380cac9167e17a43804cb18096053c00a91d50aee1d1c23044b78d22118213bc35d2e190056025814f0ea21bac36684b9002a60fc25b85971b321c44c08888104ee4eec6c9936b02920d0c15c945684ef1b3400a804b029e1d4425b84b9307e165c6cc981111024aa44438813111220ccafb865f1a2e32c40a483450686193432982350d760b2cbd6867f04ee5a9cc009401063a4a9c5d742778df65e9413b89929963053c68b86cd002a012c3a884b7097260fc2cb8d993022))))) (q (q (q (ReplayFast.packedGroup 6 0x41c35f921d063a03e429483d1079a044c6aa8063026e18943178f58884b005429e8d73084a34c408685350f862f0416194531a662d3465f8d6f070a50747f085d51fbd35be36f866105e64d9417880f5157206f442480890542086440a87a904891f0e375831d05761f0a699ca1d1436161425c8d32884b1b3432f8425249e221c3df881d1b32274e32f86cd249e222444388130fd61ea425c82c328a6274c4248de32da1274e16192df13a627546508b330dbe3d3cb79820303a635bc54e4f4f9666170c2e680af19a611c40528eec9bc70c5c07a9214884b197c3668425249e221c3df881d1b332e7c9d88ba4884b161432f87110dd61b3425c82c328a6493c44387eb1026362caf1933102aa4b0435c84912ada5f748678425070a0bcca87804f1a65362e2c284190972173433686df29a21e744ea8d329ae7005429e84b9095a167cad4891b1aa2287450d8cbf2de605546b98bc12c520c7407c8cb70f4e362c5a68cb1157208a43379579015e33b40e48471014a59e42ec8e609b170ddc9b88f4f1ed61afc2ea97649ae756a429e871d09720b0ca298b4d0dbe103c3408d5510fe2ae26a8c65f0d9a0054ad4924f110e1efc5cf888910661ff42cf84b91aa22e0c5c7840908e24bac93f8431053e290c0418d69845256e26a8c65f249e222440187a912361c7416194530dbe103c34080991aa235a4c1b8ab31adf0d744ad4d6994620d7492b4d51961660dc65c493f8dbe4fb229ecd51127e0b04a4e889510261efc44b87fd0d9a12e449e8c9f1ad22e8c18e82bb01f20b7416f8357037a2a6c114866f0a7a55e435d92de9ad335a42e187f119a135a636f89d1139e463c10181d3153649fc6684d51927e0b042c2893d293a225440987bf0d9a354418e82bb01f258dc16e82df0c460d5c0de866d153617dc114825b0d764fd26a8c9d1139e12e45d18d338586463c0ab81550cda1b7cab88202927f56a42cf84ad293a225449f8cb790261f1c3df86eb0d9a12e418e82bb01f258dc386830f05be188c298810b037a14a429386b72cf617ea49fc2c12b52167ca4e88970ffa12e449f87f1171a1984ad4859f112e200c3d4871d058632dcc1b86df081e5f743408ab101120a8410c8245140a5bcc0de8202996f514c58c493f895a527444b88031702514c5849837196e1bf4bb042fb8dfa14a2160c6cd30a9074600a86eb0d9a12e4160837318ee1c4432f924f1112221c44087fd0f521fac3df88130eba2e7c6388b7103a230d436f8d3318b2124c42496d10f3a03d418b82fb0cde0bbc3b9893f14cd34ce61a859f1a663114b8e927f14cd074636695a918b2124c29a884923ee5b4426080f50c460c5c1d182ef27c619b40e881cb28b134ce37e84ad0a8a0f442ea8524927f06f4320835d235921c692784c7ab4e2202160c4c7058221c463b493b858e1754b3c4871986a1b349a58889110e1efc5cf8b710ffa12e461a8871070e0dfcc298a6724fe3112438c65f186a21c42ee85d9188a10242388431213205d489948718a8a44dcb8e835d14cd0b0636684c7293a224c97798551866225440e88970ffa4ec4160859f18861fc6330840908e210c4baa81752ea5131e36695a9098e31dc62c865f249e221c3f587bf10262e7c5b887a18cda1b7c3ce44c7ab521b3449e985518ad0d2e086853509261bac36685c9276235bc40d87f110ce21c4c1842c198ae4d2c61441af8762114a00ac4c700021d4460c86e50cf600543808c0a802b131c00087a1098e000449d893f002a0d8433d949d112e225444987a90fd6204c8d886d70cd656845ed86610f3a30041608bcb035e29441a5958516b11e7636697888583000400a837715be131c1b0949d0dae56845ed866b112a225c3d487fd070e1b943ce8b5901f2568c6588a510452473c0418d3309760b02699cbdb0cc210cc5ed840917d50b06330801506c2527444a87eb112e20cc33d80010d9a13241d182c10be932c61ab895b84320a84b88479d800200541bb8adf098e0d84a4e86d72b422f6c330889710661ea433d83850e320b0c1a582f1081e29440de8c130432360c94e44c78002305c00a83610d9a1d5c1bd837915be2f2c32f93a0829f0c74a494001898e1e740a78001002a0de469c814d09720e1c36b866b0fca16544ad8aaf11722ed4b558ce292b7053c2638001002a0de469c814d06ee2d141b0821905421ebc671487f8c4a077c8cc479d8002005426383791aa2053c25c859706ee0e14a5582c30dbe4d949f682f1155e58ec867835d1fae43841839118898f053c00086eb002a0d8436684c70ea21b3400a83610dd6053c9b584951b26053c6588c68898f31acc198d3885035c9c43f414f80021bac00a84b9029e1b5c14083792b420e1426385511a4a14d4086895b176a0c7415d80f91b1636243ce495b99660b0c96f93652b8a026455780891bc5131e000801505020de40a786d72b4232cc1c28377168a19ac38e83610d9a12e42638bb5063a03e4b7d8d4b0dfa5d24671848508e23d42263c71d0586103c2634281829e1d4414044fdb0765d6a140c001029e1b5c00a8385070e56841408cb2898f352c8d4862503be4664557428198d60afc00a83610d9a0dfc263814b30a62abc1a8821d01120a043eb87d90f521e3c8e8817f037a03d4177414f802a053c1bc8756829f00544ad837b0dd6) (q (ReplayFast.packedGroup 6 0x188cbb8451386ce527444991b12a9e561452041d186ce4a9c0e8936b0816144c9d8815107562c929d8c367268f1bac15f82808a270afc1b3949d112646c4375934702a2144a9a3c28117350746953836708160cc40e8934726d71b2cc2a534788164b7c5cd9347164b479c592534782960eaa96fc367196f32dca4e52a788161bac19892a70d9a60d40e852a786ce527444991b1254e1b2c1aa8846a54f553c54751d38cca5dba8ccc0a5021a39ca87dd647065d36769a3935093b31b1c08782cc93af188c0ec8c8e93530764682440b8db6102a406c47b101a1a624bcc6cf2c6d187e0e3964a881726a41b3949d112646c4aa7889710661ff420586d9245643ec33587e52f2e46644eb8a6f16f225e430f49d78cf60d9c15f866108f61a6431185f5074610d421586430ece05bc19d49a986ce527444991b12a9e102c3aa90fb153e19cc8c990fb0eaa275c4ec9199174e187e9f189a9076613941c5861f28d926a63f288b983a6559c9f1440b8db6102a3e1c47708c51b6e1b386eb0f85102e1b3949d112646c4205875521f626a44d5954f150e22e436d95210a02165245cd19917251f0e15f815123a63672205c75521f6005429d86cd0dd60d9ca4e889510261c3418e87090c46226441e88932362102caa787c3170e50ec53d4501aa3a074c45c822b2be20e2c280428182a20a0287dd0fb24af162c3f251dfa13a05d472050fb8eaa43ec8fa8367293a224c8d8867b0cd6495c36b866b06ce527444c883d0cf646648ef92a72d86085c0a5887ca54f2dd494ec47b0ec5495e1b3814b2b0a5e8443e8b951512085cb6151f58dae56828efc367293a224c8d8954f113220f444b88330ffa19ec15f8a6b0cc211ec34c86230c4a17d454583a328ba10ac37e8643150a094c3b351c388ee11ec63c51998cd60d9c37582bf063a1b3c1a697c50f7e204c16d93ff2c6d094e330847b235a16f43218252a1f71d5400a853b0d9a0d9c37597a123321b6cad0866b21f6527444b889511321ff440995a3107a1c24311943b0bea29a41d1866108f616f40b88434a35b11ec2de8175086146663aa80150a761b341b386eb0dae19acad0949d112a226440995a30e1e20f4384831d0c4617d41d1919902e614ec78285bd235311ec5b9519986ce527444991b1112e1ff433d86eb057e53f4a0387670c8605ac0b284331e0a2dca8aac899107a556a179c62305e61afca2e50fb86ce1f4c7a7c899107a1f0a782c6872bcd0a0638b86cd092a0a026f1d7c70f09367619d863d0c8654426ccc2bf0676215410e8a2e9b17043454d4d7381fe01a26b7c31d05bd3546208852c9a6749a42b14cb7912646c4ac248298a6e16d227ac829236613d21e0c3c123f12ee637e82f894130be427849e98c4a1cea4e9c58b2cc124f623b848522b924962c3858b17291fc60a896e88f8711dc2da47858d0e49aa35ac6cd057e4a9a29ec17d0fb112ee1a68ace88d35c6c1ea42c180be1e12129c1690675092e12582530cb5074639980150d9a07441b384bb0582527423488951026615468d93bb175511a61b386cd30aa0d9ca4e8893236222544098d1b23ee188ca1d954f15490b0616083670d9a615415f86cd17560c7423442c186ce1bac36684b9293a2254449881323620b044f289e92a9e2a94a1d81d327c619bc31196550e120c5c29893652aee0bbc36282c5058e58ec29585292cf60e542e185cd252643d4047845889771ccc0e88367057e005438986eb0d9a12ec29e867b293a22543f582c10fe2124c35a88690c821f0a3f8d4a5174514f600a87330a7a07423e1d3db10f914f625d836708d60b0433d949d112646c48e1814b153621f442a82170a7a2cc230fd5052ad112ee1b384bb0582527444991b10c3e56145c6461f895a167cad4949d112a1f0c33088971066202433d873308e2102434c84630c4618941df861f06fe1d6c65b8bb88c3f167c8af85d90c3d1f0e65b8b808c3f167c8b244bb8e66187c1bf84ba8c3f0b0425d83870c3e0d9ca4e88970ffa56a42cf985323861fc453b44bb86ce527444a82bf0e261bac25d461fa386479c540453d855a55a225dd5a90b3e1b3425c8d9d10d245942ea9163097a12ec7b691552c765fd2160c3670581140687a936487571a241d5446b86e624f2234c67b0dd60dcca4e9655112e22543118625246220243e38d3d061a1bf40eb8cd90c36187c34783bf1676029423584690c861a5ca1041d183a214041b9853c8a371b7c8dd90f5021e489428d450183a2140429ecc6318ee1b3432f924f11024aa4bbb45018d9a5274449926930aa31849858c42884b0a84a48434b8cae0a620d7c66d252606bc01141d1802a12e40e8842506c257dcaf697870a7a50741b9834b143a286c698802306de043429a84b3083a2d34a298bc1020e0c7407c8efd1e0a051498a855486970d84bc395ed2bee1bac366865f0696274c92788870fd61efc40e8b9f174a248c49284930a6a043401184c10a0212cc20e83a32abd0d2e32f871106c25074bc395ed2bee1b342c287c3249e221c3df8b9f174a248c4928023069659da3e1c5850cbe0d84bc386cd279e488c3268653249e5cdc44380330fd6204c3ae8d8b0e7a4cc4021804514121af4310453d884a0d84bc395ed2bee005425c84ad0b3e0dcc6a88a1d1436008cb3c836f0baa2d34a2993711782) (ReplayFast.packedGroup 6 0x27b42c38cbf0bb217544af8d9e93db06b46d287550bbe32fc6d0895f88e233b23e8c717057e1bac0d680090f4213f429a86cd10d2219c3b994e70f4e21cc40786232da2130418e83a30eaa1eee65f8bc10cc24d1c36f8ab90bf6087404483512b9d1e863d086cd06aa0d94a7247a18502161400484b9035a1bac3dd85350f4236943aa85c90bbe286c50e93312bc6488433686b90d8a12d45e0912b035e46ec0e5968d29dd1e863dd86cd035a1bac15f871710ce1dcc439880f2da20c743aa87a117811eee00481ad09fb1d54698433b86ca0cea140c0090d9a12e40d686eb057e1c5c13e82810e4213f4928859b110e22043f5886923c219044f68d1d0a6a0d546d283390bc65dac6bd44fd8d9a06b400494491a3a14d4c0492210cda221c5d686df079f1fac409879c850306b437582bf0eaa35141408363297909f624a84931a3900263ad83cf0012169437d93e509720cc43e884fd0d1a54e43a983610002270429d922112be1eec5c6822104f924ee0528eb089fb1f441e780090b4a1bec25684b90dd624ec00089c102922a0c33c862524ee21e44018603077e13f2541c53b079e00242d286fb27ca2d1c42a81a30fb220f42de847719cd24ee3a983ce8f771eec56747d18ea20f3a340c66b2f2d12f63a9801487a31634c0343cf95061d5c5418009095a1c7436681ad0b3e56a4a2e84bd0a36286c50e83cf06ca1eec5e086df2a3a24ec20743cf8dfa12b429283d1079e011429486610e3a12e40d682bf143633b41b2814b0f7619f4204847117821b7ca8e971d081e03b4b658ab9252e044c038821d06a2022402e962d0912356a25ed45d0cc20024ad48a830d9a12e40d686eb2a22052ca1984bd1aaa076c31287d0897b06b425c95110cc21b34a1984bd06ca1eec34054338d9a0afc1b293a2897b355455c82bf0e2e087404483390faa1f64a19878f097a05faa88c351069a0d5455c86818d022f02a2ec0092b522a0c36681ad0a3632fa541c009097206b43758755000214ec91091f52a9e198423d89eb0dae19ac5418bbb03461bf4a2e85bd2a222e3a541c66b0dae11ec33084852abe2a0c1a880892286548c04d93df80c24f7a541cab31506068c37e945d0b7a544631195111075557eb61971d03a6479c340964b0ca60f44bda554f80121bac0d68755000214ec91091f51706068c64384770b7a20e441b881323624d1c0ed835114f1548e71a97911c6d547638e86df058a103aa88c8332a0950b602e8488a68f19bc36684b927d949060448e4093d719e4312942c8013490400486cd09720cc44f58001268e165c0ae95110a362cec1b181a3029640341c49044aa230dec1b2814b208952a65db9302a68f1d44004451b86aa146a3ddc7bb0d69490624a89ed8d9a1bac6c949eb8ea600269a381ad001235143adc3550d9a146ec048499910247840edc2bf06ca4fba004c4b90eaa0024042c5950fc900260d69347000214ec9108bad13de27ac4f686eb0ce21b5c3988501154e002428d8b3c80130d44331821d0a764884375836326060a843eb87d50f5248c4a4882470486217c24c8497010a076c004451b8ce21b5c398875b0a3652a442d52218d9a1bac18e86b52b3e1c323adc6d70ce21cc48f38aa70cc6544428dc6d70ce21c644f789eb0c46189492085f51a7e072c1d8843b0dfa1a3c3ad92210a35544666d95058cfa11dc34c54fd8cf21a629a3d449268d53461b18ad0a68f12e49a394d10b2a534e3f28756a9a34d1c3ab80010dd60afc33894398e2e054424a94911056159436b863f28714d1e9a383630dd606b43aa94bd969a1c5cc0b8bc102a233b433e84112eda20b441892652e2e479c55c54ab8c460762a54c81324ed09f633f8477014a09f42da81d71076188440494bc84fb02942da827d0f5a20d29c5c6eb0c4a60dc9c59276a94b04e4a49c0ed0225524633586d70a761b343f5881327fd515e1d1862326b5512636686eb092a1c5c15f94490c66611aa24c495288b21a40ee54398a761254366969b280d50b6ae392769b270d946c95303857e4c0aa03c77310e6203c9ffd78524ed4bae33092eaa30b46149fac64b23254fb60e9943b27c65b0c340964b0c4659ec32982250e164e6418b9576a7b733ec29b8ceea777089c0f253b1a36249a4b1153af8dba581a96fc4770d394a9e1508d7388f6198434e4b258cf61a62584c66114ed102e23b85b8835b06b42d8840b256d1b8636e93490776188c9d784ea8db705141c841d186ce61520d6c40b0e6607443ab4009805200240d64315807600e418a4513a876560cab441d18db607421d5c6e109d613bc1da8d7283a30d9c9b58b2503a2144c1b3840b0756527444b8149161220cc33d91b9287632a431186610d3211c466c4b09894e160c97a857f0c96196420f957a87572c940e88513057e0d9ca4e889323620cec31b82170756225c419840b23ce2c226ccc1731e0d2c2658c91b92ad22c2414f92ea964b074428986e106ce527444991b1112a1f1c44b8833101219ec20582bf2a9e2a94540814b1b320cec31b8643164a11c46ce8a76964b1a6423186230c4a0efc55894d30eb6075c8d28a9a8a274b7c205851306ce527444991b1112e20cc3fe867b057e2eac5c6814b07560cec56782170c6e190c15686dd0cde096c12f81c9039e020c2178d9d170110be2388699085e))) (q (ReplayFast.packedGroup 6 0x303a9ded2a927792f9661b81ad17c9523e29d8014a8ef10349ca545d835a2f82a2dc6b90d6e55caa25c35114a951268b2818b1de95116936973b06da2f12a1fc689287d0cde1b48336a87f0dac97050e1a1fa3b6413690e0a8732b8c1b38af4a8670344a85542d905e523aa03c89729011ab61aa814b275a1ab49d153ed86ce30529a9c83d0b714d1e33d92e0a5e70a8413c521b8b4a4f928e5c3532cd9450e23b94db0ec2472a895c4770ec5368e1b898549b431b249284c7188321602637c65f29b531b61bc92230ca61d32632c6e70cbe1894ae84c5d8cbe1814ae1924e98970dcc5e64c3f8dca53b4abf4c2f8cfa19fc58d48718f7e0b821dac3b525e631921dac87118e20ed46258c6d0cf62dae0d195e694c34554abf4871a28621c463281a310e231941da8c4b0cbe536c445883d18da14ec2de8477187d209603b9352876b30fc9798c65076a31bc32f81a308ee20942dc8c2f107620ccac09504904b4bcc632846f076a31bc3328763104a20da22dc07702b10ed65b58c5d0b161b645308c2f076a5f9c42a43b59b4211b45b58c5d14c230bc2c586d925e631940d184a718e20ed427785310b761b9463643b58ce2106497a858b01c60564038845b076a123402e8633241536865308c2f16d6317497a867126a2162c36c84a72256056407184ef01de4bcc5b58c5d0e3a043c90d87430b5929865b58c5d0b164bcc63281a3084611ec33085b910761ff44198c3f090a1d94204867d23b24bac6d18da114c22144041829f042e473a8d5d2dd090d2dae9a38c7118da1b949798c6516d630bc206867b23554d1633286ab0d424d14999534798da2dac617840d2a2620bc445940f228546b63b085b896d705346368b6b18e21b949158c6f0d9650fa5b5cc6d029a4d1c417888b22861b2ca139455235a2daa9a3c563082230fa979c75518de21c632f8c6d0d961d4c4388c70a5370534807528388ee197c2da92218ec2493a8f8d30b01f2125497951bb8dba17da8d6d1b914c146ae330847b0e6a225c44988990ffa49a441e91618862158c0b385b8a00b11c482b48258ff24bbc4128765284e0e8c80251438ea231ba80ec6a5249d401653093e316d53696a6a92829b3f160cb3085e71b3b04ec9054d9785960d226c8c16d203936269a8885524364d826bdd10102b535e641687fd293d356e04c9695046a0d1a695c01700ba0402599c88926952a0e0de84e8943b5d5c34c49ef89364caa4f6c40d10a113d61b684f492bf1b44c04486982e25c22433c66d2e7d219611996ae8223013c0884855a356207e36e8d9c881f1c74207480d8dda4a6a3e8c71928ed09ee33f827a85a31b3c168428186560a023ddc67323251e9e1a6835114850f0680290b081470afcba2930281431024238867d08ce118c05080a307811e8637c979c8f2b068c0a588550f2a47c2320c82b106221a4932864106711d6e1fd85548503083c177427d8cce345a129c5a126610026032942c80031d6c14087a1000214ec004827d0926094c3a89221174513060db81ec85031e84000853b001212e42a8827d0926125424882530ea2346c14084c10e9615b41b2881e898309f42498009092a094c3a88d1b09721e8424880010aa214ec140859d08321c6c37582bf066216040a486df0cda1304694938b0c4a2cc493b8691240a21cc32d8a9b2362085c1a8833889831c6c34686f92f790a0626082810af1130620c8cd1090a5e8a140c74b06ca458213ec00909721bac15f827d0f4200042a8853b05020d546c842f38c46516a140c6cd0e2e511213ec253001212e413e87a10002154429d828105e509f612980090d9a12e437582bf0e2e219c40d87a10002154429d827d28961d44260427d8dd6094c38b82bf0d9a219c40d80090f420004a2587510e2e14ec13e47a18ea6094a260c6eb057e1c5c5d1831d0e1a21cc4338d89070a0bce1b28d9685031d2c6d3427d8d9a1b7c43486b5107219b4aad8c9e84a70a043ab84c1092600240d68281000214ec9108ba50dd609f43d08ca10dbe198423d89eb1a5612e42a8866b04a6204c38795a324ee0c5c07a82f284a7328423d8253090a450a129c8390ff61f5415f835104a62a741b191e716651e863ab86338b1a13f6338844889831b3437582bf0e2e13f443481dd098113f614080010a76002425c8551035a1bac319863f0c7236943ab872f0e5a364427e94910ff6216c406835114f21e849108b828f431b3425c93ed2e6a4f8a27ec00909720a042a880010a761d5c6d28d910e5a1cbc31f84fd035a1bac2c694912f2e20ac43289ef24420d445d68501154d130627e8281000214ec36681ad0dd60afc38b886910ce1dcca7387a710e6203c311870d09820c741d187a117821eec33686df0d691e8614080010dd61c5c15f86d70cd61ad227ec281000214ec00484b90aa206b437582bf24422e943ab87170a761b7c335949108921fec41c84fd1a3a163465086610d6a18fc8d68d908d6b14ec3668867280d13f633594388503002436681ad0502124c3aa851b1a610a0636686eb057e1c5c1409251110e22043f5886923c213f429a87a10c8217542ee86b51af11e863208da50bc635ec35ac3552d8113f636686eb035a1e841409251110e204c3df88890ffa002465086b5174a4d1c54e927f19a50a063d08281001206b427e85350fa2) (q (ReplayFast.packedGroup 6 0x539c4404503a4ca2234394449f8e6e127c35394f4893f49ac350873684370284633821b1a9a0d5410d8d4d0cbe562210dc7511a9e028463393ed0ea2353c44c821a8737188430d839b2ca509d61b1930303be479413a442f8cbe21ba0dfc225111d02864fc89f5085e2aac05081bf25d2552c5a08c15093e353c1bc8751068635341618bb1072a0d6428144b78dbe433c0f2820705e1127e0df92e916820c6444b9231085e2aac050842519bd0e56aa58343068a1aec35f82cb0c9a194c11a969927320e540114233859208cc1a44319aba230520dfc49f063234d41bb81bf1682337c9b480a51db615b476c41bf885e2aac24f8377168208641bc8d4f182a06fc0de83191a6a12dc657866901120a8412295dd0f4506fe24f833d063234d40aa8157085e2aac38f884d195e5a540448377037e0d5c5d886df13ee0bc20dfcc151a8e389c6ca943d1bba27cc0868307280204ec6908e19037e07aa6cace271c220bbc6e382d71761351e9bf838313e527de1c2849e93e7380c6ee8187015e36c2426c49f067a0c6469a81550e3e21345d886df1b1255b2426c0f7093e0c6469a82cf2c52341c07c8157085e2aac1ab8377168221340578e5c909b029466f45139dfe061c72e44b786ba0d5c6a686331761127e25b83191a6a47d4afb8513182a02842178aab13f232bcb4a80891c620d5c5d894532b4e2d046a381ed093d12de25b87568a27305418c8d3501423484960810d1fc615b47f044b7896e144c5d887511a9a2d04050842f1556337c21292a32369144e18c8d35085e2aac3a88d4d06ba028491186532b92305496095ab1a4112dea2983191a6a5f6c69080a1085e2aac5d88357182a4b04ad5449d9d96061c7e343198632353c2ad849d195e1d446a6842f15560d741bc80a113f227d4afb91370b2e1b7425b82c328a6488c60a8b41279a47ec281cd4703da4ff225bc6dd2bee10bc33683bb2d31127618c8d4f0ea20de42ad849c893f077c70d449d884602842178aab2d2a1664920431b876613ca18cc0a10436224c9348149250e158ca388d4d081a341c9158cae84371ce460a40a181422ec4a298d94814312dc66f8e5706c230541b78b410d22028414e96b300ee0d12050c5131a9a30541b78b41085e2aac0eb91930d7e51bc8da8881255202842d295cd1a6902862178aab0d7e46d4443881d0f8e22244198803101251bc15d867d0cce1c444fc89f51a42169c37b810d248a47a41888d4706320c6c05083bf0f42188c34c84710cda32ba050c42f155627e44fa89f713e6141428186af0926127424f85311a0e47bc65780a1043621328c9c3610682395e1178d9596820dbc60a45138ea212de6a78373182910be1148513176219bcaf88d4d0dae10bc1b08341068a305415c81490ea2353c378837116825afc66f948311265cea217d5f11a9a1b5c2898bb10ea230546a782bb0de249b444b8893106612dca418caf232657c46a69281096e144c5d886d70ea2353c60a86f124da224c11491cf0106225c3fe81cf0576520c657867b106619840e4842e896f12dc2898bb11b2a0b54af88d4d0cde08a40a4816923aa4ba41c383891682473c940814d29f6433c69a95b3297e3c7c790826d1cad3656af88d4d0ea2353c60a86f124da22543df851317620aec3378d95029247541c39281029a06f469a95b31a0e1b5407c82e09b2b57c46a686d70ea2353c60a86f124da225c41988930a262ec415d9483195e36548c9c29f25d6337a6cad5f11a9a1d446a78c150de249b4449878924d219bc2898bb10452473c041817f01f2341cad991931a6912deaf88d4d045212dc1a2814906820ae460a86d70cde144c5d887511a9e1c4c378867b24da225c44a889310661f1c1869483195e5afc3308b4119be1214238840925d63654133919ca90748acad08d071a6a1b546ac44b7abe2353436b85131762520c657922b2b42341c69a86d5092a0de46a7814d096d52fe0839629297d520eaf88d4d0dae144c114875106ee0e1c60a8d4f1682473c94086f10cc219eca418083039e072444b87fd106610be66f8409085d57c6af88d350a262ec432f939311024aa4ae655f18a262ec41ad8c150da6588c4238d4f06f257c4af69205168202bcb6e8cdeac470dcc1b78d4f16824814af8488f8d22223aae6c14d2b8f57342b151938ce6464c0a695c6abe30de49eb86bf0ea235341148345182a144c5d8835b195e337c2428471226645141b785990ada4f945a055dda32a5746a268cde896f144c5d884b71829144e2898caf2b9f5bfc161946d26ca46e4b8155cd8822337a289c661279e08a4a298379168230546a786892542225c4198512a7a74f4c2b155c7a8e2158c683840d0b2632ba919c71d2e811f6e35986ab06d61f6c919559fab3e1c92ae1d48f1a9e14cc69755b98dbe00c401782f4ab4f1b7c16197dd2bb9567e5db8338a92b0434a4a54a38346528aacdcc070002315aacad27b2a0951d60a994750d661582ac7c56510621e640ce558d8cfe60a2ac1c00106a6295aabdc1b3046d55ce0a58338aae31b9cae6556f883216142295567910e4e42aafc0011821553e0008bf0aa470ed40008c1caa3b523c2db551198ee000461153bf83464efa846c37315a938ce8468e32a9df04d429454ed97d206b461d54e7a32a4a82a72cc49035a2fdaa5ecc61035a) (ReplayFast.packedGroup 6 0x22ec25e8963128a1d4c4fa899b00ae015402d85b108ee1564246837b06ca00bc019915322b612fc7b444bd84ee22ec25e82771271254e4a4800112c924e645d893912a60004144896492a70a244a449398a761b34941892f0002254a466c6e70c4a49da45dc9550ea226e4406888123c225544dc802d006224cca1188af04bb0894337825c901b197cab24277901a4b0c1be822f04ee0d12454c93912160c744ef4277a8a61d441be822f0e3e003400588c10f3e1e043a9815b00ae016c2ac80590d222304454832f005e00cc2b685770cb6197413b91231176231e4a4891f063a283245dc6d10066015402d848d005a115492792ef118e22ac453931b1175231e1ae96da84ef00bc01689b904ee22ba460c055001602aa454c057001a002ca4b97db02b520364a68a15137a514c491831d00b2015c197802f2ee63d5c406802f005a371402b80551e9a59240ba8f22901b00bcbb98f548d0325344de8a15000225a230bc2ad2e450f5e2f19058851f00bc019854909d90a2636b868080f701ec33680371cfe54ec1448fef019a487a144c61707ae0a3c6f3828900f600dc73f803b1f7608242f585ed1fce3ec421488a9047a3f1406582b687af19bc03d428f851200dcb188e7e851300dc73f803b1f760a0c03d864d0512000c1478259018e01bc8c1428f80763eec14480031f6200dc73f82831f8a0a3c11e95b71bcd0a3e14480371cfe00ec7dd828d00f6191ca9d88c1051e23343a686fb118e0f5c3128ff8851f00ec01e880c851354ec01d8fbb0c263fe401b8e7f05063f1403d86971fde03341f98489088a3fd203dc0371cfe00ec7dd953b1ae201ec0668fef24320a24147865b2646185a90cc0371cfe01ec0668fef00be00ec7dd953b03d6184c30bc6171ff101ee01b8e7f00763eeca9d8d712c0601ea30bc6170d2e3f1203dc0a90036006403c807b24325d9c1ea5603806e39fc01d8fbb2a7635c41448283051e3f1432d93231ff254ec34b8fef07e612342ec8ff48c2f00ec7dd80371cfe35c4a9d861700763eec01b8e7f0506081406582b704aa379c7ec8175071e3e9a30bc2832c06185c9ea56ab84da0aaab4dd22d28f20792b46d4c30dbe0baab42c4d109c21b1ab37c24d2791594e2d2935098e3167463885968e4706b45b24543827606aa241c3eb09061c8c2a1564f89f61dbab25c5e52c6f035c24655d78b9e575a2f0c5e12be158b62d181aaac4b124c26456238e9616aa49bc307126d57c60a181aaabbb033c0d555d782764cf2ae8c58b0ead5736200848cab8f005410d55c1802e5522adec03f00860a72ad5d5b9124531de63b8bc106aa2dc263bc35b069a31daa88d5111a295346a688b70ab072adc5339583152156265f18c95197a000461a54f586aa299aa41c35106ba31da3b4d6570125125e23d8aae874f0b5416b90c48647204c3f584c509961aac24b83a70e1a1f9c191876887ff0ffc246528ba516086aa1ecbbf01f2344aa17cbc101f234528c8c6df2fba4642945c0151a15223e4478892901b4ac4945880c8143005405049ad802a26b2a15c357123d01263118048a8371b94366948f277a575a9fed48f0e1921de43b88070e754c6e42c88050cfa4bac98d829f28554ede24d93b6a7db199436586252b824d2a9ecc15d02b2129c00c9678a78345e477a845f22e131963658c64a3d31bec25691e89e9f3d3c9cdc6872af94a1e34686f92ed1494e0c390a508be42a2922c45f1cf90b861ad94272f060b82920d0cf04b147be33781c92c9547a602080450a5d47969cd8768a3271afc9294d9f894e45d42c185491b3e4fe28bac5832cc10976156825c9b3f1524ad496052416367c293805d243d3b2e38e86df0d8e12cc25395bd0045395e20985648b970dd42e54097808a025a6cac1132d09353e0648d4d85820e426a3c37306ea2b8a69ac58d0ead348633987309a0f44dc72081771ed514f61a880890a7a319a66fc5b108de12148ba4cafafc61944ae44c6786a24f62342c755043509d63428274893f1a2424f4bb18cce61625a0d2ef284d2aae1b2941a93e71d4c10d488fa4d25842437c1711c6121360549385285d1d9e0c18ee4886b19ccad943198cc219fc15088632e21086e4378d4d01421d446a740a18142319c9f6888f1a6a21bc6a6821b0b1a0c6427e8bb0863327cc6a780a118ce56148d98318843732bc33089f31a9e19ec10d87ff0142319c6908aab086a1d9c1a68bb1109a5d1c66f4435911e34d44378d4d0ce656cc68380a118ce085c1108b41055a097c66f847108691d9e4f98d4f01421d9c6334d2193e6353c33d80a118ce08741a8876693e727cc437c0a118ce0d5432f872911024784437450386aa052c2818336982b1b7c38e841f2ef927e638e86c68deb1b7c38e84ad0b4a1becbbf40a38dea028a4fbc495278127ce3a88d4c911f02846338151043620bcae3486f83b6305219bc221066d10d610d87ff0106108c21683a3086a086c3ff80830fca353433284310812337a21ac4b90b3a1b5c335935b0bfa223c43781d30869223e069964e886b2ec407c80a118ce0d3425c886f111e025402e81091ebd10b621a86350859223e25c80a118ce006c00b971d020e2ec41a680f91ebd21be0508c671556026ca5c94c101325a541a8805d211e005c81a810302ca3d7a426c3a327c51d9e3b38c148e6f)))) (q (q (ReplayFast.packedGroup 6 0xa2448f88c71232197c018853722864cdc48380f711fd1a6e4d689f48c8b0794b954275844209d2276c7150c89074614481d109da22d436444ed83a2247c450869b001a0154018805909da232415b942b217113b60e88a0d0d9e13b401880330cde23842fc48a183a213b414f88a091c3188cb2189488d370744276800d00aa00bc018803300b21a6c15b838b05de247c50686e50d9e19bc2fc963f0c4608a44b2836b0c360b4cb2a469b83a213b434d88a18542238234dc1d109da1a6c45088568d37238c0e884ed0d121a6a471c1d10cc62386b9188c88d371a6c311825d130a4bac4cf48d3806200ccbcb85fb0cba5a0a457c2d905ae389a450d4e712911b264a48965035a283230dc2bd29ed13b600681d1051223da12ec03100665d2a0e8c25d09da186c00686c911ae074446946c984ba249a30dc6c9098d0976276861b001a22d4450825d11a20d6433688e084bb13b430d88b51142097432f867b115e24cc48386f106e2254a457c4ed0c3622d445082a10cf600c401986d10cda2542450c25d0cbe19ec006889f114622bc45086f106e21b441ad93ac91c3097400688e311c222bc48386d312a9238e00686d10e4e221c44087bf232a238c4aa88d311a22e7c47a49558cf600c401982a112a353cc31185f891c700344ab889e8c3700b401882292bdd13b6276837511c6186c49589452f964e4230dc25d0c366152471c25d0c3619ec9da89328c371b2c36889b489db097433d800d11c21b4427693b511a513b627688b5001a234446d825d11c24e4444388130da2003c018803300b223d40f288d3063a1d744bc96d111e2188c47186fd0c36191c2fc44ed84ba003449388db11c2235c9c88881232a13b2493c25d093e255449386d11b45127e32f8355093d22c636898548f6703e4424449f86d6127a276d2af11a5097612e8721256d0976017802d00661ecc2768a1500661ecc12e867b0062260c36589e51b491ece36e89cf22a6097432f867b0b1e25dc4b992430dde1ecc0a8835b12a222d447f425d84ba368412e867b139e22c4a3b92510d96277a473c35d0e5122c68a9934b0d96272a12ec881232a2224419865f0cf600c401984e90dba5e5c3119153139e19bc34d88e70542097445848e78cf60034471947711cd0976950825c92af4a84451449f8442127a4a9c6d330b1231e36586d3123122d6017803111531b7c8e6470b8cf60dcc9da46179e5e3dc42d98f728b23225c4198b24898f00c4019866d0bf909de33d869a84bb4cb4497400d84ba1c2c263800c84bb164412e866728a21c2a12ec27704ba185c457425d8b221c2c12e94530c2e2284a1388870f7e2e7c451425d805a00c4454825d114922a6006870b005a00c40d6825d11451c2e385861711891c2e2c88667128a0d7400686f10b2209dc4da86d12baa1a1c4cd459185122834006870b112a1642385c813051209dc4dc8a0d11522594385891f006200cc9e186bb129225e431185fa91530cc44a94591a736267a13bc6dd04ed0a3e14c922d052509de2c8828f04ee1c2c48f86cf0b2209dc147870b001a3ab44638c3e8e174864006427784ee273c45a828f217a1b2c4c7870b236a529c485835328a6255a385cead04ee273c006828f0dca00bc019888710261c243858531062e13c436295b91151263e0069153251a4edc4c75153805e00cc252854909e122d62c890bd04ee003401880330dba17f433788c9139e22d494688aa939f00bc01984a70b0613ca2c8c75504ed0a3e85e8277001a0a3c2c1859113be273c506428fa17a09dc006802f00660a3c4e586dd09e6129c4ef867b28ed42f613b802f005a00cc8a990bd1305454e13b800d006200cc8a9828909d22614311865f0d9619ec6d28583263625da6d2c6e5005e00cc276828f0a6225cc6d28708a63749cc4b5530d863a0aec16d521f80724d7a90cc949035a514c4b249cfa51a266a4a6d3330d56463213bc00d0e660a243ab400d84ee00344a689cf1311454e017802d006642f24e7c9cf005e00b40198757217b163c2768a158bbe11524e7c057005e00b4019805b0db2164c27684f308aa1294a8d494d8512273c13b800d142a286c3658ead2696221c40990bd0dd6253285ec9230dbe00bc01987090e1614c418b84f10d8a56aa4e7c277001a285450d86cb1d5a4d2c4438813139d3ab6018803313cb188c27449cf84ee003450a89791299257611f90bc9183565492741178d964a0a006c37b001a16c408b8057005e00cc02d88c10aae257425396b492bb00bc01980570b62016c2ab84ed0e4200c407b859891835f6c252803101ee00342d881170e4200bc01985990dba13ca006c8c1045e0dec017800d001600cc1a293c32586056c35d86c50ada13ca460c1170ea6015c02a81ab001a002c4ae815902960d54017802d2619045e08b87530ea227ea08bc05700aa003402d85b103560dec3a88a0d034627942ab8117139e14dc84d8fa30326230475649e583460dec02b80550b6206ac006800b00b65f6c4cf89e502b6123423b814d2011448e296864328e9418e332936e9fcf06347d34fb1a0c60b6483f4f538d8a13ca788c6b70d7a13ca752c6c509e135c6801874b201d26f68018ea51f351a0632f9142897b3cb4bba900c84ef09dc25e868092d3371c79281671e2124e60968f5291771beca7844bd84ee) (q (ReplayFast.packedGroup 6 0x235e1ba92d691a7192cbf748d18d9e5212464c02b271d231e36f956c918b1984ba34781844a1e0245ac251237d1cde39b934a91570d540ed48a78daa52ea19bc14b066d18060c18e7c87e318044d283f113fd117e022803f008239a422f8f9e914b49147f448a38316064c7d0480783e64dd4b55473f8852428a300c8070c021cfc45189050da6229444992ef269625bc20c92d1131a0d6ca3f48a5a57624c2451c8a307e300fc02084771fda3bb402283f124a51cfe451873f11490fc6022803f0082229c22f83f11fd1229e022803f00823fb41f8c19307120fc2452c04f009a004c008803f008206ac0ac81a326211cfe451804f009a011401f88ab0e7e25bc0d581a3114a429422f8eae8e7f0b0c30088070082199439f88a70b5a26447fa810d1261229e36f923312621b8c1b994630d962672452c04f009a00fc0208fed1dda061c0d590a88e7f228c027804d008a00fc020846f1fda3bb40d592528c03228c403803f0c021b7c45289a1114e0b0c455898708de1024a2988f906ea0294777873f0b5a1b8c91948ab900e0134008866d2f1a573c04948a78c0222944b3894b035a2842452c66b0891180630087e51421180630087e513411806451939b112a204c3e386e5100e013c022804100a21f9449088a5095a229c29586fd12960cbc5028373063a25e415d830d0c024492453c6cf0a621c3418e894a914b013c022803f00a616b44e885570a6e0a1a451c807132a02844d788a304361b94b9d889325de086c4be87e5281e27f2451c41925a1201e2d58806913f3fac22f8fee9053062c0c48e7e900f00fc0208ef51fea061c0c987eda59642c2395c045007e42ac758845f214d0bd636f82f48d9304dc08981190a4203b234dd2dd0aad0f7609f96852d190ea61c983dd07511916038856d02b517e638f82c32bb5132e030805f0c5d131e374867d07861894301880708c5130e37286ed1a75119636586d119fd109e36586d3258d0fc68ab8ee308be45721acc67d10662024238931e8097204c3e386eb063a25e4186862300950a26204867d08c509a6137826d21c9099e7638ebd04d63b8a130c4ab23f9097623d9335255220d44144243855a51e414983f122dd074633182190542090a02dc00b0d864afc97340598dbe0b1c17b405780e25b8ca85405588f61fb2019c4cb0d4a130a018c22f0529003e1c293d6801b191c32982608017015402b896300aa003402b88d70066002c9f188a500620a8433f86df0bf6188c00786cb29e5015e005803327c60164007800b0dbe015c26388a3114e23141aa9303176e466a02bc057001e0d4c02c805b10b2002c36f867f0542234a02dc00f23624bbc98187250d96251202cc00b0dbe003401880332a7e131c2fd93e30cba236c44f800d0c46074447d8059111220cc3a988eb2a0a237202cc00f06a600348cd88f480af002c01880330cba54fa02ac8b5001500be74f827320cd00b672d8f3b04e63d1a007c00b116a00bc144800f130a003447b89650442252401693030fae1ea4b9188c92e220a24017972311920a2400682a111ed00b61448965005e00b4018825906a22322017c00b005e00cc9f1402f853e0a240078985001a23dc00588c9116a25944a4821906a25c449489302801f002c36f84c680170974463875300161b24144802f141a260c369865f001e099a017c25d00aa016c4638753091a002c0068057006200cc02c802f04d2188c1ac88db12f611dc27485f90ab225c4337948f056e229c150910c86b3231c3a9825d005e003c134402f80aa016c246800b0512015c018865f0cc626144fd88c901ee11dc01789b90ab2523c864426984ba231c3a9800b0d9209a44bd950510b6204c4bc892a84d31b24367825d118e1d4c144826713f6541442d881312f22522133c031249e2224419950501ee1a6a12ec00b0d920a244cf896b13361b4c32f924f110e204c0078979125d003e311825c8017231c3648289001a00c4019800b133e237436986650cfe1d4c4c9847b2696003c44488ab10661a643119758801f003400588dd0cfe0a244cf86650d921b4c388805500b6108c244802d0066016411c821906b20a8415b8e2122123614213872a8017231c133800d001611c433e828911ee1994364800f00b2519444488330d32188c3224267801a002c238867d11e20a2400688f727da23d2005c26708e20a84334821900aa003402c800b056e1a2c204805b084612246c38d85233a216434e426780160a2413388c88017015402d84230912002c00680a9006211c401780a51d6d00be364802f005a00c413482591ebe0e2c1698f5084d31b2416c82d7222e00b4018838b04b1099e33086c90e221b4c92784710cc21a2c204805500b6108c24488c700160034054800f00b22224440880910661a7434c862304d211946af83bf30321e8413381e71d7509a62388661001a003c02c826904da60640f28d7e9197196422b48c783a2268c468888910661b2446381d1001a23ec01880330c4609742fc89890cde4bac15088ca918f0a240e88a1b0da6003447d867f118e53ca468c1d10512286ca1386c8918f074400688fb053e0a84b9188ca9143062c0c98f948d9300344688289123e074449180550016016c3a988c7121e02a4246890308ee029499d86c91dde242c2d289088d9307444918753121e) (ReplayFast.packedGroup 6 0x495c3a8928b12fe11ec3308765177e514c5a588c70cfe265c0de8ab710c7022410c82a110c609123b2c99712fe1d5492b8751251611eca478999148616d441d87fd0eca2e3a4ccc97f0eaa495c3a8928b08f6523c36f87e50e5e266404489b1138f20ec0d185bc936319843fe8833085a515c50e4999a5162a445218ab708f61984161948f0dce068c2de8ab31072103c3f588130f3a2a724cbc7e50e5a1cbc4bf875524ae1d44945842313ea2e745df94df16be11ec330948f0dce1bac0d185bd177620e43f588130f3a1c24a558ba492ff495c3a891f51706325436f945305862c2c5f18755196632f40d1938b0dd632e420794951941231e16182f1118e0e14bc34961a47a158a4a1c2a12de2225a48bc58b2a41245603293f091e7198423d94fc81cf59cc2bf80e702090d9ea68836706e22af2478c225277523be9fc83bc917f009405e92f0909719f423b86828c7318ec31c981e9003192c328843f2c9a5a3a3fdd3b90f1d1fde8cb878e8fe31afc38e88f08f570434956478f91324d1a3c6c13106491e2e29d93fe8de7184400146838b6a5e6c34c46378e2a27b2318c0d92c1e4e242464433820200740ea43c38132026c00b9486872b00940158e471c561c1c72243398cda1c7c32d9275046a219c0114337804a00a401580271e7236fc2268f3685c301c40ac40098012179a0fdc10d253e47b202bc05d00ad07760bf81fb0ea6284c4e4875514161bb40ee89b326b2260433283390fee4654b9d899883bb1d5450586d103ba1b444e482e113ba56a44c095af269507ee0bf8755141600ac01381fb13661b444cc875314264cb444a87eb2c4907763f581dc84931b4419b87eb2acd07ee4cc86f30d060f0c0fd89812692188c3019247112a09220fdc6830eaa282c38885e90cca10241ca87fb0fee1ff4923884b11121cec3119465122e50ec0fd88c2872b19941ca4339872a266219bc02b004e589217fc355066d09263a992b1142507ee10e821912c2514c479417f82fe27c41248755140505fe17f8a07132e05fc3c39195273628020bfc33912fe0924501817f138e07ec3c7417f82fe276c1248a03067225fc2c68025004e12b421991c883f7265c17f8a070056009c299803303f6203a19cc2ff140e280419c8996886705240d1817886730094015846f273648fc21642ff84921d44501417f82fe0ce41da824914061d445038a012afe225c44a87a90f7e10cc45f866306ae0bfc48a945311dd10ce5008029004e250c4fa89150d9e0aec6b743398492280c3a88a07140206b44a1417f804a009c21986370c6a18c41da815102fe1e1c95491e10aca1acc19c4631886618c433188be8c6318c42198229004a00ac013878d297e3d746e38f63089a1e2a3c6c249140648ac3c5c66112fd18c621986350c6209245018719004a009c36f82c30cc622fcb7f93cf02920d840bf8787255246542b284910d56126c363926b138e1bec50344338f1610cc4d886cd140110ce3c586a5004a00ac3c6897f081a10cc3fb880125521eac2b287f102920ed44fb89150d9e28024fbc0292dfe0b0c45f8347042e47423c6c2492456280a3c5c249140600940158027029a05fc3c6878b0ffa1faca4f897f05c21e3e91589b085c31254ba74249804a009c17088bf0cce0d744fb872511161e3c12489db029a05fa124c2e1117e199c1ae8025005227dc39288890f52092410c88ef043a0ed444091950ffa265c1ca897f0cda1064be089432576281a4fbc6cb140127d633782292dfe074cae796e085c327dc1da89f50052009c8f389150da60af417049f793ea0ab4014802728a60ddc9b892e9122a090c15c87790da60e4418b82df0f7e221ca1349f5940227d44fb865f0d961d4c4f892210ec527de4cb84770ea627c24fac65f0d9623bc50386e506ea518a1cac02500565c3a17fc02500520bfa005c00b07291bd600586f493d7002c76549e58016305204bc00b012d277e00593d88757002c1d549cf80165e920d7c00b035d272e00596f28a03002c28049b9801659e24dac00b2fa926b600596ca9347002c94b49a180162c524cfc00b21e926760058d808e7b002c39e499b801657824c9c00b2215263e0059188931b002c9e6498980164f2a2a9c00b0aa5261e00594f8930b002ca2f44af801612ba4c1c00b260d0e7e005839e92fb002c97c497b80164afa4bbc00b231d25ce005929492e3002c949496b80164a924b3c00b230d259600592008047002c0114069801601a24b1c71f0e3a05724abc1252c9d255611f823b1c25254e52d83551501254612f822b045205624a4d43906e20dac5e649458e365fa2142c29b050924ce35e86c10d724dda0f3c6910d1a079a498c5b1283524be2118cde9257032c6a748f58cfe23d2493c71513ed1a6e0a1869a92470b0c8c849218b3e367a48fc6c52325246600a94e491e31b746c446f78dee23c2144c4710511243e09a81aa921704d4b24439b8ca20e6a3edc6890fb524263669446920f1b2c62e40a386c6028a45dc5a5117524162508e56837f0dec0df49038cf630ba3c0c37b0f010bc636f82f085ef1b7c17b407b807201ea47fc5a523d123ee31b975091f3190c6c148f7844a5ab247ac6632b251b9e37389ea91e3126c95c48eb8cde5b0a471c6cf2c85238636f95c491bb523c9ed48db8e22474a101c6df0405))) (q (ReplayFast.packedGroup 6 0x5340d18497137e2c9c548836f10fe0a8468787b119f214dc37b47b1ab4e0e1c1c485ab20f91ebe5df8d1328a627d40a68b4b156e0dbc15082190f5e33aa35ac7c11739125ea47934c84e348ac3a8928b0ce206642c38d431a062eb4a479453167a0dbc0d19453167a1b7c36689f5154e0a8410c879b127e03d426287b12842336a0ccc5870ea21d541388377070a0e2424b922b03321ad46a14199a516205c1b0814d0346218c5a58d1328e620c43cc8199014a33aa431c31d0b56422240bd28b182230845fe87c1892a523c9a744978eaa161c3a883190f82125c6088be30daa30623e0c7510b0e1d543b8c3191a86086c65e86d5881a132224bc7510b0e1d5413883850632125a264c14d0346476c2b14497863a12142d5912886330c646598477190d0c6623d847119c50b7611491ce84e31b5c3aa866b059e161c3a895f705ba48ac36a8319053e0e2c1c7849723aa4f5cb5f82b510f6052415c89992a1606f43e082710f860c743b88e2721ae445483f817106161324b028fc68f872f8c23d8c188ee30b3c18e87710f8638a4700830b02e6376cb028dc48f8705dc0ba8f23210258141858f968ee3385c0ba906884e31b3c3b887c3063a30445f18ae70e2a1034330867f0d3a216493487f92dd25d8c3578175233a4264138906e8f8738b40ba90828f8354cc02988168ee3363c8998d8d1c6a437c3e0908f18222f8c573840d0cc205c433f827110e21dc224bd5f70cd61b5c16796a105ba0c641058755245654ccb4c87e509ca0e2c2c387510b561f0c24b835722363d9416b90c68f87451c7b882d921950c6633582dd245657dc36b8755059e161c3a88863045208bc11a96992d420ecc43387c306860b2c011898b119e258447e835706311f0e36b82cf2bee19acb4c83a3133256d40a488c72b6a1f0a431c66b05ba48acafb86d70eaa0b3c2c387510e320d041a282cb10c6473cb4c96a10766219c4818961004601dc880961505261f0e24b83570f85125e24b8a788f87265c5f187c31615265e0448e1d1c623864135847b168925864c5847b13fd240eafb866b0dae0b3c48180230086013c467894f21f60d5c3e049038dae0b3cafb866b2d320e8cb5081490e3201dc88096150526231e4638357154e29e4330840d12c210aa463d0f92266437c71a826b146202245854867922a123c87d80d707211b5616e922b0fca1d541678751043632f423d88c7068a1b5443191cf156e0d5c0448dbb1c69218ea8597d31a991b563a882dd245632f43aa821b0dae11ec33588c7068a052461085871a8610343308a192bee0b3c38c829f07161b5440b87c106ae2adcb5f8b4b0cfe1a746998858902f24544c9953307724d6a3e0d11722660c0486f46d5a53248b44cc865b22020ab4182c4212d310b76afb87e50dae1d5433582cf0b0e1d44a6f928b0b2a60fc16e8d4329d2344ca1e84950daa0e2c1c78c21060a08a415694611332094426487730c6233ac3de847706023d423decf2702ea37223b9cf1f02ea3702264cf5b1e9a0c0479e430585760b3cb4c8ab707460d5c2648f5b1aca3d3440783050ee51b563a8858705ba350c6898495059e50f436b94e9143260fc3f287550b2a537cafb866b0f7a1b5461047bdabee1b5c3f2866b0e32218a36ac2bb059e5a6455b83a3089a0d5c2648f5b1aca3d146e3880f102e1dcc11e87c1060a0b6a16ec75505ba523c35a8751059e537c36b866b01f247c436a8bf085bb57dc16e87e50eaa161c2ca86d70cd61d4438c8bfd137e1ef4431c22927ae473c36282cb12f6023caa6844d004617d41d0860b2d711ef64df95f70fca19ac36b82cf0e325a64b508867152210ec1ab87bd06820d1432d82cb2c2a008c03b8293164e1f0e1b782a121e51ef64df8653045e0ce43de8b268d6b1d542c386d70cd61d4435a47bd8542001216ec7550b0e19ac36b875105ba1ad66818c11291e03e436a42dd871e0e2c3f287550b0e16543a8928b059e537cafb86d70cd61ad45fe82bb063a1f0c3de88632d322a44226835720fe0b740b88e2690c708a4a3081bd04a20b7c16d8173100b05dc70047c397fa1bac18e86d7059e201443989792e9a1c343118d0f0a6e211467c820b0dfa0ab49d3890319960efc20887c28d6b523c43184950e2a0aec18e86eb0d6a1c3c31f981c8d3f198423d869e92ff19fc34c487ba50219cc114922b2dc20e1c8ea4863a3e22fc2408c7151d01161e2c387e48ecb4d4c43d45878b0e162c3a888110b1a1d943978d1310c62ff418e8bfd13b62c9c1b78d0b0346325423d897f070a0e24242908292ff2c9c6858c9508f657b466580af090a526a431cd0b192a11ec548808906ae0c6459383772b6a121471a431984320c62408c58d0b0e1d943a880f910c61b5c3358cbd291e2f8c36ac6d505760c74375881090c71d942c3858b10c625fc07c858d059e1d44335928b08f6231ca5f899706ae2adc0d189b113b70ddcb5f49b196960dbc4d884851ed126c61c484851e51266694c81e4932f12147af48c7842e08a411788c692ff1d4461048c7956e231c5a548638dae218a408c70d10e620443de8033291a0b7a463c3570631218e3b286d501f2161ca47866b098a20e4aad8014898b1facad186ab09891d9692b897f0ea21d54945847b0cc21d945ce9453164e231c33f8997037a218c54847658eaa) (q (ReplayFast.packedGroup 6 0x5a6432d91010841087e23e84790cc21b941b892a1112a1f1c40983150c06087c31482a304ed087e10f822311f600ac8fc460386420c3c092870c875320cc40187fd08fa1984c1b86250c0a180cb7c81f32cea1fbc3f987e70f720ea41558089293d18fe13d819910c61b94915875517b62fac23fc40d0cf65cec2388d4e882709ec0cc867b10c61b9491587550dae104c5ac8bdb0d9e10349ca8c01094a11fc56f8913278511fe23f867b081a4e5460086cf0dca1c4c38f863f18261bf448986c68c7f198420686cf0bd218fc0a491d514a202241ab88f48c7f17a42b288111056085ca0a947c88ff0d84a4e8893029a23b2209c27b24561d5420997f7033219ec23f88628827066433d8863082611fe3678a18882709ec0cc867b24561d545bd840d1a9620b444b96e9254205249748ac884f70664431867b2afa226441e87631b3e0664431867b2afa225440987bf112e48c46ae86e5245619ac23b847f0902368420a84130c7e1a9435984a316e625e418e86230c521c344228541037a0b6c16f8357004e29a44ed8afb12da0dc4a62827a8c7f066491588631aba367c6d0863f1b4619ecabe889324d2225c40188950e261584468814912024ba48ea8abf001660dc5be4da38cf655f444a88130dca0d841c48385070e368c0a687fa9b4711dc3528b7312f20c7434b870d0b6641ca6d0c19910c619eca8b957c9b3f0664431867b2afa226441e8d5d24561d8c5e9c47717a5218e91587550332086c33d886317be103423d894d9a9620b444b894c90c706643aa821b24564aec44b889311321ff4934883d10c6544c2088c829abb103433d8d5d2af9363e7519001031a3e626c6c16d02de36f24b4d30912d136267c29003030e3a326c3cd87032206140c78e689b0f26f40c181811ce5300e4288c03030239fa428d00f18063ac2345c1f303fa3eca31cc4950c725f321d7c3af0045199e33382190e2210443458d8710a220b4444932b0d4a51526c3c6af0d4648da6c2c1df120d270e4e183b49b0711dc33e841108c6497c9284d8187ee0be4b514d7faa8a08dc00d83d29adf25c422b48c18cbe23026b2c62310891b8640986e09abf20f48954d5d88f6353e44b8d4b8cc220cc3fe842b28ae1a6269dc97124e934e61128ce29a4b19e4312827099c719bc32d47d18d1e1f4266fd437254132e607194b098bb093c0d9c1b303a930be35d86c509d53076095812f02623c8a60cc4d50b2d305603b807d053129ee226950a916f03a4b4348b3880a038c09d920b279e0b823c5c0ed267d11ce24a86cd0f150c8e211853b0d9a22dc45980f914f63c149cd81a7034a225444c8323107a11cc2da4c0383063f9a5ddc06324992ede7438ffd030e3dfa5a2c53323ba60b258ac53322aa60b2585cf13200605c46f84abba13a3dac0b29044859b00641664ab394a2043454a4aaf82164c440c081871d2d2a7615e82bf16bd1bb637886ed0dde300a4fdc47b13f509d6150827494fb05ac0b38f26943b052c0a68c5a9437394c82e816b1ee914f60a581a30a790b3600b82cc94330aec37897cc942b46cc9a34209808608240344927918a29f247ec8fd2db20ef44934a0d8ffa49a441e886293bb47749a3495592aa2772503c9f1140a385416c8dd0940b05dc0ba8f2e92bb3db489c81771c85219e165815a848357a4433823b04823892433c95d1c291ef63de8e05211605dc79347bd90ce05cc3de4a0388e22c4a500cbf519fa2a1cbae8b1e93ff59142b18b9293fb416c8a5816f1ca127ee2388a7c93ef0d5c4f8ce3b1eca05c484a49bf86da26fa4f6c06100ce0ada02ac055185a11dc61249dda18608f471a44ed86a213b24dfcc1906ca31aa4d8c64d0c8e56f24cbc37306ea2aea4c5c36906ea2f424b0caf906e62b4a186c6f10619249e0da85fc8e7729a4539873b14d9240e0a887fa91fb007c01082cc919f3e440c38e9889db087433484ec918f2f4415d8b7085170a2c992865a90ff0dd455e487b951648ac92c8a728c6b46c493491228abf18d4352855e90e34d1c23d94ca90df430488a82d71eb5219e4378f5a90c71034330847b22c11f0e493882a8f6312b44a24771883a27922c3c5b90ec21ca227cc6fb27c909c63749247102651f430184f90e1106663b8819928a609c42c3875118222b9c5fe8755245630645f187c318421984206867f0e2a097460485f9183a17a4312869910b2467410c89f514ad1dc625c82710ea2161c3aa8816833309c40cc875116bd09c63aa82708d6b0fdc31742718fca1d4413886b503322e0ca298b0b0f6232cc65e85870b2a0dbc0a681a30ee21584248849b2ec2328437e8cb910fe27d453c477186de20b441888030f3260dc0cb8cb9021a17e465046b58ea2161c13887b10fca1ad4a298661058610344fa85950ee2356c24b8b45155e19fc1b78219029a022443f8d4b0bf216a4692849b1aba20423d8c2710b0e1d446558d390fca161c3a88199175a514c59e866108f60b0c38c872f0f62194c9308347070e0e141c4893f01c6056c0d1807105ba2a9c15080891bfd1ec616194530f6219649118347070a440449f80e302b51ec659e867f06de483455382a10d3a215c3d6842519b51ebe36693fc8d6b161c3a88199175a2ed424bc40d08f61322138d22b0ea24a2c13881990f5e1ad44fa945304e248ac3a8928b0b0e) (ReplayFast.packedGroup 6 0xc7c6b941df8446087c3aa819903be18de6a3830d0c6e10861ba837315b10c361ba908c83bf022c10f87550332108404182dd053e077c33d967f24da225c44a88330f8e1cec0828d7306191cee10d8d731921077e04581990eaa1f9410f842101060b741c391d50292507411182b5109a0e3c2a880a10dda1cec0ef8d190ada60fc3d5ca0522711ceea47909b1dc2061c7ef44218dae19ac21080a10e765274a478897112a1c3c20987eb10261e745eb831d16ed1cee0ef8c05193a4aec2098896884359fc9368897112a1f1c210821b08263242210c10508260c361868c88882720cc3fe847b2b0e515c216430d8a6e29845ea873b16e904165ca8bf70e7633c2045c223043e1d540cc830d06c2022c082821b01422e545fb86e5293a33c4086831d25f9041633d81052cfe49b444b889510661f1c209842117aa2dd4644873b821a053a210c8330cf6198423d8d4b0d3a102458682a1150a2982209ca8d19224a9c59141058cf604140ef8a99180a327459792bb0cc611ec4a141dfb05a1bbc5a2889508f620743d58bde820b19ec36b866b0dca5274a4786cd112e225438784c50f5220cc3f5881329221e7493b86af0c4621140de810516ee2b1451c866111f24682082c31d05aa29340e88ada81170c34111821f0eaa1d440cc808b0cf604141b080a125c2226441e81a30825041633586d703b2188c38f86fd06c21f94b3f867b24d6225c44a92311066204c082954b2d325b64b3d8399003e1b1c48f85ab0842561c5358c79084a2bf2082c3610cf649ac44b88330dfa1c7c0a4833d081e1b1c24881050ff6561c6454105aa322a24ac68b2081170c341b08223043e1f943aa866b0ea2066438f808b067a0cfc0ef867b2cfe49ac44b9231112649a444a87c7029204142b9863f8d26196a261ca8d17f62c8cbae8d0c83bf052433d86d70dda077c918889724d61b8c91984c283bf052405086ed0cf61b5c0ef92330dc649ac44a88130c7e11ec0d194cc8c6f18dc050463f8c7e1ebc466870396fa0c745ee463f94ea32d45ef975d160d077e050863f03bd1bb624a87fa8c7f02843fb84a10c6f523c53044a1981a5d7c59c41df9602329c5ec938b1949041650089ff0ac6158420686b319222bf45ea81df191d022e36b821f0cd65aec0cc867b061a0e241b087552a965a64b5096d92d4e0e8c9e2801f00c6022c0828d950dc649ac44b88990ffa20f425081990cf6104c301c96902ea21d2209c5b908f2579c8e1430d843e1b5c3aa866b2bee5a64b50967b278a0c3413d83432d4e1afc02f8063062a1564209890f0a55104e33586d72bee0c3413d96a7062a1d54111821f2d320e8c3f284130b2911fea8c8cfb198a5e2c682441383321bb40cf867b0e6a225c44a88990ffa200c4198813107a104c23f84a1814232344628cc488ff1bb433d8735113220f42db85b908f2579c29b87070e062c745f996fb19e511e623d84771905104e3768413084216dcac384791906198ca824479a4ee14dc644442184360284492897917ed104e39d9587124d0c3610f87e50eaa0c342ca43a99a8e265c3678c3e872f1bf42954321a68e55fc6a34315ac8e0e4410582130bed0c363f296952bee087c1118755033215b4c1f866b0dae5a641868315108a0754b238b88862b188c2f987e5062a086c0508bf7124a238c590431586420c546a3895c8643265c4ae43158cf61b3c61f8317063a0e440cf82412bce292a186c38f0416257450389968447087c335871f06ee08bcb7a95f704465afc186422386ee57dcb7a822f0fca1b5c335871f062a5a64b50843b04450c569e182cb0d8a0ddcafb96f50fca1b5c33582ad04860b7401f8077089a10fc011935b0fa23604c09430d8dae19acb4c96a12db20e5c111c7e30cb5087e3f286d70cd6162c915965b043e0ddc4ed96f504465a9c87b830c843f087c91587e50b161d540cc831504362e9c6518c0b166a4a8447188970c461ff49ad83a3118a335218ac1990cf6087c91587e50b160c545ab8b79158e4a8423d88971a9610245c34315833219ec10f922b0fca162c18a8c0d194e2ce4950866108f6225c3fe87a9106632c4ac3869d1546188c14f935b05ba0e8c041842c862b087c3f2858b2456066418a935b0c460c844718bd92b0e215c8ca939b17d10c86580832124f2561a18ac1990cf6087c3f2858b24560e8c18a8b010cc211ec19088970ffa20cc216869d0106022414f82dd14510c869cd8b10862b06643f2858b2456087c18a431f853e020c16e43158cf6068c1ba94cd08ee11ec63e430d80be0abcb6242dfa8d255f20efc31d03be0c32111c22f044509ee1a1834504f61afc329976884f74ba48ea800a843f066443186e524561d5413d84130d4a1acc31f821f16f60c7463f973b187e225444986230f7e49a44229611037a0b6c0b682de843f18fc20986a504f6066433d88630dca1034330847f043e352c44b949d25420c54312875d10b62c9218ac755063d087e0cc88630dca11fc31f841309361a9413d84b90eaa11e423e821f10f2225c9508315063f2c4c117822319b90c56312974d12f21c2418f8321121a24443b7421f8332218c372847f0cc218fc20984a30942126c35986af0d4a09ec33d84b90eaa1ff44198637042e0ea466e821f1626088e3f2858b2cb648ac36b866b0e3e0ddc4ed96f50d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d61c2837b219e0bba209c201082523b660e8938919b3e340c490428fe704a4093811f1f2d1f8e3f1874b0fe51f9e6c38d890316062473340bf86ca2b9a05dc0bf0176030c71040bf9bfe02fc83c40b38fce3a7c0598dfe8173233405c88ec90eb21d475540b9817e02e46d548ed9c0e02cc75548cd8176030c05a8db490f743bc181910290eb228c84c4863830e3b223fbc12d02423bf2063c03f018e01a23f9cc03176d1fbea7194e11d891f9e05d80b51b5d1f8e6c38bb68fa3100c2ab47139e7609cc72d47039e523c0c0c38e608c7f08c499482968c6f519c155462dabe6280c581462b816e3aaa288cde1047e3f52284c1871f15130e01b8e7688ff02dc05e8daa873b4e941e9839d09e511ce01c8956889b061c7fc443b830e3c22209c3ef2c790ede135826f1cb10ea61c8837b0ead0c8e2d8871b0e321d5a18ac71b0e3a16a216ece0902de402a111ce0d201e05bc84a41ff8dbe0b9c36341f7844607dc0ff81f321b507de11190cd03ee43c2111c1f5040207f486a421f8a3224ca102c09708064eaa082c283040a0792045c1990fca087c111808b0b1a0c54a5f82dd020a0e3c1c58387068a0d04165815b00e227c43de8a05132e374416a8e2e85bb1d443aa87e5011616342d541058fca022c2c68223043e1d540cc8321112649a408280a119f60534120d611198904160cc8223020a0c8444c883d112649a444a8813112e48c43f2808b043e0c54a5f858d0eaa09041df83230d7e1b8c37e851106820d1c1b083890292104c22682dd076e0ea4a6c94710c4a130a209c6d70cd65ae49ad43b785ba0ea4a38887b13ee2e5a1d4ca01094249dca47862b0b690c8e12086d7082604143f2808b0b1a596c3358323130a1b14165897b06720edc294811300ca0ea21dbc08b082625ec3f2858d2cb61b5c1658339020a087c3aa866b07ea15641d4c06307520b74226808f135a5a8a1d4d6a703aa182c2fb432384821b5c08287e50116087c18a94bf0b1a596c3aa866b0e3e043c0ad807105ba5a64b50844106461b1419e83a92c5e14a41e483908753044c09b813507210c8e38f83410d8e0e2428489f1140a394470685b31c99090618a8105043e1d541d481df068e09040338063249509061d4819904461b5c0828321112649a43f2808b0b1a596c10f871f0292043c0ad891f00e21b1c16e849103aa15841208a8715460c8c51d43a9862a04143f2808b0b1a596c11186d70cd61d4438f86fd07525a9c16e86932a990ea6afa843b0c7d0c5636b8413020a1f94045858d2cb6088c10f87550cd6066438f82170ca6196411a8229067212bcb4c96a105961b1c220844d0dc61bf4b53806328021564084831506c20e1c19f926d01e6225c29083a90e26028423f43a98752083c1db917f0e0645ea1dbc67b0c565334726816720ad0ea6936889324d222544098897100648c42fb82410c460ea41db8a25151a60dc54543b7a4ee12849858a7e87532924525930b149d04163f2808b043e11ccb14858d0ea21d542d485510826596c11186d70cd606641908895112622643e3881324d220f408283a9076e5a64226862d0c6e082c2fb895d0c46351c4cb86e524ee25e43e846378722067ca0085b703aa0904542462d8fca022c2c6965b0cd61b5c209821f0eaa1544239962907520edcb4c844d088210ec0cc82230ea20c8444a87c7020a4b042d4871f06c20e241c3833f028e196c349936901b65ffc31686370c5645fc381c5b3216918de4ee8e4d228e444411f8a848c571a5c88985b320f90ede96087e50b1a4a3cb2d86d70ea21c7c1149461039e0edc9eb8389070e051c16e844d0122023c9ad8069004618ac37f810e876f1f942c686d70cd60b2c4bd815b00e20b741c7814713060edc9c4899308ad0ea63f2808b043e11ccb14858d0ea21d542d4965b04461b5c3358199062e0e2c1c2964705820ea49eb82dd0596023c0ad43a983aa0f8c2fb895d0c460ea2239c7e5011616343a887550b52596c111821f0dae19ac0cc8321112a1f1c0828473070a591c13d91d52d4d04160508b2117ee0dc408244738642224c934889510261fac4cc85510cf611cc08d8119002e0b2c031805d068e08a40ea80930c6e2eec1204637950a27f2239c7030c6e1f8c372879d08e62ffa3f1d473181918de2a886f10c6e523c29987011a311c0e3e8870319fe1cec67a47d197ea2fcc39dc14d2c3d1c0e2a886370a6e23745c8814d063a40c231bcff321d20c1c89641058436028437281048827066433d87e50116163410f87550ea2014c0208045009e4c3c2ac863704f60d843818413014226ba209c053009e156420989b7139a251c299849303f71bbc0fd441380821b949358895103a104c4d38935135614dca0547038b56149a31bc7e501161634987805100a6596c36b866b2d4e5a8c8ea844d070e0b72209d48f0b52579c7f9818120b50c7e24a893083bf0b2c48f408b8116088c10f87550dae19ac0cc81df0c6e104c18f873b033219ac36b8755043e088c0ef84130c6e4d1c44a8899102620f438181a308f216e2381c6e524ee1ebc466862303b21c0a39dc1990cd61b5c3aa821f0446022c0ef84130c6e59fc936831f112e324457e8bd516ea200c471983713ad104e10d80a1172a2c845fb88e30c4618944d4431f83320c7c44b9346863f066433d88330826) (q (ReplayFast.packedGroup 6 0x17ac4f242858ea60a14592829b2a6e26a44c9838b280a25a25bed3210b0125a630184db26aa2df48a3891f9a9e25a448f4993935254dc14d8285164a0f2c0da9215280a1afc9f28993015a136c6408b7d8d2e218a4d4c9a9164a169c4fec56d0c0526a65be83cb0dbe13cc4d484a70b4e48541c289fc96fb2c9426c886893cb1b7c3a385a716fa2794b3947e39eee05c472a44e989be1f8c2744db58fa20f2c26f86df0e361d0c3f185fa886736d483d43cb8ea60f2c26f81b5027e33cc21987d109d136fe67996a49b7b21542d34d5d85360ffc3fbc3bb08a9136e6ae87f687971d4c14d83ff036a33cc1e58dbd0776115426d84cd23f64ea407b4dbd8ea60f2c6ddd5372691269e81e8f6702d638f21e5c75307961a6c6dd829b050a06d43a8837b070e0de4a0280ad1902269c43143cb99e65a946dd95390d360a140da87510722280414f899327ca4b0c3718531079632068a38d4f21550f2e23c83cb08f611dc6408c65190936ee3a88dbb1b461a6c3014dbb8d3621a25a2cb451cc536d671181711e912f765ee9096875f25c41d78a189b5f42a48a281751c9536ae0ba8e229b4b09cc8684da38ada16626d0c16d2019367e4cf92149b2b1d4c2a842d996120b6416a90b6836b1d4c0da4d8d827e543a01ec0390079337616282f48aab018402e8554930b2abc7c74957930a255c21f41b5836a1542270d39f09c21e8221fcfc50302409a128d3131e2e059c6e741b584a2175426c8cdd04a2175414d81b51b1a10fca854d8d84a2175426c8d8d19bb1a3466e4d8d84a236340da843f887e136c26c871b008e4f826c6c1b504a2175414d809500ea13346ca85811b1936560da82510baa0a6c04a807504561c6c5bcc74719c51b6e9069732836b094426d871b16f21be40da86db021e54e41c38d938cde254236dcb79036a54e412885d50536136436d8675070e2e5c68646db84a22de42ea81b52a7213343a88599070e2e5c2c041b584a22de436d939f099a136c8fd868d09b21c6c15681b50497092c9f041b5ae4a483c0da95449b1b1d442cc4d899e5225a60bb8e068db71d2c12885d50db62de2301c60312d23634bd38f0a9b0f4c141e94d5dadd638f40b88f669a9f05cc0ba8dcc9a1b0ffc22b4cf380ce54d266ed537275d2de612885d519ba01945bc4cdd84a2136426d8cd58cde5a8a65ac1751bed32c68498e0b02de4032652d0b320f61a5c8544c839f4a42740c7900c84d309a41334c7f84d609bc74e4b258bc61a6a130c07104c12bee096922891e3381c0b7900884a31c6c12885c90e961d0c337892511e22de40a281430721249636e84df0fc617f2478c2510e8e19bc38d85c9055a4f541c786dd0e861d2c2d38afb2a0221549d291ef11e24e64a9b48f18cde1c6c2fb824b0aee1f9a36dd39f2a521b6c2ab44e1ae560f4c01081e4849b093412a865a84a31c6c12884e109be19bc9d795f50bfa100c31786f90fc704fc912951507b9133e0088158875342cc72a8175229d09463a986dd0cde09441d4939f0df21a342ab839d27ca018c31088f1219e096a1d4c2510ea61f9433786dd05360ffc38d9537269250ec9d791ef099e0feca948557028a04e41d483910e9224948e087e31649094633786dd071e0e1c159953924920944434426384c6025263ecf5f02ca40d25f9c697228d2fae859914f02e63dda5eed0750d2e423a5cbc64b28192e263239814863725ac18d4869971221a47964b89ae1a05d40b98dce90d321a470547f7a12e3cc40bb8e0e8fe71fdc3f94b7d8e365ef25bcc7d10aae0fec9d74b73827e4d9a592d0ab164a42ca22cc67508b12d160b88db6964b1a5cb66431b8dba0c6c0114abf957e1e82584d0b921da0b5c7a24afb8dba27f427984a70b4d2b6e34b914e957f142ca9c4a8588ee2e2a534cb5108ee2d6251cc47717d921ee43d8fc084af3f1c88a830b21ad011e12b8046944b2b0423b8ac888f311e410d4a19804625ac1d04a07af361a72501c6dd2d2d24464888f1d1e460b4c7924a018cbe198c58443cb8796189466e8471195927fe20192ec93fb1b74a9c8f1109e61d3425286472a6e17d24eec027005600946e542858bbe0a1205dc0bb13b9130e0c481871dbd00f601e84c28fe71fcc77d81231e4527de4fb818503023efa4fbd02103123dfa226d7f708ee46a20fbc44d1df107be0f781eb03ed02ee06080ba93bb02ec06280bd1c0d21e600d971887970154bfb86cf0e1221e4439883325de5be41e58d4893b31a5c8554985a0c206047fc47e398061f8c4c289578d2e255a431c86320f9275e36593a28097012c3ea49bd841a0cba4d5ceb313563ea24dbc3f5267126ae0c990a0926b0c0c18590d88fcf1f9c49a49a98d763d4a4d3c69500aa18b415089fb14ee5ff451a499983023f724c9c9ed1776155a4c2c44d1d3525b60c7900092af415c0c08fee922700e448949479d1e061c7c348a39cf2228c7ee47ef81821fba4a1d53912731a449bc4935937a361c74181931ef5247e48f8f288c5718ac3f749318302062482349278df654e449347f7824e1fda493c2f90a5d218e4318fc4924b1c6c1bc874513b118ae062862a923f3c8434b8f30922700ec01b8e6a921b24347d582d91f8d24467d882d505ae4192486c2d505ae3eb2480c0371cf923ee24d8d9291f323e481081931efd23e60c8818d1f7d) (ReplayFast.packedGroup 6 0x21b46354f3b955a0d5c5d94f398da60af4acf4f37824a3cda21cc04701a610e4a604f3782623e5a090c12d02423f3221cd3c908713cce807818f1f4d1b6e5c486da9e4b44bc8c0870722f93c7e9fa96729e3b129c97a97ea9e0701947814f11a16205cc7ba4f05a3be44da781c05d09193bf620c84849df70d3462146318c621212112c25f044a0dfa2c8c591268d3be6069950a9b17362c52a4ef78c4a0ed2778c1b3052d3bb61508b2686173fd418590ea817f02fc4b04367932e0d9c5af44138262104a76fc1231f452c7658e853b0a662cba58ecb230a6e2c72627d0b31dee061c7fb4a8f951e0d446274ecb9b420f0c1424ec78cb65934abd41e383c60a5a762d0ad1fe2061c7784ec386da0dcc5e74ebdaa22355a519c35d14653aee619945d19753ace1b68eb29d6f1b2ca454eb386ea2bda25dc4bb15ed3ab633d848a8a7b0db429e4ea9ab8633e429b85331a253a9e8a490930b66451274fce9f2161089e11380229d3f45e42d9917c9d37038cc154e939d62064c7d34e91a08e3db40b58e429d1f192422e97329d13023c1d74b45968a3aba740cc2b035a2f626edce811e5e38340b5900e9b673a246d6cdb304d609bc6d64db39bb636ca744c3b702d6397e72f826b04de3a1272fce8d04da405a1dbc3b71e7e09b472f4e819d023c640b38dd09d0305c40b28df8946b0b5c11e8a349cef305c18e8bb29ceb06440c98f8e9ce73e0474481871ffd39a610e959e990739a46414e6d9cda06240c38ee29cdb3f840c58e7c9cd339a40c48181208939a67c781851fc1399e7f7818922bd39866a094bd1a89396e78f826b1e4d396636786cd17351d863b085b69caf4aec5fa455f8e52157c3934e558da62e523b0c761284d394e8ca91c69ca300648714e4da64209fa723c54b0a9a595a71fc65f24fa55d270ac65f24dd2a768588ff5030e3bd2410c65f104255d247cd0411c7e05ac7b4465591f23852324c6490caa115a467c8cf1d523e7c0c69006919f233c74881871f11233e0c181811ced214654e88cf10a139164e085969c7b0a845334e2f81d252c24abc95713b138ae8ee918c9b2b1a5c7764c03ae0e4252476d4031b29049e09388ec953b052460148c7953a231a714c6632b19389632f95049c4704ecaee48018caa200220bc41730251bd647f86f49c3319fcb9748078076201a356c36d0d59385e33c93ec939f1bf44e745018dbe140270acec31cda063c74348a1afb2228473681891d3d0cd61b683349c1f0dd41b68960942b51248584335942a0cd2704c74b0fcd381e10d8919251537fe2978dfb87ea0f526f0c30306023ee26edc26d1c3537363bc91749b971b74aac49499292372c63a83631841372e4a48b4a84ef49b493c82769b8704b40908fd09b5353ec6d44d7f9afe41526e0c6470c9a0a526deca6f05422c024ecd0b513b241f26ddcf490d2e3dda6d0cdbb1b423cb40b48f169b4336ec0b98da09b773d8c8498165207136d67a58f790d2e3dc25f9d0ff17e645426d5d05d1eea05948584da99ca641740b390b09b4b36bc27083a98d2e0ea26cad0cf03da0b141784d7fa04a1a5c82f4d7ba37e21a239fc73f1c153576aae869c836f00640db918299e747549e4834491eb23d485849df819a4e12267c4cf13bd32d64c195fa9963100c90b4cad8b3216745dbc4a70b011f8e634834d176507de3f190b2818307dc85a40b3818202ca584cb092e0a4252584c9f102ea05cc21d8da8955f174c242443f887e41f24ffced7030e3f52169c2d3161127f64cf82f693cb0b24011475b80be597a23fc4df0eb50b6620c85a685a70b647a182d31e650306060847e935305ac0b68e388fdf3c6c0bb8dfa8c5719d412f45098fde18aa25ec4bd1352060c28449a99d26060473c426984d23e2c7498193208109a64d482691cf126a60c8818d1fb9264e3128cac930b05a40b28f66928f3a9c4a38183030239d24b4cbb712d2060c0c08e6c92d33a7c0c68f94897b3e84755818d2011094612884bc8c0326145578601262109a60c78ede84cf09a41338da5220923d682e81811fe9232e0c4818b1ce11fde76c81691d2d1f468548f6f02e2392a3a0cfa503263aba2efd0991f42063c80444e9a0ee063c7fe44e1a1fa13766d5907a899b13742668dc302ea3d1226ed0751bfe05dc79044d1acee4a3a266c17102e6387220dc95717b90f2e32688ca873b106c3be4081883602020a2cd950ea605121cdc9ff01ed06d61618d5a828b05140da829b0136024c00d80192cd60e6c228839d2a8a06d40a2829b1b76026a1cec71b0d2259321cdc145036a0a6c04d84d10126106c968414589a20f2c36f814507360e742ea84dd099a136467984e90df24a1c8fd953927ca0b1c162838509c225c417785ed08ad13a60a2839d0baa36ea268c5df29fd0e760a28d5d0bbe1fda1cdc1450b9236f20a2cb2507961c6c0a284d109ba04fc07e87530aae014c1ce84e90d7e1d043a2839b13be0a121cdc3410c9a0e6a274c145027e1d4c3e883cb0dbe1c6c274439d828a04fc3a98db4873757dc1a189b91af50a1665882851c72059c81c428582d232d20a2cb25079606d438d8285273e1be4346875319e6155c0a29215127e0bbc162839d2a724f9447a84e11afe0e6c2f6865a873b169c4fe839c89e702ac3f3439d8b4e129c94386f90dbe0e742a284f30f42))) (q (ReplayFast.packedGroup 6 0x4b2520d0d9212100a601380291e6928ce5209093146504be0978f369b6b4244869903697e73fe4622461b8c3611324ecc9d917e504b68428129025a3caa1f6c3e507da45aa1f7c3e707de45a24eccdb502e627620b8c171212139c601c80371ce13d6e845903302ca3d6a71bd0371c6e05ac7b050db87d60f9489f4c7d98fa423a86cd7df206d435e10d8bb516b206b45b44f239f123e7c7af8a6906063bfc7c1816b1bb93626a8590652d29353e78d8d4f1b11186e23c831900aa1b941a6861b0c5920164028f22a1ab3c0ca93832ea1a7059c71b50d19e1e05a47914d9185aa36427a9d6171ea63ae61378eb894b711dc52d4f5fa06a3d7c0b58e349e5311dc56b48af915e08f48094f1b9ebe3c6c8474f2182da3c82478c1b711e205a40ba8df2836f38d481a8167211d06c60d881b6841f083c0ea41719ec205c471b46938c161a4a78acf2902d205cc78a4f29a01205b47944f1b82e238d24c2cf1b13093c46788914ca19b086c00a8b20a19712945049794a1935814b098528a0530fac3b74f4da0523d340b2907ea18f39740b28e8a8223042408394c302212b2e5648acf15822b3456584271181430e7f38b8c9fbf3f7c5d54807816e201a7c6cf8d2239430625384ee9d8357e476050bda0763d940b58e3aa173139c7a250b7acb257ba859c0d12cde5532852c16b1ec53d1609d93669c3b3d1470e816b203d11be5ef846f17d9281e330847b140d394e23b85b9106e20d49348e52940f281c2dc46358c6a224a851c47708f631ea5abcb9316ce00045ab43f987f217d2850cc27035a2f5284ed16d09f63fb284dd629020e12d48e44e118a663842460c625118142068a385b321291f0e3e1930aa0df188c1df87a10769354e837868721010f1e1e38a1890430a84410427598e62ad45a48c1f04ea354a84cd255177928ce1aa8a329ddb3bb45485097973a00045af44bb89760d6c1aa8abc9483424c5208b6ea1270d5c1a6835b14c939a615e8e68941b225c4498a0d113141de83b835d06b6290a846c1651cc542063c28734a07b49e49964d2b813234ac04d4debadaa05a40ba8dea9c4f389ca8f907e85fb189417e4049837a01226f1cd2d063a301a3c2c6ef20791abe36586d317411aa610c84110e2a1aa435586af233e1e12354c4110e2a4cac6f1882d0d5247fa83cd42d2c2141de5e08357157141ce5c68357150141beabf8cce94770d741ad8a3aa0d31a3c14c50678d961592832c2b51a9915965df86d31aad13b620684ed06a21592831c411081a3092123c66305420864123505faabe350a821ccff035a2fd281ec6e50de230122b2c6a30ac94046696959b19ed078e11681e294830d341a88a408e131b2c38448238dca1bbc62a46b18da21b2c62645479046151a2b2c6af0d521ac42b2500b96ba06b45de50078dca52b27fccceb2a9e332a7fbcb1b162e06b456b480d911a20321c0c89325de0e027f5d27f156d3fa636592509fcf0d6c1aa8b629fbf0d6c40cc35516cd0bf6c1b88191c5109c6ba682fd04e13f3631289789f6319b47d8498da4462634bb04fc78e4a220495481510ac6158432186b32b3d39de07e80f29c33206434c4baf8fae1a3470c40a3ab8e2e52025cc6917662d0c60b8e7701464bfc1b1804b260519065d78b68814731a45a18d490146305a2b2c6410ac93efe36990629f6712a49f94fb187761b74b4c4f3181161d5a0e0c1c117b50d6633083588e2f4f8c272946c8c831c5c3204baf96b22b240518bae9cab1b4472a457b98e215ea018c69100613c6e78d816902da3cc278dcf1b02e640424c2d03d130a425a702c6bf2aa918de0fe86369b934bbcaba4b0ba4ca2234aba4a7d961629f470281651b9137462c6967c93e327c45028e0d02e637427d5d1211f563f8a7d6d3512a16025403a8bb69f570c1c8734fa984de09cc869417d9116020c0be4f8b9f1644ea7d1c58b23093e7e8198f5b02d638c278fc58b1e3d3e2e7c5903c9f1b43b434b91169f17063c7ed4f899c4e3d340b590289e671c74325865108325b9a498cf331262427a7c3ccc10a76333a7c0c3f72a1a08227aed0352266063c7ea41ff83fe0962771c027004a371a708ccc70a6e330252eca630a6e29724cccf5d1dc522be6e388af1c21177e4cc85de9dc7322429d8c9c9ceb39d47718fe1031a411273ace751d2e063c73e4f7f9ede449c16a91449ef33de429d853317413de65c8853717312336466900b2136063c7d14ee1927e21e46cf4e958dba043a73dce951cf63f7c0c68ee09cf7063c0c88e7a9eef3ddc7b5818f1cfd3dce7b9905a9d2b3a5482181931f193dde0c88f6a9ee73dcc0b6914a9eeb062c0c8900c9de357f47784f3392623cca7b5cee5208e06347f14f69a0ba3fd40c791649ecf0ff4104498b86de262a7a9c26b03e6585a3b3cf53030a1d9a7a9d04703163a62498cf5312623e427aec5370a6632424cccf5d030a26627aed04103123e2a7a9c18503023f8a7a8c183030239c2466d41f119910ee21d8e649e9725ac9f980229e8f3b947f18187213d3d0e38f8f3f855a3cf65cb8b891a713cee4d192149cd31b4c73444cf81c6133a736c15120712ab60ba8de4947b3cec1ad835d1479297e556835d06aa297a556caad06a231a23a0ce6d0e825eaa3f1c7e306aa0d6c5b449fb93f629c24dfcc2d196606b45ed486d937e) (q (ReplayFast.packedGroup 6 0x145c3ab838925ba471478f94010e3a1f9439782d906ce1c4a3b7ce1d0d2e269a389c84526b6075401083bc86cf4b742438b8928f64d6cac583bd003e4f9c38942d98eae02c418c85170fca1cb439791c51e3e0b6496e94010c5e23f43b742d986324b74a00862f0eae02c4097851707121f94396872f0ad247142438f1f10fe1c7411c8b8928f60b64ac589dd06ce23bc29094b691df04d4a4943679b2223bc63e891306ce195473d826903fa03141f581312c2d28d631788ef0c16338a477c3970b5921fe9ef95f090974b74b1b45178a2e02c23f7ce5d1b6205ac745436b86d63acc1ad887e8f7723bc8628f6321fa38e48a09145085228d2295cebb197d0c6605883190a2f15b4a694319816204bc3ab91c5090a0e448e283ed06c20c642268055196e11e206ec0dd183a05a40b98f0c825f145c071815900fa0064058871d2bd658a42b6920b00c615d42bb96050b5a1d5c36c87bb03aa19ac42296a70cb60e5c3478692824304bc0908edf2109145e05887570a2e3c7cb1545178eae14ac28b80b107223c7c14281070e5e1cb400f801d044a5b623b7c40f0b59184e0fe81f9217d14ae28b80b10eae19c42c6978d21362d5c97a451f8346363a28bc0b1078e1d5c286c507086a471408396270211141e69592f51bc10f1e07182e0862b03542a142dd9b6a0b740ba81691be90b662f98258849b033cb9c40b18162169a0d9c1b32475085656d914481cb095406883152dce0b6412640b182ba0854a00838f07120e3405885070a1a142c28795f10286013406780d727be03242d5871b0ea21d1c0728abf0c421b747a289450372145c3c08259172e572c2f983c68a2f05745198fb10b323662072c71b0a6203940ae937903d63b0470e8f5f04ae36cc34a869715be212c56b40e5820203941ee40b1842a0e341c4838f0b561c6c37d87510e8e3714058890f0192145c28f81352c0a50040ae8113003a03b4b4d86dd1466387a28bd605026a4b74b1b94010c5e145c08986dd01d9145e0ae86128163371496e96370e36057405894b501925a2c990962d046204ec14a8d9125ee145c12c8a331e46404c33682d70b323d8a28bcd392bf902c66e292dd2c6e1bec38d80b10a56145a309c5971b763662295d28725ba58dca00815d0f0241a4149960b046208b47788a33095e0e5c63e89ad000a14ac7af86970fdd14ae8dd962a8a2f05740f7876f0a2e433c30982590a5628cc2528e1f8b2e366228bc6210a2e387c852859927f11dbea1a90cf04b21fbc5198e1d0d2e3d7a0f7d62b02761b749b340b18df6500496e862f2c6e13dc0ae937903de07ac4898ec104ae3e3476e81ab01623c3c70f8ee31c3a38dc7af8f6109721dba787cf0f02024df42954edd92264b74b1b815d023a04ec70f8ee31c3a38dc7af84b9018a1dbe6d983eb1e521dba6e2c71b019e3714a5c809500ea01cc6714dc5819e243c76e94fb1f12033ca008dc5036207926e2d4fb019e243c71186fb02ba188428b90a51b893f6e0d8969a9f131e0414c82312d113b76a0092dd0c5e53ec9a48e1e9d831f8c77d847704d1387e0ae8dc58b2e39d26c8cdc51f111fbe3f78f8a8e2709a432a86970fde44ec7ed81931db90d9e6d98e1d1c3e1c4c6c88366842b085462ec7510b550b369b9801721b908560ae82150b2e436410a859702ba3684b0287570e963b0210ac15d094a085416682850c064dcc17680e5128a1d5a166c215094a057462e8387050a180c2cc84e509ce1d5c38d86fb0e8e4d9c4a2922500c6017478183cb216e0adc86f82cd2509437eb04829ca16f13941e584e7244a42da86cce2704a258146414c5dac460e4210ad0d902ba1d5c38d86fb0e8e08546d093730dba489210ac59926920854aa68c5d01ed43761608094a1b305742d5871b0e8e1d2c1c88ec12c0a368485985989d8353ec0ae87e69bfb3ae4760470d8dca564438647738ee605dc6fe50d3a0be318a864d5d90b3140de864911a9e9b40dc7a650d1ac0a58a4a61810900ca2242864d08902e63d5a6ebc2292791095e6eb82571fa60c1c86e50c3894a3caca0b8526a14b0eecb5a509388ee3bea504c6bb094a282490e4ff795460a8459c4e3d9c7a2be27dac60b09953c3e35c86c10d7a1294ba44ded9fee2baa6e9c0d12125044608890c89b8b37140b781771e1d37166e2816d1bd91fbe3f7816d02de374a6ebc25706060c047da4dd59bae05d40b48dd49baf375c0b78f7aa12742ccb73509190d2481c1c85081a4ba44da6f0c109020e0174b544935926a37847e74f559eaa421c0b99118a0730e344344bb9894a149c7958529177213aa7fcc2072d35389e1c48284900b389cb728804912312b429385290dfa2242088c4a50221380681c8ff91c0140e60b481751bd940de86881732e012016402907e9ff305bc7ff4fe78d8a14aa7c0c4a50a553ae61358eb89dab4374879826d1da93d8609881291ec1359e05b80c51dad186e840914a866f0cdc6b380468c0f181c30d4efb9fce3bec8614cb5996a0e4279bc4b1059603ca79ac267097536ee6bf816d1b763dba795c6b70d7214a26ccce39214a40e25abcf0324150fbe6cc8fd687d32d5c5d4412d825a0fbc8bb83e922cd07761ca81dc9e430834b2d8d6903a93c5632692170bed31f67c08613099530767908ffc87db3c5463e412d87d60fb2093c127183a) (ReplayFast.packedGroup 6 0x19d40678dd72bba013c038875706f24f5c077897b0e8e484a10bc2170116012a10bc00b00961d5c1bc8747042e46fc6a683e2842f4f5c6c480ef01ce49d20eac8750d2e26aa0c2c18506060c046ec8f7d02ce3e4a0c2c185060e386c8368167202d03966f596d28017002c072804b03aa04ec08082cb07120d0a0eac00b2c0a039402592e903aa1f9c495884c83ab012c1bc8f3080170394025821725ba5004aa592e904960de48ea8343068a075435d864d0bee18bc943800a84973cc4025421781ca180a0d9c9f709d23e520c2cf9b1bbe059c7c2412f9ce604bc750818d1f2d04be0c181811cdd039e03f857702b50396073856d18ba012c073856d036604bc0c2940125ba36749878da32d3e039406a897d0356085c5dd879f0b55085e9eb86c52149061610b95e481cb039c2b6965100961d5c3a3818501c908f6839835b06ba28da0d9c0e70ada31740d94217a95e0b2c9b841b38096039c2b6969f1b46594498787570e8e06cc07184e712e20ce20d9c12f0096039c3ab87470ada06ccb4f8da3261e085c9b882af05621aec36280ef00b6056c22584f11c8e051210bc7570e8e5a7c6d1856d2ca24c3c02585a7042e0d0435d80ef12f60ce210bc229276627b4271960d079506ce073856d18ba039c6d1804b0ada04bc1c88f2101ee5a7a097c0e70ada012c1bc85aa81cf039c1c7804b01161de4a00804b071257dc6ce87570e8e06140ea838d0f3e341c0d98a3d03ca04ba0d9d11921fa3d8c71c8ed9218a0e9c11e826f143d04be425812e830b2e5c230412f84ce04bc512847706b62c62097cf6f02ee392a073c12f21224d5c0738868825f1d2ca6940e7ac0a1d02072cda31f625a7a058c1b3030a25b47cc404b8162012c0729605062a0e1c10b80e71e3e041c00b92850fcd039e058804b01ca085c09783150a0e039c16e83872c0a1d5c2d2824b25ea0424083805d002e13ca125ca33090a06dc23c844d00aa092c29b90a2849727ecbfc821d0cbe052c79c412f842e012c07280b10496143409787568497012c15a82ad0162039418a8217070e58141258107002e02a43f3424b862a0a142b5871d1e3e139427387570e8e092a073d6132986039c14282b51e39085e99387e5009602c438e80e501c658a4af59327042e482c1e38149062a1d5c51987471e0660ac6d78ea70cba4d84226805513f639a4bfc421781ca038c0ac807d01621c74b148577086a2de43ab4215893a41fa073c13f2c260a1479980e681cb012c1c780b10e3a012c10b821500e636842d2874701ca42ccb6f42158162012c03982171b42085469a96de842b02c40258073042e368415683870eae4714b1a821507d9085e02580b100e615b48df94d3025f16943a380e480e7180c2b68868809702c4039812f049a012c903961d25ea0b32025c12f00e602c438e804b0582085cadb809b01264f2497a801726fe36848e28a332a9a1d1c28f8e06842f01cc12b804b025e02c416985a51b7e53ec3c083850ea2368406e9639042e0fb2169c07304ae012c09780b1070a3684a98875707da4714303425780ca019c1974217842a4bd410b8f5b03de29041378b1d2199085e84987e2842b01542268319069a3d6a0f7d0c71d4507ae35d9606827b3e0c0c38e8a809704bc039831701621c740a485770ada394403882e1070a145c2d287510e861d1ca7d82c11b1236fc86a83e304c61e047fc93a50c4210f410b8f35000a44dc75386411d72086c0258af30cbe3ce2097c07301621c741c6812f240e04f414282ed03d61d0c9b341eb80e604bc903838d050a5874ae880b0830b06240c28f828367422c7e98181206504be1c69039264e180a03acc7706d612ea039c0b100ea16940f5812f28024b74b1b81b3019e53ec48783890ea21d0c3a38f8900e65a24519801b00320f4c9cc862f042901ce067890f29f64b74b1b85a528021c74227856b06ce033ca0094fb1fb608e40d5811d1c464b74b1b9529008e19bc03996e70dba17bc19b8ec11226095c0f7826921b629a416986131ace3d4a227d4fb1fb615141e986210c5e0d9e76082159f1609a434b865483df21bc89a8f79014501ce67193e100e65a4a0d9c0b100ea04bc0f585a50e3a07bc2b5856907121d443a18747089e28cc1b392dd2c6e54a4a008d911f3e38dc70e8f5f1ec20fac062876f296e3c8c0d9826508b257f410a44599b2207f47719013115e0b5cb0b80391dfd06ce0628d9103fa3b8ca0094b50fde39c413796170c5a06cc457444f86ce096469c94b525ba58dca0094b7219e0854760876f1ebd0d9e85c962a842b18bc2f88d870c4107be0588075025e07ac38e83890ea21d0c3a38215146607bc6cc42158e3a2e5c12c82151a723664a5a844f0976433c6d9431986d218b216cc5a50289085638e96730afe1ae4ba441eb816201d42d2971b0aee15b42ba8e51025e500496e95290ef20f4cb1b83890ea21d0c3a381eb1f120794aa2862f04ce12ec10a41eba5ba58dc3bc8d9d05b21e840f58a33042b085487e41eba5ba58dca00878108b207ac9fc8267159618b47bf42d99b3a4b74a008e512e3618bc310969b03aa28cc88c877d0f7504be03a874b072101d6058871d0632500496e85170eae3c7c8e2887f025e033ca5c890f012a19cc00d801900ea01cc1de825b0dae1cc4b4b8569146904be18c80b1025e)))) (q (q (ReplayFast.packedGroup 6 0x3f1c61a412d88763cba08ed2110197032c7264109aaea22048ca918d305a1bc45eb84e917fd041eb1d8109020e58a402e8017015702ac428407d8cf221aa001c00300fa07542e1963b0b36047425690d1117614a416786fd072a038ca87970300ba542c25f81dd2a7a030405c841b0e0e285c209411d800601f40ea85c32c7604743a983950bde038ca8796290836017425f411d800601f40ea85c32c7604b43a9839501c6543cb14970300ba0474167950b097e54f406080b9083608043838a170491000e03e81d50b8658ec2cd828d095a43442948f2b059e1bf41ca80e32a1e5c0c02e950b097e0774a9e80c1017217ec00189130826106a146c07d03aa170cb1d812d0b360a341ca814901c6543cb14970300ba0474167950b097e54f406080b904020c9c383841ba7d242ba193cd2d141e282c1938afb0bad0e56498838712ad0a36b1d865f072a272c4988361070e0a3420d4395ac7604b4071950f2c525c0c02e811d059e542c25f953d018202e4100807b04921b2c1ca870b0649092619487cd25e226cc4e48249130112fe03b9550841b55d4349925083ab166c03e85c3097e083428f884b03aa27c228fc38509b6485479d82c705c112fe25f886e85130efc14444bf8b360e1c26d851f095a023425f96948a3f598c28f80c11806218c34b870283ab50ccb31844d0182218c0ea86971ccd17b652a8c1f18362fbc044862508e2393a046c71d0b02192c328808c8ae71ccc70744db870e133426d8697123e3c6a2a7c7ef052e0dcc1ba8997061a222c5108ad906b603e40449714897f542c02e92b31e56581a234c7850cf6109caea42eb86ee514c6c48f42841b0b0c4549215041a0e1400792232bee1934a2c4297884e4942046c60307da26146e9808c836f27c4a1989d880fb166c03e85c3036e58ec25685290a4e1bf41fb862f1122018ca8741b78ea601f42e1859b0e3a18b42a78573036e15c49f1950f01c6056403b82ed0dbe58ec14b8ebd18060d74ac1429780c60194317815900ee0a5c6018f4706da0dcc761835d14890a5e0ac807706c20e1c1bf868f052e60ac0eb86110cba1b1c15c8c030f0a49b444a88930f8e46c41469011234a11a2146c67b06aa1ac432041b78c5a268cb1d871d05d621444988385070e0bc416e85ef051a040c00e801712ce2e5c5f9958908e206dca41958285d71b7cb1d871d10a224c41c2838705e212fc35e82eb051b017405580ad0bda0a44146863e897f0e1c1b0867b0b0227e45cb86e3140249ac44991b1097e059c3b38469021a40423b3d4630d270d543584167a0765dec0b38e3a8ae71b7c38e89cb0586080c3dd85710ae61b1c37f85ed0c124fea316d63b0212041cb14805d003a005c4b3932110a1153e9f183c2897f3e446f381671f4d11a65e78a550296319a125c5250a4e1bf412592b280fb1d4c03e4281aa7211a4657407d8b361df42cf84ad0e3a12fc03e82810d2618b43b38065065a153c31782ef242a03a42f6921d0c1660aa3b3d2b30a52149c30784cb12c918b636f84ad1346180c2c0840f0c591c4e93d973080fb0e141c3893f242a3cec140837f058e48740ac8c7d07ee01f403b862f0c160a5a25fc59b0efa167c3b784bf0d2631dc425876713e11a4e25689cb12360554afb8573108912fe3b794df06c212fc63b8ebd118e494444388810f7e47843cf93ef16e231445cf8bd0897f166c3be859f070e1dbc2568623139605541bb85730d2613346c990771dda38cc0b88f1b097e371c2148a010e2632fa3cfcc7503b63082389d4df24a2222444387fd10661efc389879f115e5cc45f88b9f171d22be5f18b9f17051e7e65e8feb19d51dbe2cd877d0b3e1dbc3cf886f8e62212e30196630c251e7e2cd8361070a0dfc3f78ebb0e3a1e7c1f68f4d08e221ba3b7c59b0b3e12b44e5891b02aa15cc425859f139612b41bb876e90df2fbc5c6831d19d11fbe21392510e1622048ca87ee909757dc422c02307420fdc4d68823a3ae485c1c847efa93a1f4c5f647bb939615c42b987ee8efb170c3a9877d0c421eec4f847ef92360554bb095f700461bfc30783a08f774f8cb4a47aba9f6376a3cfc5730f3d1df631087310c42166c2b9871d0efa0dfc3cfc9f12a165a54265868f1a711df61bb859b0ae215cc3b7c9f10d271a4cb4a4767acc6113460147038e0605cc85547319b1227c2349c91b23de11844ce869307411c4e64a8ccb24fe2a42320d2510d5a220441196408c5b132c79946218a42376a309c6130ece403c0c88eb08c271d9c84f4607adfe06d22f7cd572e1634522a2c7ab1c85095612a96de8a43598c428851f8232589c08d451982923dda28bc5b11d51143629d8a608a0f35ac470433b857e0cea102c0650409078e34781e289e71b2c72c44e9a4e24d148c644e3858627aa239c3e108e512766bd8da0840b019c102445987120d0207dc4bf01f5113e0238ec6889b03a4170444b8026013c08143a7a91e2bb21b5c15d2a12488a1b3c5210a325d8219cc40d27a50cde36588c0865f0dbc1b48bca86331b7c70242ed8ca6195c3268e9a846f55ec66e823685a738447c342cd92d613ba157c5691831023634b80dc8097012c045800b842e002c025875706f24754679808d2b69092e03280630c5d0236030804d00ba023406782c11969085e025808b0096002c10b84052fa6) (q (ReplayFast.packedGroup 6 0x272c33d83a325821e140608735112e22543fe87eb036e231464f8c9308d62f820dbcb8d19921ecc66840c19a2234b460f8bbd021a03e4784403d8b36055cb3d963b020e5c0ca8782cf28a6017410180a92a1617cc20d953d017200f406084130e0e282a0b3ccbf1aae34546988909102a1ff44628cec824f160c09386410b8610ec0b386e50a563984761833882cf19040ae85e9197d049e2e1812709ca188438f8ddb2cc6184c1c389d90be617acb328d5b01365e047da921c824f170c2c1843b0292134c1d1812702ce14841448ca882cf10ec0a48c23197e351433084e9169a0bac65f8d45157210342b180891af1049e27281270d261cc2093c43b02920ddc1c2893f024e06dc1df8623181e2eac4718b3a824f308c5e0831d206d00a6001829d0b86059c014859b2cf60834440919501ba049c95d86212b7e1b8ca2241278052166c06e820d11121ff432f83a30c4212b42c084072b122fcc238842a81bb5c6c1de80612a1627c2014c4b90b0607bc0ae85b1084e13dc4258385070e0fb47a680dd024e031434b81fd130a17cc17785390051109e0ae862083df05742d8862109ee212c1c2838707da3d3406e812703fa031434b89850be60bbc63b802983de290401480372051059e272963b0b3659ec1938851020e149cb3189a312620d841c282dd02ce4d941ae83550cbe11f475b8a62864f5c6ca87806507790a7600183270b06170c4e5868b0ae205242c1967b0d4e109c293945b243a092c959840f00ca018c02e8137077a542c9aa893f0042136c0f493d70a9e5a9c11786470539109e30e829711024654c1684270e16197c5aa835b08d11a9e2b885832cf61a9c293945b2b7e487412592b30dfa0194031805d026e0ef4a85802109b64f5c49f96a70c9a0d02353c3a30c3a0a5c44387eb0d4e2e0c65e8ca10f663252353c297110e1efc3f588890ffa23143538cf91a5e30245cf8ba48d4f109c6659625121250f230ed67b0586514cbb086ff05ee48542f990cf070a510430e468bacf658ec08397032a1e0b3c161945300ba0bc49c2950b0be6300c05c841b007a54f406089f506ba1c1c4618412864f166c27285c3064e1a2c6558ca70d961c2c5ec468b8cca1a2c440919511121ff41d188c50d4e4aec5f446a78cca1a2c44487fd0746231466d4693858627d46ad89f0864f1a4c0a68e15064d1a4e0a683a3081a19942b1882d105e1ff4445949f140a5262345d39329324d2c1ae86cb154627d45d44641829a052c63041ef8c06598c0f7443b9a82053421d46118dca1b2c8d396668a730d541ad8fdf16c64a345b0447d88fa17ba28fcc7306a22ad223ec35d29e90f161b98adc83bb53b466d403b8d9649444438813111220cc32f8c65120e385cb7c974d007607cc23e81dc84e3060c23341d5821a4b047d3411b8d96494444388130e2219e43128271120d04260a6961f2c22158c2068c7a8007000c2c185c30ea604240ea8d451cc23504654811b094a0a266078373293a225c44a88091006204c1008d3d0dfa14941448cd88403189444189791676514c5d5411b9a8255fc44a87c71a360cc437289e713c6303c0868373029e2eac1e294530586080408d965b16760e141c38fd91f4e3fcc7e284b705420a943458dc306be14e43ef41d583aa053421d8521197e147c0ae85e9a00a33b2290d57f112649a4b088563081a321228fcc2309d22d341bb94530aca4dc2274ccbf029a0dbc67684710a3e457a21dcd57197610342b1882f11324aec60f41d5829a175c1df8cbf03aa05748269057085214846fc43bf9d5a55fc64f83119126103469941d5829a34c4b0f88310f3220ac40987c7105a200c374849b263a308c274810d077e07546aa843b169a514c3478bc112f20aec18e86230622075c30e443b9a62308c086836f033a0b6e0528cec83ab17a4c1b88d1169a514c5e0410980060754084865f0ea6160c21d86cb24a222048f082db0c2219ec356870b179118463a9861085b71b2c9288881232a221c40987bf1112200c2c182db0dca1c2cb9d8be885b7304436582db28a617e459e98371a7d10ee32f8d430cf610ec62f862d86aa1ab41b695750d421a9cace443b981a1bc438583730da649b45d4889728a617e49f19231094104263a9858302121b2c9288881232a10ecc16870b17fd10ee3659251110247843a985c30b0610ec308cc631156304221dc6cb24a2221c40987c70f7e304421d8b3d28a60b6e5d6835b05760b6a21dcd1d18220434374836f029e2eb41e2811b08763fba084cd191a8660b444992ef2aea509c1aa8ba90212317a0eac0030b0607522b2c6bb0d7e044498c41d58ea6053470a81d50d96494444092a92c22496464341dd826240a20eac14d03aa32f40a681dd04022efc1ad8fbe83bb103432f8377169619fc2fd86a50d461594408821903b917ee92888812552584467542db92f20c743118a8305b5147e1b083770bf65844416882f101222649a38cbf0a3e2d322fdcced190a1b9419c45d79a5a3ab46ab451f88e25022274cd311846126c944961e887732ac2388cda8213197c100810906c20d7475b93e315450c9e65e8c870d960534146d3972c21092607194ae84030f141b5943083ab075463b8355186a10342b1882f111655d4928835d0d9607769f18ab683ab197caba88812552158c2b0840d0d4a) (ReplayFast.packedGroup 6 0xdbc24991d503ae342c2678cc526d233c4a0e91988927075c68581bf06f23122221cd0906ba34240df8c4904361b2c2498726848327d404541d781462c841ba81d719f6053434492e1112649a412041d781462c841ba81bf189254642218d0909a6224c9779427172a075c3944443888619c42c6844900965ec20ebc35d03ad110e64680a316421a2466280a5081211c41a7c4671012501a051c4431a120d3c0518d0b172a509c440919525762fda221c34f037e022c62440a3837e31241be834f0ea234240518bf6869f06fca298c4883af27d454441bf8662381c0eb8a89037e2e541a7822123ce2c821a7c7511a122fdca8c821b0d960d54b3641d784362fdca8c821d0ea2342436591ca837f06fc68487511a16086c1b68cb6837f5464ab18881232a06fc685836d09a506fea8c95631102478444387c72ffa2c841a784d5037e110c54441bf86f65f6c67881bf03ae2aac5fb44d5857a0b3ca8c8cfb02a613546848e55069e4e8c1b28bf689ab33ec3a88d0b069a13d2269c7d31989124e4409195110e204c444880304361b2c3908015135e33145fb84d525160de426784d3092633c42d386df058627a44c391fb1a09135610d86eb2e75134e10d8015099e54e467889e91a09133e10d801517ee086c00a8379135e1bec49187511a12028e051821b0d961c842499383284d124e10d80150146002c18e95392e9a3412061c6612e6102d605a80c308cd0f161e28c9f0eaa04221e2c3c5194211f63a981088063075c14f803088d31b2c37297c888770dcc917944c878b2f5c95d889325de0f14a138b76884b0ddc7a194fb04850f165eb83c518520dcc95d8c7b112e48c4a298aff084a27d453643c597ae4aec44991b1115509f614485e68213042464f827d192e166421d8c2902ba0f1221dc43b193209f4084859903460de464e84692a7242c496e94010d360e343178f2488d332640d18109193e09f464b843b193a159c644837912ea002c3a1898c887709f464b8109193e32843088c9c84fb09f421d4443857a0874ab9443b8212327c5bb835b1932042464f95751116428c21bc83d0ec509f60848c9f04fa29b421b8ca1110a27d461444378212327c21b8bd727ba146c6144437821210ec64f427d8212327c21b8c2917ae09f421dc6cb193910de0848c9f06ba25d421b8987094e16748a64437a8a62bfc1618109193e0d7436f95750cfe0a844408e3f232a520465091fb086d042621d9257193a1d4465086e5231a224c64b9269021110ee64c81a30ea2328433d8c9d2bce322221bcc9d0c4a326a057d3d1265202ba215d4d524ed109e9b089251b95104e26790c0838f0b140e344078d8a135490a403d807a147a1fec38125750f161aa8e6c844f08ac113402f98fe00ba1dfcf2f1cca060c78c43bd888610dc32d439f92624e7430943998296053463143958b7e0a22103c2072d890ce607a893e817f262c05f4327981e35040008c6086131cdc5fa42f386ea0f12175c36d1895071e0e382f085a357fc90a414f8dd6053a14ec67f10410a468218c468517403c81d817502e637e478c96632c76214209bc13725660d0a144c7550005092e2529794841b5c6c01042018002295a0dbd1e10f3d049e9a082910515000e2ec80028183419c92840038ea6000c2c281b7041a398409380030b0a08340db80c10b1e350468085c3181e1c7c3728cd92e7622544098897100648c41b982011a7a1bf41258b3b28a608bc1bb868f022255342a2424b99b202942128aa513ea2eac08880f913e253ec732420d824e05340db80030b1e08344178899257655fc60f420dac2251c466441b7824e000c2c2858f01ba119406e92511102465495d957f1819059e0a68560824f049c001858f01823af46ab85851a8a05342e1858f1a2a1b342c28d4518461bac0b38bc1285e0c7415d8d5910e65d346aa86fd19da04446b687c282cf308c37586cd1a8a125498e945305862d34b2d836f096e33b4b408411261602946b18ebf105e563c184884e824f000c2c78127018216149288889110e48c440187bf036e336c6a18d0302ce350c68190d30dbe1c7ca2982c3167a3044b2d983706de34fc21286fd2b4e26d45539761070e19d4257839f00e21b6a0dbc1b7000507be1aa8fc6836f163c093925111024aa40a69471024e494444092a92c22332a0b3cbad173e3042060c0030b86161498e858f0182059c0db8d011a36350424985350dde55fc6d381ef112906de0a6867b0bae3ab4372870119ed059e06e8465036d03060b381270182340c68e8d4324a2221c3f5881312121ecc8fb83a305e62eb2060c12724a2220495480c083df1fac40982d10cda1e7436f8baa836f494444091952afe60b468c41678bde351469886f71845049e36586d11a2503760a68e1481830534a38961f19f1000e3a98002811b0544276403d86aa0d74531402985d64ba2010c01b004210744b340038b8600f40018029024e59ec2cd80dd095a149cb1d859b01821604b6b83fd011903762cd80c10c4258ec0838931072a1b7c4d18385073217ccabb89f881830c9c06e403d800600a42e181272cf6166c4e5857102aa00f406095bf0a4e077c125937f02261bf449f805d2a16059c26d93d70f7a0dcc2f68be082cf355c6118d55178250bc312831d1eb103062cd89cb0ae20e8c0b3861d0b36))) (q (ReplayFast.packedGroup 6 0x18cc91585a9089615643439214808b1d5402185c9031a010c027804d0026004402885c30b9a021c22f81590aea011404a8869020604043fa9453058636bc4fa82b709c20a5c2f983a8852f013c0098011009a02544348101007e010417883850e810116043881f008600442e1804d00260634022808708be056424786ef009e0144029844b10d21da4b3889f50cee1cd444992ef052e28444dd846b1295117e0278013007e01043f38e272c66146c6d04087891e010c27b84890b5d011624480430b9a170c247818d008a00fc02089a508be1a4c04386ab1149117e2448043134a1734247818d0e06117a247c18d008600fc02086ed00864c3c2cf848f0eaa2742247c18d007e0104021930f0ada1d041b0859f091227542ad865f1d6e1a12244c0430b420634008801302b600fc0208e09008506362e88042810f0114020909d22e5010e02680530086123402781ab008a010404385270e02068c4e2818d1329010e043804f009a004c008803f0082014c24780950912010c42885e7261e27c42c181028087123c029804d091216140c6896f002202540438043002600fc02083890a321ab42748f911cfe3eec6f3815904e6022446f88ad1362276a274c087008a00fc0c98782831b021c0228013002200fc020828709d213ec0868eeb014a06340c990510d5a05641bb88d48b0b014c026848f0912011402080870a4e004c008803f12ea264427484711dde02940c6819311ca415c7ce855786ee0562247c041007e0044009848f02b6214402280870a4e010c2ab858520b63e44828901b1d3213ec0c98f6b070624dc8184585829a052c4ac45578022004c247815b009a013c020803f10a2004c00885c5286247542ee81010126286a247c0450082021c293803f0b0a123c0cf855713224f0423697528aaf161404386a6891f010401f8a9c810f123c04393510e6e013c0298558810f013c0268013002200fc020815b010e2142247c04f007e0104029873110a24c3c39b855711fe123a39bc5d5008200fc3988a9c891f013400880950026123c0f889f08e63013402780868e57064c7c84703821a253a380c0450082429c7d390af0e564c0237bc0a1037d1bb62e186008dd7010c01f80410d623df40c38e848d63010c01f80410d611b6e33d8d5c8d633e4c74e818d1ff51ab6022804122b23f8c27d91628d57011401f84fb030e3ba2353c04500821a8e7fa917109f645f2349c03f00823b120fac12303e91a1e02280410d7e3f9a215d57f0dca10aa22fc04108be3e82342c9e10b3e2732333c035113a1e3230ec66d2f19171601f804107122142233c045007e010446743958cfa4b7a1a9c0ef13ca05621a7c6e52b62527211bc93f046d0c1630e93e2853b1b7c4cf86c683c30d54a549564839f08741a98b0b066506561ae829c818319f4204847108cd01fe34380a5069d016e2e283948017002c5d4805b029a4af444992692cce49645de8b7f245651c45cc405b977e1d4c02d8a3f01822db40f0837916b6042c566836f01822db402d8a3f27ae0b2c8ea800b043608a40f0815b0096068c038909f071e097a02dc19500b61d5c060808b16d9016e11c80c116da002c0f0891d039e1a44be0837d2f3e5bdc03f95f70d76016c18241cf959a002c5d48751177a199c5c541958eaa002c5d48bbd01ba4b6a060c0c1177a1a140058ba9032a2dfc20680c1177a1d445df847b0cf625320cac0c1177a4b4c0058ba902a603045de836d0dda48ac5cc40c186aa0302085c69106f623da060c00b175255d444092a923c2448a005c0c10436068c0058835150a16e2005c793258a2efc95580c100161c84085883725de0a5a085c21b0346012c5cc94a30b6e2e8429884ad0df6270429481490216065c0ca83612fb64b2456640c180161d545de829701822202005c1e100162efc96288810d25002e0e7888100164aaa0e7c1e1039e222c349c00b2b662ef20e7c83d0182086c025935125c5030696292da8017030436e872103c22474005935116fe1994a4c956521322db48f789cb0452055c0aa96e112e6008c0e784610766280c50c860b07ee3352060c72103c2207c3a98b8b16fe0304490867b08e24d2ca4c8ba1305a4b1435183552132225c42b88db16da20248f189db1599130e43a84c311451a2e3eb87d51006204cab8463b82960d3481d43f387e654ba310c49718c515ce2b980be8c3b0ecc11345ed8192150a2f4c7510bd117ae36c85f50116139449f45e99e3e16aa2ebd02b1f92063476645bf80ee300a2d9c82d112e471a2cdcfd9030242522c7c0e10c050efe42880e1077d1636807903b02e605d478c8df901c253ec428456783e214a22a7cca301122a7a2a2d3e7296e1bec0764515a94a1454a024539a4ae075a29ac65f0d960d5445e452d826a148607096690225123e0268053091e0fc20fac1f5060e487a28fc3eb02621daa28dd2f5020513fe07493e689eb569407180771b9a056a276d5c12d1509262b6824889d3227c73f44db8b6644b226ad05d0b9a4152269c67f0c4a3864c1b44cf82a2240c3c786ab0d6620bc29686430c761d62187c30f0e0a13fa0a7c10d029d124e7c18f511f31110e365933a83af075c10d42559ba642cc12a41d7802a06fa001c5c50b7e000a08dc11b167d06fe0eb8d0b0ea2028e0518b21037e31242218a8917ee) (q (ReplayFast.packedGroup 6 0x225234ec3d115e62bd4a07847b1112220470b9195076a1bf4575939b15f21a341ac43d195ea0f6c37283d115e2463444992692ccd0f461e88aed0d0315242cf91750b062ee4b0d813325650f4657a83db0cbe1b2c9278881232a0f44a4e43db8ea62be21c0c38130590f4656986cd12c21a9c578869d0d020ed4312875d10b6221c4798c6f15d22bdc1e883db15dd1a063538af10d3a25841b0868d2b922bbc57586810d571d4457b46a792c212e43a990cd104e2baa1edc3db15d51a763668af315a60d844b0874f0b422bdca9c89c28d271894aae8e288d0f0d349b6468582da4252333c0f9092a05343fd8f1906c258ecb1589308c8b36a42ffcdab01ea0efa23ed00302da3c9a234c10f05c111960ae863a88871b7ca1d81d32492084c12c430990661ff433084310d3a020c14f947a809b013484441d988ee476c6a841bf837e309c0ec8c950ea2324c32f844315fa07845ea41bf83b232543a88c9319221b2c3a981bf061211f41bc8c79066e323c34695c92676085a221c44306123222221c1d9192a32441bd97db0ea61d4463c8217037e110c649430983b232543a881d9192a0c243a981be861331e46488c930d9613dc4cc928283b3076457e8c910612514c850430997aa3244372867b0612309c5ba8373293a224c04592ef284e324a0eccc9103b2324c2ff86230d961194a1d8a6b17aa0dc41ae884688cb07646498b7506ea0d6c23441d98bfe188c648866b0dae11943aa81bf03b226647a78c788bff2f542ff8c27035a32422ffc5ff17aa4a8444b88331c5227d453545ff96ea2f544718c9088cb323c648862519be2f52184cb75057a0d34b0c42718cf61044729847704e25842148c40d08f6352a10bcbf50522085c68185d91a020c240518c4708ca197c2ff8b1f06ca345c543810b0cea0dec0df893d198517fe32f80a303c2311a2ecc751042e340a184c0a30bfe1d442cb829181461d4c2ff42178522028e2ec86df06121d5410b80a30b2a348210bccff042e2c7c1848bf50c8a340c1b8949d112e20cc3aa81bf150e198c150839519850c263228d03042e2c7c5fa837119fe340423290070612224c54392ef28a9191667f85d90dbe0de4a18922327661d4c33345d98bb219140cc8d008c8b2e4c1ad87210bb2340c1bc8217163e2fd41b787530b2e44da184cd01042e2c7c05183091915176610b8b1f06ea1a245c98cff0dca49ac44992ef011634042ec94650c89085ea2986851a060df4117834525861d4c10b468597ea0dcca29837725d24f0c5c9928f0022022c03880771a021f843698a3b108d199e3338cfd0ea2237468086cb19de4e346614667837e237466186670c461e849d2935b022e3402333ccc3037e237467786e90ea2340438495971c49191654380a3191517fe1488d02814719d45fa8645048234040518b930b2e0d6c33385ff1a05199e1bc810b226e0dbc58f40a3a7ba028c68146458eaa19143a98d028c8b34045fa89f517261b4c1ad8373108d028e39985ab014517fe2ff8881232a395a2ffcd01294e33fa051c1bf0b2e2fd41b981a30fd9005600a80a28bcf03a401145d98d9e1b945d845c58ca6193406691c08b8753ec79e45a98b8616162ec85dd0baa09f2199c2bf0665158e043952a86a7154474f401180220d4a182c01106090a76008829c80b7004402d45598022248a13ec01104f9000e0088002844f0044113420d80220832144c0110511008600880208aa7004479d42cd80220b3228dc011131914060088ee089d300447a544e380223a2226dc0111b3d12f600889fc895f004450c431b80220c6a1d7c011075d124e0088d3a891f0044b5e448d8022138a244c0110ee111ae00895a6875700441d541af802206ba233c0111395117e008850088970044469443d802226e21f8c011133d0f7e008899c87b30044a8343a980221cf2178c01113350b76008898e856f00444c441f18022154a0e7c01125c9063600884ae825f00444c14103802225ea04ac01112ed024e0088972810f00444b84069802225aa029c01112cd008e008802280a30044034404f821e0daa026c4db2251011600884e501fa35ba021c3d9082d010636f871b0df61ec4a448596807f16c4b0f8563081a042201ac2bf039d00ae23b8586802717340254011809a014c022848d010e00ac027804d008a06ac0218013002200fc0208035012601443f3930f0aea040c43485ff02010146015874b008500d601580430e96021c114802b0e3e013c02680450356010c0098011007e01043f393cf01ce040c080886904c658cc3a3843c8057013c0268045035600fc020802b012a0fc408183870fcd00ae022804d00a61234029804f009a01440978769010e58cc21180450356010c01a8013002200fc02083f10a121914b4884670fce25a425e96ff031a251c1ef8385020207cc01583930fe64792097c04f009a01140d58013007e0104059809507e2040c23387e712d212f41ef8385031a180c09781f3020207c416782dd0cce0c1c6ea84928207010c2b6930e812b011402680530919021e027804d008a06ac01f8041002600440ac87e700861d2c04380950c06040c14bc5e90ead021e009801102b2013c0268045035600fc02080870fcd0636027804d008a06ac01f80410d621bac0b48f50810f010c3a58045009e014c3ab804b070a) (ReplayFast.packedGroup 6 0x1bec2d280a126a2086c3a8803b04e21bd408887e302e109c60eb83890b4a0de410683870df64d44252821b0ea200ec132871b26d209c43f18a5f053a01c40e9825884e305c40708c0282e30de41b082650e3609c49b48c0301d24dfc3a4817084e3121481d83ed029601520b8c48504ca05249b48c0301d21134a92982b100a05c478d865d0e0a01549a197f8814316940eb84a50ea200ec13286fb303615e4913848926d202841bc83890fc65494601403b8df609c401d8751168631a49f28277a8a6012a01dc03b04e21bec0eb821b094a1b2c13b93e500965d8462d8a1d051a30f213bc21b0d962cd40a6828d162500ee13886fb09ee16949f288e9074e0de4a9c81d704362cfc25c935100762c0a138c6fb04e21d445a193e506f61a440eb84a50ea2052c19886fb0e3616940ae804b182e52241b282c7058a40cc52f8781055a158ca7d84852ff207fc47c427184e2169410d83550cbe1b2c7e387270932302a138c3550cbe052c37d93e504e254e41b08adf04360afc4eb42718df64f9459f821b0cf21bec9f28721002a1b2c31284a50d1622ac56f424582ae0042120c3790a3508de7e983871f7907d6a1f87db304d06d633087132721065e2428aaf00f905fe29b915a82cf161491341098e361b7c2a240a3896a008a050cbb92c0a586a03ec5db051100fe01f807d03321d5404582410142028ca29867b16462a345fd866306e21aa466340a18dee59fca2980a3231a22643cb883d112649a444b883310062024918867b034605341388167277e55842dc82df120a124425185410a7e120420a97610842065c01c8b0d02120284525869317f10286c1b80a082131bf466040a182fe2a2c714885f0c52531203ec19900fa1d54050407d8116514c36f81990b6219ac120807d070a24fc07a8321112a0424372948f2b450426a2981990ea216c4335824100fa0e14190889324d2225c918893f01c20e241c3836128e62a8c59c8ff7043209e42d5809d10c501f6a2985b10cf650c403e81490e6a225c44a889324622074934947105e6042460684a1282211ac68c410990261b7ca4787af2b460c5c19c407d8dc615643c2403fa4561b640cc87190fca022cb2d81b5021201f40fa86e3048a08dc0a4803f105e22648c642378e321b643f2808b03ea0ba4a2982c3048219aca188347070a196411a85eb046e17cc30780fd095d09163a886fe83eb0b0c363851b070a101a03ec1b503320424045945305861f94120866b24561c6427b94890bf21b8c33d8735112e224c44c9231100620cc934883d0f2e0a44186807d03ea29cc1508e290346188c3cd85ea83eb07d453a975d17bd07d631298371c52291a03eca23160a2c1c46c8663034605340b3862500fa1814b7c81970b6e1a942518c3f07c20aa40fa41098eaa086c0da808b28a6090491581990cf604242fc814d048a55fc1888b02848b60843728375048a4f4c2068a70848b0a8437283752346264c13b410983321d5410d86e5036a022ca298241245605342458b2b02122a541ba91a2836b1f9404582e9037a514c120922b0eaa06641ed81b5166a0d642a782190cc609143d191952542302a174d79909ca22a20dac3db0116514c120866b24561b640cc867b0cc606d459c8ff7194e08646b9847b011221643fc87a5085a523412241b587b6198c120922b0116514c0cc86e52afe131c44b8dbd160220cc1ca83db048248ac04581b50fca19ac36c82a109f2188c2f585f7071a0e2c17484cc89f30f6c1508663033209dc1b88be8898f11ec331957f14c21b6c44b8537054220cc59495870bf2189459b43db8116514c1208199098e28a41b883da898f1d541208a9f2456022c1208aa314de2984330847b0a6e164454986250bf22a821edc241149d0d6659a82a1153d042e085835907b61d442638c5709f214dc63944f9828a24bc62144c789f20f6e1ed810b0ea231ca1edc3db0ea20d6423d810b0daa31821edc5a50e860d6423d810b0d221d4462b8c430a6e14ec4e343598ea6042c3a88c6882171d4c085835918a61bec348821b187a1b2c29d8b3286b3042c23d83db06b231521edc6fb243611ec1ed8c4118be102426443db88f60d663af940e82171d4c1ac821b06b211ec33287210346161c01e866f02150d661ac875307b50d6636587530d22108c2048055098e0ed437c835916650f6e1ed8c3c8a77198441983591dee5cc21edd40f111620f421185370b6201542da43a787a21b7c1d38aef15ea0f6c57985370dd214ec57b85bb15f2463444a87eb102619ac530879d0d3916ee355853b87b62bcc57a83a715de14dc35343d1874e2bbc57a83db15e614dc55e81a307a21d8457b43d187a20e9c577853b15e2126c57a83db15e614dc9a7453b87b62bcc1d38aef15ea2af429b86e90096068cc1685bb112a11ec3f58ae9114e4d4457643db874e1d5457b8aef07020f6a1e8c75115f10e9e1d38af907a21aaa1d3caeb0cf62bd41e88af70a762bcc9cd88970d5a2bc4358858b074e3d3a358c3d10fca2bda356c3d115ee2bd4579882705221a76576922b15d114ee1e8875515ed0f4657a869d15da0f44579853b0d4f1b2c9418aea8d3b0f44579865f15ea1b2c34e8af1249e22244408833232a55fc57c8aeb0d96360c19b906f1c491a762528af50d961a745748589300e2be4372957f0dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fda16dc58b0bd25982106d761041a0a72155c4851ee10966118863f25ee0a62129c2db1699081e72f9020838b017c1034103a1c2040c0b98eaf20e209b483d41039e923d041368e6280c708a412c8d69019e08a4b2f810300c60714aee8d692fa601c4067822904a64a3c008845884a73ccc1299330820735a406782292cbe5f4c03883892bee4f3c9eb86bb0d8a0b2c081846100460ec420b96970c161ad212cc3890689094e48d83df0ae259da0e9c5a90ead05965c4837902c9070e0ad807715390596beb93d681af035c2f0415fabee394200ac015043503c62c683bf02ca1a12036c0f129f637947eb806d02ee3c1a036c09501e253ec6f28fd700da05d47d240f1812a070c0e9815f01e21d020e9c1c3071e1d020e1c15f03860fbc0e941c393ea025419f838924163e9402e82530386542a129caad1fad07e60ba81d387123e920afc09502ae3f5c0e9806d2d12057c78341d39f4a02547eb83ef02ea37941f1969504be56ea0e1d5eb26c252fa0d8c0e3078e2542078cfd704723f0c73e80b700da3c1c7f0826f03a6033cbe980f10cea0e347e7812905aa07f415587b70f96482416f81b12d36500442e8755048612ea078c06d1e0e074c7f093cf2e36070c00b80f109b605049e7815d2fa6577412982430ae5074e0af8fd683873f5c170815f82ee3792036cd9d01c609647eb838f1f8639f4036815f1f9d01b61c48fe11cfa09bc4598de51fae08fc05e81fd055601b47f695d71fe901b63da87750f72009473e83ab00da147c7f281d31fe1057e6ce82cf071e3f0c05b885307063ebc7f081f9047609bc15587b702be070a1d5c03912010b7616e9760859b01dc008425f894e1c743f8866d084d07368f988812552448a034c6df1f6619d436f93c700d208ac11380fd059901a633a93c704b6097c0e6808f012201a41d5408190da02021edc4b30741032e2e080ca87af258cc1543d181521fda13dd43104f50ebe367930c874b1c6c2a242af80b60aba07dc12b01f50e7e02d969e873b195c2e243198d860c62102c061040901f62e9807c87271c5431c43598dee4a2a19cc36d06ea0f4218ac31506aa512a18aca4506ba2f3a14ac4ff05290c461b9836516e10b7e49a82de85e74f5c8ea95ed00210bbe1ba836f18410ba635d8ea4852f1014679429586860b2c9f3428d8dbe1c74aab8552850705340a58c5e8413307c1aa8bcc831f3f6481d818f227107ce0898119096203ac4a2416f815235d46b0816f030635f20b7cd61071206446cd40a9a9f602a209dc549177102a6142838902de0a3414280a9203204ec81281f31bee02f4064854301c23e3c01282090036005c03c9549097252d414a828320aa173c82e42838b6211b46bf9543209e178c239905884135a2c142413b871e0a12054c0c9015203242a18df707ae03847c780c90276150c2f290550b6204946bf82091ece0fdc825904f08520e4c27d83a5097213b2054c28301520064082416f82de0a1213cc13f08fd05be1c4828d01c20a5c13c816f031e44da16fd0e5126a3f84183911e852f0a5c6f242a98806082214bc16f1fad0a46064813b2862040400b82cb294202a2146c28d1b3226a40b78dce851b3c5c6fb80f5010605dc6cc406f80de0e7213ccde51bee063c720427180224f0a12cc0c9097d0936067890a8427021cbbc41d389be56920e7c213039d05b67a394fb1c8504460418f04819712149a08445019502860708e230fcd0206050804b010250c428381110296314c5e5810d1fa605bc0b681691bbe3c047118f9a822340cc08894fb1be205d40bb90030bda3c4a088c0a10096020428386df0436075c3f3869b1cf60444711824d0bae485417787070d8a55ac82441118142012c04085071f0a1f9c34d8e7b024a3a3481981d71be200940bb8f131cea03fc18a84e5267a408481f8269047e0f944038ab3202e1f8492040a1814204440e9861328024b7409a83d91d21074e05094fb14fa001ea0092dd026a001c9f341119ed653ec74840a181c224c42a180c91ed5020601d829703ad00ee38d86fb007609943a881d7094a0284088825903a6012cbb09489058a0b1c1978a1d2066297c1388f1302ee05cc8228df108fa58c40404271a066038413890030fce05d4b188df084e30c5471181fe83a700ec13281d70142044412c84a50df61c6ca9c827101c205c40e9852912621aec5b9838f296a23b41334271822200ec13281d70142096413880ad296a01741cf42718df604443a686530ea200ec0eb80a104b21294309838f28024b741a28a1d04e20f6424794ee84e3194c1a28b8914be3e7c745826f203d096625286fb02ba4a3cbb0804b2a7209c4070825884e31294294852f0a960f5212cc6fb094a0574bb0804b2a721c6c12c86bb0a2a282212cc4a50dba2512088c3790221074e07083dd0a5104463a581108103129436f940125ba074c2cc90a50a9a26dc26c933d075e0f2c04041d3891e4324277411180760994050815d0ea204443f18a5f070e074c1c4838505de096407a9631077d04460ae8a1d207502862d281d726a2129437d871b02221d3465786470ca60284a198fad00e25f4cb4a83912af20b8c83240a183ae1b7437d85a5022254e438d81d7014205c44f892dd280218bc3a68647219613649ae4171894a139c07092250acd04460eb838906f2) (q (ReplayFast.packedGroup 6 0x162c1158e351c2638841a88e3d18a20894a4786e71c920ed42a8840f0dfa0b9c10283c91a9d0806397808508f6039404482390b621d44211819900720a7c1c7838b2dbe353c4788e2d1c6a59741a88e49291e1c1c62895b301f105e6042847b01ca022411c85b10ea2108c0cc803902f2080411d858b0456093471a8e2106a20e3c6288d4f11e2523c6c68e48849b02142118196847708ec2428e4a84775304b6f910e840306f4042847b01ca08ec100422ba9725a54a6083c307d9080604280e5011208e42d8842303460804a5c94c1211d08064aa91ab1c0505e60de808508f60394044866904721d4421181990e32359407c823b0cd65e641d1842d0ffe218434c86772f020e640ae8dee81f311ec04486690d3e21643fc87a52ec610c463186432849039607280f902f205ee083952082f3021421180e501f219cc30f847b0cc21d440cc803902f205ec5fe88eb2e3a479c329822b003e2c9c4e784d31a1d05ee37388eb2e3a479c329822b003e273ca914179810a039407c86730dbe11ec3308751033200e428b817902f6000462c83cf2876479c42d862312fe0e9a0bdc6df181250ec8f383cf0c462b9c42d897e82f350ec8f38623164e19fc34140f98ea2066401c8a6701f2080454840f98ea2021424b9257154d0396042847b0b621d440cc8039009603e407284971f462a9a07cc039033202143a8867302f2089484b8085034619cc23d87510ec60d3415e814b107620dc8d88789301655cc0bd863d0c8603e41848b26844b537423d85b118a22dc4a4780f9034616f436b84c5107105e63398751010a0664ad9839902ba188423d85b10846125c5d681a3069a40048d59034820f1c5c45c82c707160c14ab440e58b62299c5488a430f4e523c07c81a3029605ec2de8789106d02f6b158106810b1d440cc80852b121d5433580e5089205e41c580bd0e2e55a41638304817b02145f180bd0cd656cc655815114f208741a8883f0fb220bc6a88c8682f3021433580e52b6611240cc88b902f2067c1a54179810a19ac05e95b319560544659819914f20d440ae81a320010396042804b01ca3e8c65540e5810a02f45c181990ab61192042d22b0eaa02f404280e50ab6066401c87e508be012c0ae8817000218ec5ce408581ca06640428a9102a20d4410e8bfd107e1f644178d5117e5021601c835903320212072c671033203942c987550892012c9a8815d0c762eb2072c0e523ea417a072d1f50bb102f60cc8c35017a47d463140bd83321d546358039245631444138c44810b209c5f9403980720aac00580850c661d5410d81a30ea203940cc94530cf6351c05e40e5ae36052410d80e518ea32f423d8763106e1e240bc8ab7122e5c720bcc3512315039633d821b034605e4618836d017b11e4a6640398556002c04286330eaa086c0d187510072052c05e8389044902f601c814b0ea21d5410d80850556002c31981a3017a08941b0824d0332514c30396ff0cf64d1ca6680e5112e11ec34b883314ea38a4583424d98ea21c46184225a86231d461881798cf611ec17594cc817b0a7c1c3943118ea30c433d8a0680731d443aa821b010a0b6c155800b0c66068c38c824d05160a0c397856b00720e1ca18900312920ab413f96df0b1e1f9a01cc2ab0016021431987550ea20b6c12682830e5e086c0d1900105161b7c38c8ffd00720e1436494310fce400ca7d894905d637a4b5f823f156d00e612687550436068c7fe82ab00160214319875105b640047ff839106c200e4b7f80bd127d00e612682ab00160e441b087550436068c7fe8fff03fa1d44042863305b60a0c397833504720f9c07a963b1ef600e409183290f9e08940fe81a3010653ec0bc8e830f0e1e4405b919510824d1c2db85b91426147a1f3c6031e160dfca7d812904ca3a0c05b8636866b0d847ff9001043602f430194c108f2402205ed63b07863dec6f48123047e02f453a8ab70d1211eca664283aa423b2a126c7510eaa021416d82ab001618cc1c78389071a50c419a87e525ba121c43f8479206a408c816904120a604c44a48265017a37cca7d824d04d102f605e823f0c6d0216155800b0eaa1d4401f828302ba105c04284fd084e40ec2c6838f07124b74a00887f071a409c823905b206225240fe813104ca0ca43e6842920ae110422389a1209a37e403d83e7117d10a610d8477090218dc1a88c40884f1d5462e4421a092410434b9020810b1d5404284178ea21d5401f815d050648ac2f48335843616341c492dd090e411c82b847b197a0db461842ab8eaa086c3a882cf00960aac01f828302ba105c81d834d18ea125c210922b18610aae167808b0eaa0b3c025821b0556068c19a97b11f4630c4b148c4d08f603e47b891ab1e5d0cd63aa875105560524167804b069a0af419a8fa32c5250f47b242ab8eaa0b3c025875105b63744167804b043618ec6268c3118ea03e423d8b1518aa434415544178eaa0b3c025803f02ba18ec20b442182ba0a0c005903b069a31343338c5e882f00fc62f44159d02329a1a5cc35190e32ac0ec8cb2865b0cdc57042739cbe40541398e868633193c1a542d186320b42195cf07030e398a028c32d06560142203cfa91d7e09ac7644403846a008a1d0c3b307410fbe096817302ee38321f2c5491b190f7e0a6858c87bb12944a243bf81c2) (ReplayFast.packedGroup 6 0x27c2e685c90b4613dc2d88cb901c602e46d7815b00d606848568fa507d6049401b86df0a3a494c5888b191636029c30885470eed00de019859f1972174400181a502de1d04b6d81a11c1600942e490ad1f4a04942e68daf017200dc27b85b12c52481c25c9087070e40a40fe84dc8343061c556409f80661744001859f034a027c0b7ceaf01de05bcb6d817302ea398c65c8db682df038412840ef9d5e180474b80e12119027e0198003034a17442d1859f014a027c0a4814b029a180466d8cd9187652041b3889316822e1a04fc033000606942e8859f013e03bc07086010e820574b28962919720cf4b6d8387096e13741369071030e3ee2077c033000606942e8859f1b420574b28827f0e820cfc434807102b603bc08181e5219e1d6a04fc033000617442e484b9013e05bc806961b0066167cb28815d0ba2000c2e690a9025606940708cb90e825b6c39f8387067a137426b826d0dfa07b4838416f8066000c0d285d10b92167c0c3961b01c218043a08cb92db607e46f2412b92c605ba04fc033013e02942e685d10b92000c2cf84f70b6204ac0d0818704f2120c26a8fed0507038413fce2f10d109e601980030ba2172482c80571fe104ae85490ad090604ac0928f2d01c23e92139d4fb26d20a12133c0a90c0109467178b44849b00cc52a826714ae197c12c8a5104a22934004824d149d09460198a5504ce295c524932d11264bbc128426784b21d4c5284261a98e529c529425f8b12097a12cca4908ee1d7c0198a5504a3197c92786cb14a509369398a4880ff102403f423b86063f5a019c755006508ce3488258846315bc244422d802e196c1eb8231045a014a115d81b06a5089611393c8840f08cc2018348840b09cc10342018096068c84a41f5999e330461c800117cd077640987bf12f25b3c1d74017803a005c0878052835b32e407180710d7a098442194bf00ba12341f141a786aa533a0d2d369015106660a693632c3d065e7e2805b1f8504ee064877916f90026004864b0b5248d2004d5a9027600242cf84ad0b52178c17d8f2b0a4e2ee4b5d41678ea61d5465f413b8b5200242cf9677032e04ec0b38d8d153a53ec1e041978b3e12b417d8527101609f20b3c59f02cd00262d4859f2b5256b427f952500124aca077c0ef01d20e3c1c3937102f746f43a0417994361744128416982160e9a083c6df2fcd03e6209917481cb37f476a40b584ce0b7c56b409b8a323dac3958e98811b1a4430a408ba20e3b240c5907c811309e422a4085ace259442494057a582038407492b300ae21a2040c93310a101f6013811f2c2d00fe03e963480731d5c019c081007e02143998039011626fc0d1808d293a226441e80332a3a06fa019c03f010a1ccc0408039011626fc0d180330096026c0448fa302b9022604289d30112105204dc085011a3e8c20a815d029a411a046c37306da2f0a045d22b0066012cbd88039010a00fc48c81a30066012c0ae867b16d6022c10b814d208e02261c4929a810300fc01980850e660204044808d21ae0db4ac285390fb2302c4179262811b02141b6803901365272044c03f01022f2c0448033009600e40428fa3020e2f22040c03f006602143998039035a02d45b4831d0a722874046815d010240c41c1858c816b021495d809b913220f494e408b86e60db45e340898072021401f80b5123100fe045803380720214044803f0dbe5684a29867b0136039418681bf293a523c36688950e1a0d3c3f583170c4624fc07a803307464d6a072c089007e14e405ac08501ca00e204dd257007d02260428039013648ac05a81ad01f205a40bc8a470112495c20a4179807202140d6922b0ce610d45ec8151099e07d41b096bf15a905a601c8085035a041c0bd92570a7a293a083ca0d2afd03e605a809b245614e40428733007226fc0d686e51816103408340b5813648ac04280f9016a30b462d840d00aa30f42d980850cf6352a083c733143a21b49e940f9a4ae026a05ac085013648ac07c84b900721b9433d957f112e224c44c8a0d101249a441e8055090a065c61290630b721504b0880b508c6067c0a481690fca0fb4478810709ca5b7c52c913d21f20a9c46440f980720214615847b01f2225cabf40f9810a19ec39980391a9610240ee409b8072021437b86e5013618cc07c948f02f2065e02a8e2a82f300e404281ad0c6603e4a4786f70072021436f82cf0cf61434215957f2bce24a449686290c4e22540d381a50cd60c9438740f9837e1bdc072c47b2afe10dc44c409b8072021404d85d92afe224c9348be5029a584204dc039010a1bdca47809b0d9a1b941c98495063e0ae49de8317242a203cba1409b9e9e53b2044c3510c6a55fa042c7550332021429c815d0ea20e6404d80890b19026e042875103321d54046c08d06b10226042875103321d541ac8089011b14e40ae85e88113066404287510eaa0d647d1815d0eaa02143a8819907120202042c7e5010a108c0cb872d0e5e021423d80e502f208e42d887510846066438c8201040a165404494b901365a5404c978100c2017c1f6801909ca023485d80f90c465162046c67704720a84115808d044a2cf2115ce3d044b1a3cb514089810a11ec07280890ea2066471a83510c410816100872d0e5e05e4042847b01ca022433482390b621d4421181990072))) (q (ReplayFast.packedGroup 6 0x12fe13e95e300ff47ac54e4029885a0f1433287531a5e19ec238862d00fe31540148b2e8927141c24985550b924cc4af18a9d096a12fa249c5c926a111be10d87531a5e10b432f82ad165e19fc3168c55070e4f3a204d453085a0d6c0054371a5de49a4216947f0abe33d468c885529320f12053c0a71a5d0c9ea6489f515310c06216835512be5324a4c8cf5153246e41e24261864e085a12ccabb2d8e21a2024d3811b2e4dfa018c7530e860de40189401071e098435f833727860d0caf28405071a0c02018c37904c21afc19b8259009200c437c893127860d04260837118060d745288aa91f6e28aa1b8c6bf06cf4f0c9b442618df65072024c2590df61be401886bf06f2103c20493c30682507402483a284b309641b884e684b30d9c2498259006214dc29983cf17f60d74130888111164aa441e84ed181a1d8c237874326a113b629b89ef17d9139e35f979f0df61d0c3a29163068650747f98189032642bcaf28ef289271afc19b43718df60512185c30b22c90d9e3a183790d7e0cdc01886fb27860d0ca0e81d5071e0e34a0084052bca0c020eac1a303a901262608fb680631bec35f803100921d4c54a833786f24f5a17ecb2f014a333a0e8c4df26d20d22024c6bf2f3e00c437c86fb0ea6300410d8d1f05fa2caa018c0310df21bec35f837927ae01241268a99152e3614bcf8a26809300c437c86fb0d6e53241ae88890f5220cc19b8371165a256c0e880491c510cde1b380312992222441986fb06e2189419b8e29161d0dc635f979e86cf00c4a64888910061ea41ae86f90df61afc35b8c051a4e0d9cbcf8b2e86cf256c44181d1009301241e24329910e0c74be840318df61afc216837927ae0bac1b883290d9e124c37c86fb06ce118c21686e30c4a19e433196fb2d3a5664018845486e31bec35f837927ae0bac37c836708c610b4a2982fd08a9045e08b8bc2861b0b1c73b4117822e30d418683712576224c6e4830d11264bbca138b6106ba479c52c41dd8dba07721b8cc31022e30d41d3837126d60c3208bc4e7184a30c427683c50a6e045c18644ed98621d4c18686cb09da30ac616933b184913b6618830d0d964944445883d001230b402a876289cf1d4c6164089811209f226fc22f27a10c06afb81e5060244e48838fab1c8608fc126430189ba137c7ec8fc51f763f4411f83010499137e0c98ec91da63b6c11f8303049913766f381931b7113660ae836b01c624fa26bc0e10e81135621195d90515074e2cd903a81471c74051829c806700cc0e944cf8066391203ac03300e908260198208862b00cc18a44cd80661902020c0330081131e0198cac807b00cc01e432780660c9a262c03320cd12ee0199076896f00cc2f744b3806614aa251c03309750abe01982ae894300cc77d4499806631da24ac033146508f6019823c84eb00cc13a44938066378a248c0330af5123e0198d8a891b00cc547448b8066297a244c0332ff1121e0198a3c873f00cc1cf448380661f8a240c03312a511fe0198c7088fb00cc4e044738066282a235c033141d11a60198bce88cb00cc60744638066301a22fc033168d11660198ace88ab00cc59844498066310a223c03319a110de0198ab4886b00cc65d4431806633a2216c0331a5910ae0198c72885300cc69b44278066315a211c0330b2d105e0198d40882b00cc630441380663452207c033182d10360198bb2881300cc6a4440380662b92200c03317dd0fb60198c2287d300cc63443e78066348a1e7c033183d0f0e0198b48876b00cc6ab43af806633821d1c03316850e660198ce6872700cc58c436d80662d321b3c0331a510d660198cec86a700cc55c434f806633621a5c03316b90cd60198bc0865300cc5d1432580662eaa18fc0330b390c5e0198c84862300cc5c0430d806630ca184c03314ed0c160198a2e85f700cc55242eb80662a6a16fc03315010b6e0198a64857300cc55842ab806633da153c03319910a2e019859885070b2c011427f9b4211a443442799faa44cc0c98ed684a71c7408781590ada16fa128cea70ada186a0fcc03325d23cfc51941ed8c2653ec2c78930834b32c4aa0839082df1004411412b8066424a092d36912610056019812b001613cc09281d7002a523c0198b6f25062d8a095c03300160054092948f03ae13cc0008b5d25062d42092c00b02561d4c09240158066002c095812502de1d4c00a416f80662d4c5b28365001604ac092816f0df60afc5cd81a527ca14d456141a580662e6c005812b024a05bc27985a507d24cec5c2416f80162d4c0958125172204343a981d70aa23de40258ff32bfe4b047b9412b801604ac3918b52825700cc005812b16de2d3c39984f306226152095c7330066002c092836d20161b94936889325de257a092d09716e102e63928881232a60b4053d2bb180900de2d4905c800700cc01b8003015200cc01b85d10006027a01bc0330b3e174400182830066167c0ae80370ba2000c1bb874129f652bc0718868806f00cc2e88003034a00dc04fc60100d703846d040378066167c00185d1050600cc2cf8149000617440d2816f013e168c3a096db06c200dc434807100d6029c05c835b15a241e456340b98066094c59d888f0fa5029e0198b1906b62b02035c3850a0100de019859f02ba174400181a50e820cf4b6d816f0256) (q (ReplayFast.packedGroup 6 0x1e624580538346088a022d4fb172e2e240e3952b0c5619d41ce8079008a014c2114127a9f6119c161842305160d1c272864d024e0f2a0acc219046e4d5c03b80e302b20e4490384df244508de9b4807701c6155a110c21929f60a14268807701c600441b38158843317b427a85dd015107c6a7d807710d216a40f889f0840701dc071824902b24b0c9b441fb8a02171c10641f1809615b428041e186e60dbc51841b7a6d207b2091cff1264e3fca08fc7e7264e1d02062c24503e102ee78481771fb102e6091811f1ead02ce08b83550965015e5c480b8806b02ec8f580b2805300d40018029018a16a402b888125521cec6a18029184202540868131a58201b202bc3b5284e532400589f5156d00d609880350b5201ac3228057153a53ec8de84e0826304c46a180c5076a514c262814d0bf504c606285a918420024014810d27d6119a062c3b518ea0d54aba81b7110100d62d485e30bca00d41da8c7506aa285c5098389071e0e3489b90fd223245148a480c502620fac1b2932e806b17442d483b507120e3c1c68063156e00d41ae92e9226e446427f823b184106f632c8940834f00c43a6943100950676253976100964d4209ecd8f1ea204f20cdc13505a10656146966104622eda0bec3fb1a19044693492ef203a4caa060c265300a04549b494b5119902e61138ce280d702e4035816502fa00e4060800b05760d6ca138887110200cc3e38793032a4532060c0c113ea04420bec165017201ac0608111076a1bc40cd96ff029205f410d81a30b9610c20bec1110182066cb7f8149059e01ac05c836f02ca0ed439c88990f2e225440e87c70de211ac23982a5054619fc14f817d034e000c0ca80290d6604343bf850503f606741f0826d15f60c4a0d3cd692c6200cc0cb419b80d602e41b78165076a1ce444c8797112a1f1c0608111053e002c15d803902fa06546b496310b52065e0788057153906561b7800300b600a408691a504da06740cd814907a105f62e8806282cb02e4035836f0222030414f875327ba0de410d804b00c61572035c1110172030414f83cf00d61d4c9ee83790436012c00581a300c60d6c0ca406b879e01ac61080dd181a05944fa800a82cb0d6c36980392f9200243c24111817204444a4837f02ca05f41e7849f184105f60a582210cfe0cec43e9265101a0ed20b2c42b18ea2f3439c88b101ba224c6268c5f25de509c005816504361a042c180290a0e4b320b2c5b1007104460b2817d0ea6086c0d180b90182065c0884165817205f43a9821b02ca002a0cbc65f0a0505f62158753079e02e410d8795086105960d1865f06b65ff40158c4081730f0c060829f032e02e43a993dd06f2086c025800b23aa05940d1942706b605240be419795c60f0c1d383551616076a0cac29f211609bc1358ea320d658c492041118cbe310423b85b9107620ccb9695048183030401c80c1043600d40ca8a8d086e065c1bc80310a36002c0889426832f00d421b865f145a298c0f0824c81831d4c01a8ab7006a06545468a2d086e03741ba8ff714fe1f4c0528897113220243cb80c114ea4bd4ad481490052496c1264195806a10dc32f94db110246540ca821b0ea62adc95d824c832b10dc32f94db0223222c41e912b14fd01ae6a382ef169500d601a806b02220a840ca81a704320a841ae83cf032e0ed20d3c38721fd065601a811105de01ac0ca913904320a841ae83cf032f10ec2184195806a044417783b506ba00cc89b4111806a02e65a583c307fa2b8a04ed0f3022246fc718406b806a01ac001803880d700d401480b9054202741da8c2106ba0dbc0868039046e16a42e892c100d5027601a80290172086411c83211a8e225c3d4923125e606541c78bbb0232027401c85a9070e1d020cac2a1005200e42d485d109c2020c123835d06ae0f3c005810d0a0e065a05ccb4b07020f0a01ac035066202e43a9821b0cc608e40d386f906a2065413a41a7806a02e43a9821b0cc60d440d3819583c228e40ca41a7806a0cc405c82190542198c11c83cf04ea0d8c5d78332806b02e401a875304360bf410c82a10cc610c462088e7006222243d49443037a069ca18851b04050bf61508663072a215c3d6885925de239c44d83ce834f002c10d81a705fa012ca9c41a784320a843318395014a216442b92ef0f5a46d40d392f285fb198c2188bed19ca0d7439492a32965069e1b783ce81730f0c3a9821b06ba068c0158b16806b0d841bc83870ea60e2410d80350542069c215835d0171069e15083510173068c83a40698dbe145201ac3c315c600d41d3402980d2086c216865f0052333c33e81a71a5e03743168d1918aa02e435086d10d5e5cec67a9453112e207c17e880901820f12014c069043610b41ad835d001600a454c41a793e601a621681a3199e01a462a80a786aa00ae32f802a80d3069c59785b1014e0df403440a7814e224c2048370834f069c445883d2256333a0d3c42d034e31541b48301085e002a0d3c42d034e509c00541a7864e10b2044c03118d901a6018946f2852012a014c029033e10b466787531a5e01a45979453110a3152034c42d034e3154b7f81490f0a172a014c0690052333a034c5a90ea601a468c85070b5e0f7c54e8f1129f647ac0444069892616c42378507085a01a467a86d1097e1684697870b1809) (ReplayFast.packedGroup 6 0x54b40a2874d0ca21c7cc1c92c100ce055c0aa80e501da1b7425386c7059203141d984ae81db0c7c185808a81cb0514018819d03ae2c74045808f050e0e4a033d2c10e3e219404580670d460a2c2118fb107763a54271845c812700c41bc937b009f0de43a980310096013ca18404386f21d4c04994310096010a049c03106f21d4c0328011009e1d34a9c80890116024c1d1803b0436046c59540938126002c1e18b1706b6068c0154093811e117c22c81a30c4a0c7485a838d2261023e3659251110e204c0478ac11f9a1fa2047c6cb24a2357c445408b95be100c56b832d15c5013e38f804b0dbe0b74027406788aa2b1459686af06524942032d2c30ea609da016c2c9050500460088379071e1d4c13280310e3e00b41659787068646f40748e9508461d02016c011071600b41c783790ea60994045806513da040419b86bb00ce02140068631028a023c1dc82e8811f075c2118e9e80cf0cdc35d866f06f24754114806700ca57dc38f815701260bcc909812f075a1a34b4b8d8101d9022e0088379071600b404795f70ea6022c0ab80930046039419b84610d761a343a38cd509a20ecc1d8831e81cb0de400895f701260e2c132802d0ea600c438f8bbb041604441a086bb025e191c072412f8cb617f42fb868d0996073a088c65301cb012c3a6408fabee47541a1834504f6082c35d8f1481170de400895f704ca0e2c016838f00624a3ca8491bd06821aec042874d2a720f5432396a3242e077c2fb8145283a082c0978147307e139454e40858ea6012a016c37900620224a1882dd09b1004600883790ea600b43a381a7071a1d4c0be402d8ea60044a00808506f257dc045826500621d3402194b503ce058c20280e5005a05dc6d6408586f20cdc8ea806305961d1c04297d31ad1012623b811125b100461bc8011011e00c43a6865300920e42092c65f0331023e008871f07221b2435d8136805f00bc0c4818b04d639aa008c08b024a1f9c150808f002209341b78f46802354e419b800d0021023e3f387530e820e7c047804a824b1d4c13281250e8e4da40d3408b84ca022c0b0874b034a22849b481b2834b1d2c3a98265071a0694064884c834b19540bec163127e012a0b1cd9d011e56920b0c75304ca058496e940106f20224afb8063296a592c0f2911101ca121c23b823c82c3022c132843f26d2218a045c26502c605f41bc8161011505f63a98031043e5d84025416386f20a520b0c1d1015a1aec02e81f2827312a41d0413384220712016c3b7005900a63a9802881ef1c6c11940178e3a005a079c4ab061902361be808c81db10741ed40d98b4a0a0204bc14d289d023e0188240809b03dc0e583bb0cda1b7474782130c920b1c25580ed01e5006e9aa8077053a24aa00cd0951db6062c89c400d8df61d3432986472a721d4c38d800d0032006c12583f305f2013401d92230682159474f404d83da1c6c37d874d0c8e194c00d84a5089a14a200dc4a5012e15341c8825b05c626f200cc1ed001a1bec3a686532a721d4c00d81a52832006491183412d4a1aec1c888b52a8d00663a9801b27be0ffc0eb804d045607b400686fb003201c4a9c816310f203a46ff404d803607b400686fb003254e4026844d2e3637fa026c75303da003400d93df14f654e40d286fb0e9a194c0f58340803707b400686fb003201c43a686530a5203a417095f724460124026839080331b1425884ad27ae0582006c00d0d8a4f5c256815d03d90036a9c86fb0e9a2e24006808f0036006409982b50ca2191c3a980d91bf614bc09c812f02fa1d4cb1d831f10d103663a981d70df61d34a9c979501b2480c17c845d063d04ce15986fb0e36129404b979505f20f541fb8a030dbe522417390ca812f15342a5812e811f54e40f686fb0e9a1a445c4838b056a4e1400686510c8e110c0e4818d009a06940478139027e153449385f50d764f5c0938014811f063415982b5025e025c98a85e70a5d01360c682b507161bec3a6864703da54e43a985292f2a03a490182f900460f3490b812f19aa4d7409986bb03ae4f5c30d804d002a0b5430b404380624dea008c6c5279e41946b483912a16023c12b80430021057e0af96c881b30e3c74f852501b2480a0d5c3b309d506567678fcb030e420a093c1271805056648882150a260b5c48681871d69049ea9e82d5025902be1429629093901e63a9803a80af01e409a81ab01920e2402b91651dea064482e407987123da402bc42308ce11fc35c86c10d7a555c18f8419002e00841c78057019e01e485e8495071a065202bc4cf0846119c23f86b90d821af4aab878b063e106400b80210d8a4b741c79739242a015ca9880af00f3089c315405788fe1b1435c86c10d7a555cb9c9215099e1e2c211831f083201e4233801700424b741c7805708a208941e980af0486096c867818f0942128c2038f9c80af1064010838f00ae119c057407988ce1b0435e86b90f161064362838f019253ec336973900f248545c480af892a063a03cc6bd0d821ae432d91c105e208b2022d4fb03a6011430140538b52011407085ed03a50116070821902b224c41c38221043253ec0ac85a900f2014c093804480a7014c2434079a9f62e5c5c484c72a5619d4057404584420864a7d81590b5201142638b9700f1011610c94fb02b20e1411085a9008a)))) (q (q (ReplayFast.packedGroup 6 0x1f74086835f1d6e2e9204ccf6f02e642a204bc06b0d2e06543839172812355bc2d7406d93ea08a4a5f86dd010a27d4905805d01c608a4a5f85c900b601b46b4807109d2542a036c003010a17444fa80910b9208a4a5f805b09d6482c02e80830b9a4b04b2d8d692cbe17cc0369713189e32940c38d94812308a40d68d68810b000c02d8229068e35ac2e882668107016ca7d80831c4e4752041c42526d101f60e481ae80f7265c5af836f15a101d60388229049e0f1c005971b0979011e0a28011008e041c0054047828a0044023850f0e960574641404780221c6c005815d00d223d201fd4fb078e1f9a006c8cb008d002e0058389001900de8b28ef503263fd2006c00b007e002c1c7803712c6003424a807b00ea170caf2407b806e5c6c728815d12c603a42268227089602f203ac00d0942003424a823900160e3c01b8d9d071a01ec03a895d22423db47728fe3220e07f405b80a522ca01f48db847522bd01d603d800d092a08e4005838d071e00dc6ce802f1f8a3f4473f8f09017604a40fe826f016e009c26e96171fea46dc23a8fee805f064c05c8e651d923b4c0bb82d501be0c0c77a84dd241216a4aee80cf14f61f240a18ee70ef603ec779400d801600dc3bc800d002744e47ec81931db5003601b84ff0017002c01b80850026125403a87530906068c00682ad237a128c49d84a0801b00dc0058085002601d43a98483034654e424a800d0722481c45b907d0106128c0af8e5b005e05dc0b6402f84d600bca7d8772810701d401b800b010a004c24a89630b861e0203ac03700160214009849502ba02441c89207010600cc2bc90810c96194447b8074812300dc00580850026126424a82ad237a0242042c00b010a025c01b815d0ada026424e9081055a0ce405f4099801600dc0ae856d01c6116c26b4097806e05742b6800b0722481c81c844d29f6047a048c4a111ae128a023d5d31f31004e00c845b29f6038c4f8400b806e05744b18387001615b42bb801300e60bb405e803701c6116cb0284952db500566ee81871b61004e01b815d001615dc2b683871ca2258c17083c7089a53ec00a8013008e10e41078004802700dc170896329f6113403883c702ba15dc2b68013000a17cc2f8826304fe18242654015806e53ec2268071078e057400585770ada0e1404884952d8e02640ac92d100290246005874b070a0e1c1b0916f0122002c3a5803705c2258ca7d844d078e05742bb856d070e001477c952b06fd00165f58005194a024e0b9832a800b00145ee869713fd02468b7803729f611341e3815d0aee15b402585cd0b92051cb6d8623006e258ca7d83c7093212849a388971066030c04986750122114ca958f670206128a005c037012e0f1c22694fb180604b40b98385153a049c2d491b7001604ac8554097815a025c01b40ad870e02b44f8400b8016103205ecb8919c502b601b96051806125433781b0813f3c0c959409788b60e1407181f0810705744b186b90d7a15c413f408190523a4a033cf7501dd00de040803700ce58140e9813d29f6020c1424067810200dc6d085a904020204033814b00961632041c5a9009502061c4803f006e40ec89c818f0322581476d94fb217900fe2e8804a806f00dc01f80810b1a012c01b803f010216343a980538b56000c2d74037894200dc2418053012e4bd404986610e3a4a7441d87fd10124764a09808303f2128a04bc0370096015a029c0370906025c040819f092e024c02984991ca61282029d2dd2802012c02b83892a7218bcac09060806f06a41c784950ba200dc04f8f3300a5027e5cb8052806f020401b4097812e2064192409786b60d3420a408182960534266835b16cd014e2d4857c807f014c04280530e3a126433d803f050a016c24181a3010204aca66408183f201d201fc05329f600fc02d809e807f00fc24c867b0906068c040812b0322533201fd4fb00a600fc241805b01dd00fea7d81a302563aac01f80ee8127045c1aa834d0621020602981a30b6216b409584ad201200fc77e857e80cf002c1f4405380ce1c74b3080f129f6014c3014067817a019c248847d01020226a7d860280cf02f4015c5a91b41002e015806700162e9c36982bd0cbe540c1b28c0a8017012c0eb935103ae086c005804b00ce022401d84830e22024ca9c8727110e22048f081db16b2300460982bd1a49024e1b0837b01262dec56486652741024e0a582bd0d0e540c3ea865d0cca07745ed4067811200ec0158c5b16d2314c369804b03ae4d4408b934b0216221c3e38066811302243698093057a21b4c2e409398d6499c95d8bca81132da44428bb480cf0e9c5e5832f029e086a015c02b0906019c01d814d0cbe55d444092a90e76158462986a503dd00ae2ad815d029a00ac1ad80888057024c0d1814d011e00ac5b1409380164cec2504067829a019c04b966725aa20bc95d888b284e2d3a047c1cd2ae90226025903a80cf1264025855b02ba053481d406585420d441d3404f82d20e9c902811680171b2c369800a808707841264031807200463a9803106f2013c02195390e9a19dc044862300ca004406280670076022c047839308b2068c23b876512f1019e008875300ca010c311804f011200c41bc874d0cee03140499539099657340568066818b01ac00583c30da653ca033c0312a72) (q (ReplayFast.packedGroup 6 0xa3c029940100ea137401780ba813301b407089f080b7016c008807d80fa026a048d4b500720264139405b8022016c004803880b7514c1b0804b00b633340ab81550b9a02449ab94fb2d164d5402e920b0fa210cc2e4869703ee132c30e9553063600a2048c36128a6012c2e8805b199a167c1b0809081370db41b783ec812b04c404a409980b6002204bc3491ad61f9a049c133051d0246960874081030cfc176401f8b9a007c02d80030102057400880528103020430e808f878e003c1f1408190aa56ea00fc05b000621a4a7d80710ea617342e48385003e039c170833d067e003c1bb83e325825c4c04b8beb099619b40d793fb012217cc30681ba803f0e144348071003e136c005815500a501d60098009295d01ce24e920b050900fe06d87e72d2a27d401f40298012188c2cf85a1005206fc0398d131996104c7f4927b018501ce0df867b011e46bc39a8897112620cc97780c31fd2331a014c62300e6197c368924f110e220440991950012167c014982d1aa500a6004859f0b4200a48fb83c5036a334a039c0090b9a016c2cf85a100e6059c1ac8471096e45ca039c00900b6188c040859f013201d404d935500e603d426b8361268e225c44a88330fd6024c42483c50186111a04dc05d2a1e21a203ad695001e002c03a88ea8133099caff8da0812710d40618430811f06fc15582a7207a030a040c5d100130024003815702aa02042d4808f2cee00b2040c3890101002600480810016001c7288b250126569404085a9071a485436282c70879024e00586df0b0603e2047c5a907520d02040c0090102001c047936900ee16a4003967704e1023ea7d845b01c6020e2d48868810316a454e92c1000d01f61ba8373080501e65e98bda803b057400e406980220574003806900f21d4c2d3404580fa004438d808f0df61d4c25283af02a6020404186df29120b140ae84010346001c1b28d712c4601141d2838d071e3e047c2902b08420c1caef90168103023c0a980930132142c37d946b00fa1b741ee81b90d1a18642a682a90a1e1d4c1d780112c4605740d18401273202041b28d708133024c024807d02a61d4c1d780110732189424b83172c460e6c0ae904906ca1002049c01100ad023e03e804908021d4c1d7844704ba0c5c04191b905be0d4410e81512c424ad441f408d82a6126c37482bf11f604341b293b10f8a206c1874085854e0004200407d8ea601f4024808500d2075a042c1d7010a1f0415340858cbe1b2c0f7407d80220984024821700022fa402482170d9a1d4ca47928303ad0126046807d0022057400385a3043601240428cd70346029a024c65f18be31040d18048811b00443a9815d0b4e001a044c05b000d02160a98355011d01f621884170ea6086c034c4770822132202bc15d000d0136843804d1da24da408a902f03023f3a026c183030e40bc9608fce804708340054021aca62152003c0210046001c04d85a90151008e00e802100460a540054023803a0e34296402187120076003801d0512191200ec01d000e17542ff401d8f56038400385a911e9001e010806908460a2c003807d003a002c011804d01c21b7c9bb84a52149001e00380850bfe1af403e801d00161b7c003802301c2008402b40858046001c070808880fb007400586df0046013428a4069800e191200ec0070046038401092e900d200742118da080d3001c011811501e1007600e82b7000e008c02680e100421aec28a83bf00af1354301401da5d2001cb4080f0800f008c00383890529001e011804d00ae04d4003940125ba002c03483d9071e038408c8113003a03acaed81e900fa0a4c2b98e9080fb0e0c29640698dbe07ca026c71f00420c8c50e8d76808b1b7c99e80d701fe13c403e84ee804701a4022800b00460084026933d01ae03fc0a09215259e0ba403ec441051501360348023008a002c0108389071a026c06485ed29f657c490a86bf259e0134145406980d20c8c0228021143a1632022c71f00d201141c480231262026c06485ed2be23cdc86194d7040d011638f806900224ba41c481ed013601f442640238042015c21188f48043008c0108bb700ae214438e80448043008438e802300d301144284023811a119c283800a804301a4042841f00421c74a00838f00ae4b74b4584672cc2002c118880107e2024c44881092bb6148c0708023003a07a40de857306fe3e747218f6d1bda05ac1024093883e5a2ca5b8389013501a620f8069011a0a6c34d80aa811b024c37a803880d31c7423380690015021699280848047008420f802301c24dfc046809388ce002a046c41f07e2072c17a40858832245499e861310a20e1423385210015020e008800a8103032406a83192c16017402f87530d22023449c80f70df60a640f18659031a0e5ca75800b02720a7203ec0c900ba04642d6809a80db02047a3403389fe365c9f3400f93ea00cc025800300b6003c2128387056a0e3c426941d0e8100ce0078011084a0e1c1c781b700662852007c03113ea003c0318d6929f601b4144819680db03c4af580278b523c42007c9f500060214960808300b608a42e885cd0b9201b44348071004e0b04007950b2cbe0b2c03e402793ea1094b89806b0a12004411c839106c20cc41d596db1eaa07f404c869501263cb48568fa5004e0b541f5876d0f1a) (ReplayFast.packedGroup 6 0x4400c800b0dbe0e941c692dd071e0c5401182db006232bc00b84272c6e09a443d810d29f61442018c039002210540088069007d008e01c80190022002c36f83a5062a052c1b283511f0a123c2d2801d00d20bea00cc0390032012c36f80230e36004499387470e861d2c018860329f6095402086c9072100c6993871b0dbe038415780b100821b1ca7d82c505ca38041c8811d019604142ef8185002e0c5433a828a803b1124022834e803300c40038023008600e400c8047006646dc38d800b0dbe004c00e857100a20d843a483850e8a0e1c08783d70cba111418f89150a42218c01b8c032a7a0594032965d03fe05c418a841b03aa1c1452e8a2727420baa028c043003200cc04f8040808f4f941bd86fb25820102021c039002e0572019c013034642aa00cc0390046010c4ef882500ee1c6c005801d040615c400b80330031010e01c93e50df21afc1bd8023104a01dc005801d2e3639441018017270e006406686df09b605bcb0080511b820fe2011c04312c6008c43480e301c200e4008804700160bb40ae845b0dbe005c54e8daf0e8e1d0c2ba8f03090a1b1ca8783bd185d008e021896329f600e400883c7089a008c3a18a9c8087001c01c82851b421d2ca7d80a08083047c036403b88460082011c00b0dbe09fa010c0a91ce9006e003800902b9004e00980388033177c261815d29f6116c07187d10ada3202009c02103ae00ec00c800702ba129c00d848500261de4a7d845b01c63202009c0070076002c96080232a7201b496e9401002618bca1d848a80470e24003803b0016075c0ae84a725821c6c3a28385070e008c601803700e207fc2454019807600840eb800b0032121428380410086122c24280190e9609a42ef91e72969010e3a58f5c808300ec00585a70a0e121416c80190dbe15b486083c705da03f46d7845b071e55a4245874b04f100860eb80390042075c01c80410076086c021840f07d20f9c0468428808700ec0ae8a1d0d96010c62d8c53272e1cea021c03b06aa1d2c8198365180204946054041a6a2015a01fc48106ba0d44224403783f601c403b8b0880670e140fd402f86ee0032016c40106aa2f1200bc46d0022006401686fb2ca6601c25685a50016010400b81090a5e535c1fa83c8802f169437d84190022601c00586df002e00ecbf19653005e363400586df08b60b84a9283ef04a500be2d286fb0832004400586df002e5f8cb2994f12c76185c17081a31c1a05dc128402d803600b425381d6805b11dc00d84b5094e00b42b485750d7a1ae423680190e3a1d2c0a2801105a600bc46680e104fd00be3a593e71cf601bcb45401b8022002c01681450032141c00d92f503ae11dc169802f071e0e2473d968b296a19b407b402f8e96233200dc011001600b4283871d264e5c6c017874b0e86006c3a0402f805a1d2c01680110032002c283871d005e097c0eb402fa8020e3c00884770ef25c6c728932700161d0c1c68747053a30540f280b4805b051400c841900224d44016858103ae11dc16981f52582068c2db90af024620dc3bc838f28020e2408691b1128654e42008bc505fe022a016c01926a2075c23b802d0ae2001a016c1d705a605148be4019803211ec03c801908f611dc18b84791fd222048f080111156015200cc01100aa12240e0835503b6499444694a704350036018802f005a16a400c8003258200341c7817a801b00640168003258200bc2d4800d270a17443a0400dabee1734006801103520e4484085c9240e038cb8186df24460dac11a809109d200fa017c02d0b520064006805b053e0e3c15682b107c6477c04e402d8b520064016802f00da0384a92827d001e003412c402f80324da400c802d0b52514ca7d800d00664c5a016c1a900320024006838d001e0a5c4ae84d91b39006600c8089003200bc01680370522099a01bd4fb02f100be00c803701c20034a5b8aba805b00640068f6b0ba21f9a00cd43100310036008800d007100660258006801b00340178019000e57941c7800906c200441c68063005900be00c8009001a0d84003804304fa277c03680e9005d010e0218361003201b400681b680870064a928006805f025c0ad402d89b200b41a0950901d2004c021835700f500b6007800906c20b2c14a807d013601d200cc5a90ba20034001801925824da41b08740803302a4033400da8a60d84017838f055a4f0c97486bb0d8a026400695ed0ada46fc03980af005a127409f81aa801b514c01792e9055a024c158838f003200449aa800d013712ec06e8a3a8133024c01792e906c20e3c9ab806c812700440498038812f01c403b8098812700bc07082ad071e16a424e40378006001a019c0ab241500be117836127864ba41658093005e00242d4815b00e201dc04c8033006d00be1b095f725d2514c117802f25d208bcafb94010ef20a3a049c36104ee016eafb92e928a608bc2e8802f8722024c1609354803300c41b0802f012e000c003805b251e0044a2980a7084a026c1ab8018812f4f0c04b805b015a01dc43340ad802216bc0034097805e08bc1b080970022016c0178361258216bc036409381260e4200cd3c3059a0062055c05d26a900be02d802e814f0cd41b9834a813709341b98352805f0d841178033071e514c0088865084a0e349e192e905963674202815b00ee))) (q (ReplayFast.packedGroup 5 0x4e000800700064b042d496da801f000400380032582001407185a908b65b6c0008753016611c401f400d802a380a005c001000e0014071800d08b6000400192c10b521d02001c00501c200040038003000a0f9413e85a900fd00160008005000f17441c4800d0035001600080270026001c00085a90b9a000c960800f001605742bb9355002e01c4170826300b222d42f98004802f020c000400f8026001c00085a9001e0f8c434401380560002003c0010b52001c2f285cd01a60f02003c001035200042d48869000216a40678da100c2017c02e80c701a2033c9598007000216a454e801180020034007833d003e356a003c05d2566258c038806100be031c06880cf000216a43a9800b00360574728971b05c21b7c00185c90aee028c1f890c109b60bdc00286ff070a1bcc01486090cda0a4c227400180020e2400c40018072004400586df00320e9400c838d0002006401c8049002600441c792dd002e002c0039637007a082443d91e700d5004e008800b0df61694256810929e214bc43f854b01b1000601c801100161b7c009871b0032067c000802d0df64b741d29637004632bc7ae803b08ee03cca4484a5003a0b14a53802111160a2c41e80870b6e14c41dd90a50cda388c22b402d803200e4000838d0022002c0cd800780224b74b1b800700471de40ae801704f1001e0038f5d002e169a000c00100720044009800b0032008c01680312a725cb423b92dd280258dc317917a80630004011802d00720044009800b0032067c018846903b211941c785a505b2118c29b80c130a6100a018c001004600b400c838f00720044009847700324b74b1b803102ba1334820806906ca1052018c01925ba58dc01c801100161b7c1d2801308ee169416c8031009e109c13280a5021a52d473c403186ca1e540a5915b208214dc3a3877928f21152016c03900220064224802d003a005c01885a5296e111c96e810d06ca58dc7ee40318072004400e8449010a129c00b80192a724d441cc83170cc2134c1c9813b0f01008e0008355004600e400880131fd2222c41e800b0032067c2dc951d00aa46e461b4023807200440098fe9111620f400c819f0815000601c8011002600640cf803f08ee00048d68fe8800300e400880130032008c01f840509fe0c5400082db02ba11dc1c7801125ba58dc018810d084e169437d80d9247100c62888fc0800300e40088315000212341a88149002600640cf803f08ee076417d80310b4a0b6496e82eb06ca58dc0bf4031aa724d4415c83090c4a4bec43b83052fb60baa011c00700720044009802306aa0d747f4888b107a296c3b140238072) (q (ReplayFast.packedGroup 2 0x344008400b800a038c0738963001602041c38385017a000400185cd0b52001c6d7800b070e007c007802f26d24b04009800d1c1606846db40138002172400385b100064b0409085cd0b5236bc0058387003e369401484b9001e00bc9b484e1006a00940098175047e025402683ab215a09340fe810d2051) (ReplayFast.packedGroup 1 0x40038003000a00042d480e104cd000e00280010b52038c00192c1000e002c00481c2801700043a9800d0016014a006c001000e0014071808f05c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41116 : (runProg 6 (evenMask 217) (s41116,get4 s41116 0) p41116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h56 h64 h78 h79 h91 h94 h96 h103 h114 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R Z7297 u94 94),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z4697 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5474 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,Z6782,Z2623,Z2623⟩⟩,⟨⟨Z225,Z3873,Z7435,Z225⟩,⟨Z1160,(R Z5146 u103 103),Z1160,Z1160⟩,⟨(R u56 Z2050 56),(R Z5658 u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u53 Z2817 53),Z6915,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4268,(R Z7650 u94 94),(R Z487 u78 78)⟩,⟨Z1346,Z5250,Z1346,Z1346⟩,⟨Z2213,Z5766,Z2213,Z2213⟩,⟨Z3062,Z7044,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z706 15),(R Z4501 u124 124),(R (R Z7849 u46 46) u47 47),(R u15 Z706 15)⟩,⟨(R u96 Z1637 96),Z5361,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2347,(R Z6456 u94 94),Z2347,Z2347⟩,⟨Z3422,Z7177,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,Z7334,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5058 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u103 103),(R (R Z5507 u91 91) u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2665 u113 113),Z6823,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u15 Z290 15),Z4126,Z7459,(R u15 Z290 15)⟩,⟨(R u56 Z1186 56),Z5167,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2100 57),Z5679,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6935,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4308,(R Z7702 u47 47),(R u4 Z551 4)⟩,⟨Z1404,Z5270,Z1404,Z1404⟩,⟨Z2234,(R Z5799 u124 124),Z2234,Z2234⟩,⟨Z3158,Z7070,Z3158,Z3158⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4548 u103 103),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1706 u113 113),(R Z5387 u124 124),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2430,(R Z6657 u46 46),Z2430,Z2430⟩,⟨Z3495,Z7196,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3764,Z7364,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5086,Z1093,Z1093⟩,⟨Z1961,(R (R Z5539 u103 103) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2732 53),(R Z6852 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4171,(R Z7522 u94 94),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R Z5197 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),(R Z5708 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6972 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4344 u91 91),(R (R Z7744 u46 46) u94 94),(R u68 Z589 68)⟩,⟨(R Z1495 u94 94),(R Z5295 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2261,(R Z5835 u124 124),Z2261,Z2261⟩,⟨(R u128 Z3242 128),(R Z7103 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z888 u50 50),Z4593,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨Z2482,Z6735,Z2482,Z2482⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3831,(R Z7395 u47 47),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),Z5110,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1990,Z5564,Z1990,Z1990⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6895,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4214,(R (R Z7593 u46 46) u94 94),(R u65 Z415 65)⟩,⟨Z1313,(R Z5217 u91 91),Z1313,Z1313⟩,⟨Z2178,(R Z5736 u103 103),Z2178,Z2178⟩,⟨(R u121 Z2982 121),Z7004,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4409 u124 124),(R Z7787 u46 46),(R Z650 u78 78)⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6088 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3333,(R Z7132 u94 94),Z3333,Z3333⟩⟩,⟨⟨Z950,(R Z4640 u124 124),Z950,Z950⟩,⟨(R u4 Z1827 4),(R Z5452 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z6758,Z2498,Z2498⟩,⟨Z3613,(R Z7261 u46 46),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7301,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4708,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5480 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2644,Z6788,Z2644,Z2644⟩⟩,⟨⟨(R u14 Z248 14),Z3877,(R Z7441 u47 47),(R u14 Z248 14)⟩,⟨Z1167,Z5150,Z1167,Z1167⟩,⟨(R (R Z2079 u103 103) u120 120),Z5663,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u53 Z2821 53),Z6921,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4278,Z7661,(R Z492 u78 78)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨Z2217,Z5772,Z2217,Z2217⟩,⟨(R Z3073 u64 64),(R Z7050 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4510,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5366 u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2379,Z6513,Z2379,Z2379⟩,⟨Z3452,Z7181,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R Z7343 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5065,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5523,Z1937,Z1937⟩,⟨(R u56 Z2684 56),Z6830,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z328 u79 79),Z4143,(R Z7475 u46 46),(R Z328 u79 79)⟩,⟨(R u56 Z1198 56),Z5173,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2117 121),Z5685,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),Z6939,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4321 u91 91),(R Z7720 u47 47),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z5277,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨(R (R Z3182 u46 46) u64 64),Z7076,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4558,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1736 u50 50),(R Z5394 u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2450 u79 79),Z6713,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,Z7368,(R u4 Z157 4)⟩,⟨Z1101,(R (R Z5091 u91 91) u103 103),Z1101,Z1101⟩,⟨Z1966,Z5544,Z1966,Z1966⟩,⟨(R u117 Z2739 117),Z6869,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4182,Z7552,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5201,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z5715 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2946,(R Z6979 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4362 u91 91),(R (R Z7759 u46 46) u94 94),Z599⟩,⟨Z1499,(R Z5310 u124 124),Z1499,Z1499⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,⟨(R u128 Z3246 128),(R Z7114 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4609 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1789,(R Z5423 u91 91),Z1789,Z1789⟩,⟨(R u128 Z2486 128),Z6739,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3582,Z7239,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,Z7412,(R u68 Z174 68)⟩,⟨Z1132,(R Z5127 u103 103),Z1132,Z1132⟩,⟨(R Z2002 u47 47),Z5570,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2763 53),Z6902,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4225,(R Z7624 u47 47),(R u65 Z424 65)⟩,⟨Z1328,Z5223,Z1328,Z1328⟩,⟨Z2182,(R (R Z5750 u103 103) u124 124),Z2182,Z2182⟩,⟨(R u57 Z3002 57),(R Z7018 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4418,Z7806,(R u14 Z655 14)⟩,⟨(R u15 Z1567 15),Z5333,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2322,Z6149,Z2322,Z2322⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R Z967 u91 91),Z4644,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5456 u91 91) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6764,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3637,(R Z7274 u46 46),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7305,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4724 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5487 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2648,(R Z6796 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z270,Z3881,(R Z7448 u94 94),Z270⟩,⟨Z1175,Z5156,Z1175,Z1175⟩,⟨Z2083,(R Z5669 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6925,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z523,Z4287,(R Z7675 u47 47),Z523⟩,⟨Z1365,(R Z5260 u103 103),Z1365,Z1365⟩,⟨Z2223,(R Z5786 u124 124),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7058 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4520 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5373,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2386,(R Z6549 u94 94),Z2386,Z2386⟩,⟨Z3458,(R Z7185 u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R Z7350 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z5072,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),(R Z5529 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6839 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z4154,(R (R Z7483 u46 46) u47 47),Z334⟩,⟨(R u96 Z1216 96),Z5185,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z6943 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4328 u91 91) u103 103),(R Z7730 u47 47),(R u4 Z566 4)⟩,⟨Z1447,Z5283,Z1447,Z1447⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨(R Z3209 u94 94),Z7080,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z840 65),Z4569,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1744 114),(R Z5400 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2454,(R Z6721 u94 94),Z2454,Z2454⟩,⟨Z3539,(R Z7212 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R Z7380 u47 47),(R u68 Z162 68)⟩,⟨Z1114,(R Z5095 u91 91),Z1114,Z1114⟩,⟨Z1970,Z5550,Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R Z6875 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R Z7574 u46 46),(R u68 Z372 68)⟩,⟨Z1291,Z5207,Z1291,Z1291⟩,⟨Z2166,(R Z5723 u103 103),Z2166,Z2166⟩,⟨(R u57 Z2952 57),(R Z6988 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4374,(R (R Z7766 u47 47) u94 94),(R u14 Z609 14)⟩,⟨(R u14 Z1508 14),(R (R Z5316 u91 91) u103 103),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2289 u124 124),Z5852,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7122,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u114 Z905 114),Z4616,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1805,(R Z5430 u91 91),Z1805,Z1805⟩,⟨(R u128 Z2490 128),(R Z6745 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3589,(R Z7245 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3858,(R Z7419 u46 46),(R u65 Z206 65)⟩,⟨Z1140,Z5131,Z1140,Z1140⟩,⟨(R u56 Z2033 56),Z5580,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2787 117),(R Z6907 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4234,Z7641,(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),Z5227,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2186,Z5754,Z2186,Z2186⟩,⟨(R u57 Z3012 57),(R Z7027 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4474,(R (R Z7827 u46 46) u47 47),(R u14 Z663 14)⟩,⟨Z1571,Z5339,Z1571,Z1571⟩,⟨Z2328,(R Z6224 u47 47),Z2328,Z2328⟩,⟨Z3357,(R Z7160 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z973 4),Z4653,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z5463 u91 91) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2601 114),Z6770,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3647,(R Z7283 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7328 u46 46),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4728 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z5493 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u113 113),(R Z6808 u94 94),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R Z279 u78 78),Z3885,Z7455,(R Z279 u78 78)⟩,⟨Z1179,(R Z5162 u124 124),Z1179,Z1179⟩,⟨(R u57 Z2093 57),Z5673,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6929 u47 47),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4302 u124 124),(R (R Z7693 u46 46) u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1396,(R Z5266 u103 103),Z1396,Z1396⟩,⟨Z2228,(R Z5793 u124 124),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7065 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4541 u103 103) u124 124),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1694 65),(R Z5379 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2398 u78 78),(R Z6585 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3467,(R Z7192 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R (R Z7358 u46 46) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5079,Z1076,Z1076⟩,⟨Z1954,(R Z5533 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R (R Z6844 u46 46) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4161,(R Z7502 u94 94),(R u4 Z341 4)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u121 Z2933 121),(R Z6961 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4338 u91 91),(R (R Z7738 u47 47) u94 94),(R u68 Z581 68)⟩,⟨Z1472,(R Z5289 u124 124),Z1472,Z1472⟩,⟨Z2250,Z5822,Z2250,Z2250⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7091 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1752 114),Z5410,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6728 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3550,(R Z7223 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R Z7388 u46 46),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),Z5103,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z5558,Z1974,Z1974⟩,⟨(R u117 Z2751 117),Z6888,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4205,(R Z7584 u46 46),(R u68 Z379 68)⟩,⟨Z1305,(R Z5212 u91 91),Z1305,Z1305⟩,⟨Z2173,(R Z5730 u103 103),Z2173,Z2173⟩,⟨(R u121 Z2978 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4392,(R Z7779 u47 47),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,(R Z5320 u91 91),Z1518,Z1518⟩,⟨(R Z2294 u124 124),Z5993,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩,⟨⟨Z926,Z4624,Z926,Z926⟩,⟨(R Z1816 u103 103),(R Z5446 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u128 Z2494 128),Z6751,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3595,(R (R Z7254 u47 47) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3862,Z7428,(R u65 Z213 65)⟩,⟨Z1153,Z5137,Z1153,Z1153⟩,⟨(R u56 Z2042 56),(R Z5653 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6911,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u14 Z459 14),Z4248,(R Z7646 u94 94),(R u14 Z459 14)⟩,⟨(R Z1340 u94 94),Z5234,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2191,Z5760,Z2191,Z2191⟩,⟨(R u121 Z3036 121),(R Z7034 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4484,(R (R Z7837 u46 46) u47 47),(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 Z1583 96),Z5355,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2342,Z6329,Z2342,Z2342⟩,⟨Z3412,(R Z7170 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z982 4),(R Z4664 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5468 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6776 u47 47),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3672,(R Z7290 u47 47),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7298,(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5476 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,(R Z6783 u94 94),Z2634,Z2634⟩⟩,⟨⟨Z228,Z3874,Z7438,Z228⟩,⟨Z1161,(R Z5147 u103 103),Z1161,Z1161⟩,⟨Z2052,(R (R Z5660 u103 103) u124 124),Z2052,Z2052⟩,⟨(R u53 Z2818 53),Z6917,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4270 u103 103),Z7654,(R Z488 u78 78)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R Z2214 u47 47),Z5767,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3066,Z7047,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z707 15),(R Z4502 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1638 96),Z5362,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2375,Z6457,Z2375,Z2375⟩,⟨Z3424,(R Z7178 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7337,(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),Z5061,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1924,(R Z5508 u91 91),Z1924,Z1924⟩,⟨Z2666,(R Z6825 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u15 Z296 15),(R Z4130 u91 91),(R Z7464 u46 46),(R u15 Z296 15)⟩,⟨(R u56 Z1189 56),(R Z5169 u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2102 57),Z5680,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),(R Z6936 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R Z7708 u46 46),(R u4 Z554 4)⟩,⟨Z1409,(R Z5274 u124 124),Z1409,Z1409⟩,⟨Z2235,Z5800,Z2235,Z2235⟩,⟨(R (R Z3179 u46 46) u64 64),Z7071,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4550 u103 103),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨Z2433,(R Z6659 u46 46),Z2433,Z2433⟩,⟨Z3527,Z7197,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,Z7365,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5087,Z1098,Z1098⟩,⟨Z1962,(R Z5540 u103 103),Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z6853 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4177 u124 124),(R Z7525 u94 94),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5198,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),(R Z5709 u103 103),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2941 121),Z6973,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4349 u91 91),(R Z7754 u94 94),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),Z5296,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2264,(R Z5836 u124 124),Z2264,Z2264⟩,⟨(R u128 Z3243 128),Z7107,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z890 u50 50),Z4595,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1782,(R Z5419 u91 91),Z1782,Z1782⟩,⟨(R u128 Z2483 128),Z6736,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3572,(R Z7234 u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3832,Z7400,(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),(R Z5112 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1998 u47 47),Z5565,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6897 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4218,Z7600,(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5219 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2179,(R Z5737 u103 103),Z2179,Z2179⟩,⟨Z2999,(R Z7005 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z651 u79 79),(R Z4410 u124 124),(R Z7788 u47 47),(R Z651 u79 79)⟩,⟨Z1564,(R Z5329 u103 103),Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6089 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3335,(R (R Z7133 u46 46) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z956,Z4641,Z956,Z956⟩,⟨(R u4 Z1828 4),(R Z5453 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 Z2499 128),Z6759,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3620,(R Z7262 u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,Z7302,(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4721 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R Z5481 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2645,(R Z6789 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3878,(R Z7444 u94 94),Z251⟩,⟨Z1169,Z5152,Z1169,Z1169⟩,⟨(R (R Z2080 u103 103) u120 120),Z5664,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u53 Z2822 53),(R Z6922 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,Z4282,Z7662,Z493⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨Z2220,Z5773,Z2220,Z2220⟩,⟨(R Z3074 u64 64),Z7053,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4512,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5370 u103 103) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2380,Z6515,Z2380,Z2380⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,Z7344,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5066,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z5524,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u114 Z2695 114),Z6831,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4146 u103 103),(R Z7476 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z5175 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2119 121),Z5686,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),Z6940,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4322 u91 91),(R Z7723 u46 46),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),Z5278,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2239,Z5810,Z2239,Z2239⟩,⟨(R Z3183 u46 46),Z7077,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4560,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1738 u50 50),Z5395,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6716,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3534,Z7204,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7373 u46 46),(R u4 Z158 4)⟩,⟨Z1103,(R Z5092 u91 91),Z1103,Z1103⟩,⟨Z1967,Z5546,Z1967,Z1967⟩,⟨(R u117 Z2740 117),(R Z6870 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R Z7554 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5203,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R Z5716 u103 103),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2947 57),(R Z6982 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4364 u91 91),(R (R Z7760 u47 47) u94 94),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1505,(R Z5311 u124 124),Z1505,Z1505⟩,⟨Z2270,Z5846,Z2270,Z2270⟩,⟨(R u128 Z3247 128),(R Z7115 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4610 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1790,(R Z5424 u91 91),Z1790,Z1790⟩,⟨Z2487,Z6740,Z2487,Z2487⟩,⟨Z3583,Z7242,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z175,Z3840,(R Z7413 u94 94),Z175⟩,⟨Z1134,Z5128,Z1134,Z1134⟩,⟨(R Z2003 u47 47),Z5571,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6904,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R (R Z7627 u46 46) u47 47),(R u65 Z427 65)⟩,⟨Z1329,(R Z5224 u103 103),Z1329,Z1329⟩,⟨Z2183,(R (R Z5751 u103 103) u124 124),Z2183,Z2183⟩,⟨(R u57 Z3003 57),(R Z7019 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4470 u103 103),Z7810,(R u14 Z657 14)⟩,⟨Z1568,Z5335,Z1568,Z1568⟩,⟨Z2323,(R Z6153 u46 46),Z2323,Z2323⟩,⟨Z3352,(R Z7141 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z968 u91 91),Z4646,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5457 u91 91) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2598 114),Z6767,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3641,(R Z7275 u47 47),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7310 u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4725 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),(R Z5489 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R (R Z7449 u46 46) u94 94),(R Z275 u78 78)⟩,⟨Z1176,Z5157,Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z5670,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6926,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4288,(R Z7679 u47 47),(R (R Z540 u79 79) u91 91)⟩,⟨Z1366,(R Z5261 u103 103),Z1366,Z1366⟩,⟨Z2224,(R Z5787 u124 124),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7059,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4526 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),Z5374,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2391,(R (R Z6553 u46 46) u94 94),Z2391,Z2391⟩,⟨Z3460,Z7189,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R Z7353 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5074,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z5530,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6840 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4157,(R Z7484 u46 46),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5186,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6944,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4330 u91 91),(R Z7735 u94 94),(R u68 Z574 68)⟩,⟨Z1469,Z5284,Z1469,Z1469⟩,⟨Z2243,Z5818,Z2243,Z2243⟩,⟨Z3211,Z7083,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),(R Z4577 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1746 114),Z5401,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2472,Z6722,Z2472,Z2472⟩,⟨Z3540,Z7216,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,Z7383,(R u68 Z163 68)⟩,⟨Z1115,(R (R Z5099 u91 91) u124 124),Z1115,Z1115⟩,⟨Z1971,Z5552,Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4194 u91 91),(R Z7575 u47 47),(R u68 Z373 68)⟩,⟨Z1299,(R Z5208 u91 91),Z1299,Z1299⟩,⟨Z2167,(R Z5724 u103 103),Z2167,Z2167⟩,⟨(R u57 Z2953 57),(R Z6989 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4378 u103 103),Z7770,(R u15 Z615 15)⟩,⟨Z1509,(R Z5317 u91 91),Z1509,Z1509⟩,⟨(R Z2291 u124 124),(R Z5866 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7123,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u114 Z908 114),Z4618,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1813 u103 103),(R (R Z5443 u91 91) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2491,Z6746,Z2491,Z2491⟩,⟨Z3591,(R Z7248 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3859,Z7423,(R u65 Z207 65)⟩,⟨Z1146,Z5133,Z1146,Z1146⟩,⟨Z2035,(R Z5584 u124 124),Z2035,Z2035⟩,⟨(R u117 Z2788 117),Z6908,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z436,(R Z4241 u124 124),(R Z7643 u94 94),Z436⟩,⟨(R Z1337 u94 94),Z5228,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2187,Z5756,Z2187,Z2187⟩,⟨(R u57 Z3013 57),(R Z7028 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4478,(R Z7833 u46 46),(R u14 Z664 14)⟩,⟨(R u15 Z1572 15),(R Z5352 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2330,Z6273,Z2330,Z2330⟩,⟨Z3359,(R Z7164 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z976 4),(R Z4661 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5464 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2602 114),Z6773,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3649,(R Z7284 u47 47),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7329 u47 47),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),Z4730,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),(R Z5501 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2661 u113 113),Z6809,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z280 u78 78),Z3886,Z7456,(R Z280 u78 78)⟩,⟨Z1180,Z5163,Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u56 Z2881 56) u64 64),Z6930,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4303 u124 124),(R (R Z7694 u47 47) u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,(R Z5267 u103 103),Z1397,Z1397⟩,⟨Z2230,Z5794,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7066,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4542 u103 103) u124 124),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1698 65),Z5380,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2399 u78 78),(R Z6588 u46 46),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3489,Z7193,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R (R Z7359 u47 47) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5080,Z1087,Z1087⟩,⟨Z1955,(R Z5534 u103 103),Z1955,Z1955⟩,⟨(R u53 Z2728 53),(R (R Z6845 u47 47) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4162,Z7506,(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5193 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z5705 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2934 121),Z6965,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4341 u91 91),(R Z7739 u94 94),(R u68 Z583 68)⟩,⟨Z1473,Z5290,Z1473,Z1473⟩,⟨Z2254,(R Z5829 u124 124),Z2254,Z2254⟩,⟨(R (R Z3235 u47 47) u64 64),Z7095,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z859 u113 113),Z4584,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1755 114),Z5411,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6732,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3563,(R Z7224 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R Z7389 u47 47),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),(R Z5104 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z5559,Z1975,Z1975⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6889,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z384,Z4206,Z7586,Z384⟩,⟨Z1310,(R Z5213 u91 91),Z1310,Z1310⟩,⟨Z2174,(R Z5731 u103 103),Z2174,Z2174⟩,⟨(R u121 Z2979 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4393,Z7782,(R (R Z647 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),(R (R Z5324 u91 91) u124 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2295,Z6005,Z2295,Z2295⟩,⟨Z3319,(R Z7128 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z928,Z4629,Z928,Z928⟩,⟨Z1818,(R Z5447 u91 91),Z1818,Z1818⟩,⟨Z2495,Z6753,Z2495,Z2495⟩,⟨Z3596,(R Z7255 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3863,(R Z7430 u46 46),(R u65 Z214 65)⟩,⟨Z1154,(R Z5140 u103 103),Z1154,Z1154⟩,⟨(R u56 Z2044 56),(R Z5654 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6912,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z464,Z4250,(R Z7647 u94 94),Z464⟩,⟨Z1342,(R Z5247 u103 103),Z1342,Z1342⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7038,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4486,(R Z7840 u47 47),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1588 96),Z5356,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2344,(R Z6333 u46 46),Z2344,Z2344⟩,⟨Z3413,Z7173,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z984 4),Z4666,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R (R Z5470 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6777,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3674,Z7294,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3682,Z7299,(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R (R Z5478 u91 91) u124 124),Z1865,Z1865⟩,⟨Z2635,Z6784,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z236 14),Z3875,Z7439,(R u14 Z236 14)⟩,⟨Z1165,Z5148,Z1165,Z1165⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5661 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u53 Z2819 53),Z6919,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z490,(R Z4272 u103 103),(R Z7656 u46 46),Z490⟩,⟨Z1348,Z5253,Z1348,Z1348⟩,⟨(R Z2215 u47 47),Z5769,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3068,Z7048,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z708 15),Z4506,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5363 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2376,Z6469,Z2376,Z2376⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7339 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z5063,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5521 u103 103),Z1928,Z1928⟩,⟨(R u56 Z2671 56),(R Z6826 u47 47),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u15 Z301 15),Z4134,(R Z7470 u46 46),(R u15 Z301 15)⟩,⟨(R u56 Z1192 56),Z5170,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u121 Z2112 121),Z5682,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2917 57),Z6937,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4312,(R Z7714 u46 46),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),Z5275,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2236,Z5801,Z2236,Z2236⟩,⟨(R Z3180 u64 64),(R Z7072 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4552 u103 103),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1734,Z5389,Z1734,Z1734⟩,⟨Z2439,(R Z6673 u46 46),Z2439,Z2439⟩,⟨Z3528,(R Z7198 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R Z7366 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z5088 u91 91),Z1099,Z1099⟩,⟨Z1964,(R Z5541 u103 103),Z1964,Z1964⟩,⟨(R u53 Z2736 53),Z6858,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),(R (R Z7527 u46 46) u94 94),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5199,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z5710 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2944 121),Z6976,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4358 u91 91) u124 124),(R (R Z7755 u46 46) u94 94),(R u68 Z592 68)⟩,⟨(R Z1497 u94 94),Z5297,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2266,Z5837,Z2266,Z2266⟩,⟨(R u128 Z3244 128),(R Z7108 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z891,Z4596,Z891,Z891⟩,⟨Z1787,(R (R Z5420 u91 91) u103 103),Z1787,Z1787⟩,⟨Z2484,Z6737,Z2484,Z2484⟩,⟨Z3574,(R Z7235 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R Z7401 u94 94),(R u68 Z172 68)⟩,⟨Z1129,Z5113,Z1129,Z1129⟩,⟨Z2000,Z5567,Z2000,Z2000⟩,⟨(R u53 Z2761 53),(R Z6898 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4220,(R Z7601 u46 46),(R u65 Z421 65)⟩,⟨Z1317,(R Z5220 u91 91),Z1317,Z1317⟩,⟨Z2180,(R (R Z5744 u103 103) u124 124),Z2180,Z2180⟩,⟨(R u57 Z3000 57),(R Z7006 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4414,(R (R Z7791 u46 46) u47 47),(R u14 Z653 14)⟩,⟨(R u15 Z1565 15),Z5330,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2320 u46 46),(R Z6129 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R (R Z7134 u47 47) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R Z964 u91 91),Z4642,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),(R (R Z5454 u91 91) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2500 128),(R Z6760 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3632,(R Z7268 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7303 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4722 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R Z5485 u91 91) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2646,(R Z6790 u47 47),Z2646,Z2646⟩⟩,⟨⟨Z258,Z3879,(R Z7445 u94 94),Z258⟩,⟨Z1172,(R Z5154 u124 124),Z1172,Z1172⟩,⟨(R (R Z2081 u103 103) u120 120),Z5665,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u117 Z2843 117),Z6923,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4285,Z7673,(R u15 Z512 15)⟩,⟨Z1363,(R Z5258 u103 103),Z1363,Z1363⟩,⟨Z2221,(R Z5780 u124 124),Z2221,Z2221⟩,⟨(R Z3075 u64 64),Z7056,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4516 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5371 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2382,(R Z6545 u94 94),Z2382,Z2382⟩,⟨Z3455,Z7183,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,Z7347,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5070 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z5525,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u114 Z2696 114),Z6833,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4148 u103 103),(R Z7479 u46 46),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),Z5176,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),Z5688,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6941,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4323 u91 91),(R Z7724 u47 47),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),Z5280,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2240,(R Z5814 u124 124),Z2240,Z2240⟩,⟨(R u128 Z3196 128),(R Z7078 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4562,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1741 114),Z5396,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6718,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3536,(R Z7205 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7374 u47 47),(R u68 Z160 68)⟩,⟨Z1105,(R Z5093 u91 91),Z1105,Z1105⟩,⟨Z1968,(R Z5548 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2741 117),(R Z6871 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4187,Z7567,(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R Z5205 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2163,(R Z5718 u103 103),Z2163,Z2163⟩,⟨(R u57 Z2949 57),Z6983,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4366 u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u14 Z1506 14),Z5312,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2272,(R Z5850 u124 124),Z2272,Z2272⟩,⟨Z3263,(R Z7118 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z901,(R Z4612 u124 124),Z901,Z901⟩,⟨Z1793,(R (R Z5428 u91 91) u124 124),Z1793,Z1793⟩,⟨(R u128 Z2488 128),Z6742,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3585,Z7243,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,Z7414,(R u1 Z176 1)⟩,⟨Z1135,Z5129,Z1135,Z1135⟩,⟨Z2030,(R Z5578 u124 124),Z2030,Z2030⟩,⟨(R u117 (R u114 Z2785 114) 117),Z6905,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R Z7633 u94 94),(R u65 Z428 65)⟩,⟨Z1330,Z5225,Z1330,Z1330⟩,⟨Z2184,(R Z5752 u103 103),Z2184,Z2184⟩,⟨(R u57 Z3010 57),(R Z7023 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4471 u103 103),(R Z7819 u46 46),(R u14 Z658 14)⟩,⟨(R u15 Z1569 15),(R Z5337 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2325,(R Z6157 u47 47),Z2325,Z2325⟩,⟨Z3353,(R Z7142 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z969 u91 91),Z4647,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2599 114),Z6768,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3642,(R Z7279 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,Z7320,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z4726 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),(R (R Z5491 u91 91) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2657,(R Z6803 u47 47),Z2657,Z2657⟩⟩,⟨⟨(R Z276 u78 78),Z3883,(R (R Z7450 u47 47) u94 94),(R Z276 u78 78)⟩,⟨Z1177,Z5158,Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z5671,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 Z2875 56),Z6927,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z541 u79 79),Z4293,(R Z7688 u94 94),(R Z541 u79 79)⟩,⟨Z1367,(R Z5263 u103 103),Z1367,Z1367⟩,⟨Z2225,Z5788,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7062,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4528 u103 103),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u65 Z1689 65),Z5375,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u78 78),Z6577,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3462,Z7190,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7356 u94 94),Z88⟩,⟨(R u117 Z1069 117),Z5076,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z5531,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6842 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4158,(R Z7486 u47 47),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R Z5190 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2128 121),(R Z5699 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z6949 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4332 u91 91),(R Z7736 u94 94),(R u68 Z577 68)⟩,⟨Z1470,Z5285,Z1470,Z1470⟩,⟨Z2245,(R Z5820 u124 124),Z2245,Z2245⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7085 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4578 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5402,Z1749,Z1749⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6725,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3546,(R Z7217 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R Z7384 u46 46),(R u68 Z164 68)⟩,⟨Z1118,(R Z5100 u91 91),Z1118,Z1118⟩,⟨Z1972,(R Z5556 u124 124),Z1972,Z1972⟩,⟨(R u117 Z2749 117),(R Z6879 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4196 u91 91),Z7576,(R u68 Z377 68)⟩,⟨Z1300,(R Z5210 u91 91),Z1300,Z1300⟩,⟨Z2169,(R Z5725 u103 103),Z2169,Z2169⟩,⟨(R u57 Z2956 57),(R Z6992 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z644,Z4382,(R Z7773 u47 47),Z644⟩,⟨(R u14 Z1510 14),(R Z5318 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2292 u124 124),Z5868,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z911,Z4620,Z911,Z911⟩,⟨(R Z1814 u103 103),(R Z5444 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 Z2492 128),Z6748,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3593,(R Z7251 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3860,(R Z7424 u94 94),(R u65 Z208 65)⟩,⟨Z1151,(R Z5135 u124 124),Z1151,Z1151⟩,⟨(R u56 Z2036 56),(R Z5585 u124 124),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2789 117),Z6909,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,(R Z4242 u124 124),(R Z7644 u94 94),Z440⟩,⟨Z1338,(R Z5232 u124 124),Z1338,Z1338⟩,⟨Z2188,(R Z5758 u124 124),Z2188,Z2188⟩,⟨(R u57 Z3014 57),(R (R Z7031 u46 46) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4480,(R Z7834 u47 47),(R u14 Z666 14)⟩,⟨(R u15 Z1573 15),Z5353,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2334,(R Z6280 u46 46),Z2334,Z2334⟩,⟨Z3373,(R (R Z7167 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z978 4),(R Z4662 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5465 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6774,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3651,(R (R Z7287 u46 46) u47 47),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,Z7332,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4732,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),(R Z5502 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2662 u113 113),(R Z6819 u94 94),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z281,(R Z3914 u91 91),(R Z7457 u46 46),Z281⟩,⟨Z1181,Z5164,Z1181,Z1181⟩,⟨(R u57 Z2097 57),(R Z5677 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6933,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z546,(R Z4304 u124 124),(R Z7695 u94 94),Z546⟩,⟨Z1398,Z5268,Z1398,Z1398⟩,⟨Z2232,Z5795,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7068,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4544 u103 103) u124 124),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1700 65),Z5381,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2400 u78 78),(R Z6589 u47 47),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3491,Z7194,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7360 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5081,Z1088,Z1088⟩,⟨Z1957,(R Z5535 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R Z6846 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4163,(R Z7509 u47 47),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5194,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z5706 u124 124),Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R Z6967 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4342 u91 91),(R Z7742 u94 94),(R u68 Z586 68)⟩,⟨Z1485,Z5291,Z1485,Z1485⟩,⟨Z2256,Z5830,Z2256,Z2256⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7097 u94 94),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4586,Z864,Z864⟩,⟨Z1760,(R Z5415 u124 124),Z1760,Z1760⟩,⟨(R (R Z2480 u46 46) u64 64),Z6733,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,(R Z7228 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R (R Z7392 u46 46) u47 47),(R u68 Z168 68)⟩,⟨Z1125,Z5106,Z1125,Z1125⟩,⟨Z1976,Z5561,Z1976,Z1976⟩,⟨Z2753,(R Z6891 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z387,(R Z4210 u103 103),(R Z7588 u94 94),Z387⟩,⟨Z1311,(R Z5214 u91 91),Z1311,Z1311⟩,⟨Z2175,(R Z5733 u103 103),Z2175,Z2175⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z6999 u94 94),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4394,(R Z7783 u46 46),(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1520 14),(R Z5325 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2313,(R Z6017 u47 47),Z2313,Z2313⟩,⟨Z3325,(R Z7129 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z932,(R Z4637 u124 124),Z932,Z932⟩,⟨(R u4 Z1822 4),(R Z5449 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2496 128),(R Z6754 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3601,Z7259,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3866,(R Z7431 u47 47),(R u65 Z218 65)⟩,⟨Z1155,(R Z5141 u103 103),Z1155,Z1155⟩,⟨(R u56 Z2046 56),(R Z5655 u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6913 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z476,Z4252,(R (R Z7648 u46 46) u94 94),Z476⟩,⟨Z1343,Z5248,Z1343,Z1343⟩,⟨(R Z2210 u47 47),Z5763,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),Z7042,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4488,(R (R Z7843 u46 46) u47 47),(R (R u14 Z676 14) u46 46)⟩,⟨Z1594,Z5358,Z1594,Z1594⟩,⟨Z2345,(R Z6336 u46 46),Z2345,Z2345⟩,⟨Z3417,Z7175,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z987 4),Z4668,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z5472 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6780,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3675,Z7295,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3683,Z7300,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4705,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨Z2639,Z6787,Z2639,Z2639⟩⟩,⟨⟨(R u14 Z242 14),Z3876,(R Z7440 u46 46),(R u14 Z242 14)⟩,⟨Z1166,Z5149,Z1166,Z1166⟩,⟨(R Z2078 u103 103),(R Z5662 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2820 53),Z6920,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4274,(R Z7657 u47 47),(R Z491 u78 78)⟩,⟨Z1349,(R Z5255 u124 124),Z1349,Z1349⟩,⟨Z2216,(R Z5771 u124 124),Z2216,Z2216⟩,⟨Z3072,(R Z7049 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z710 15),Z4508,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5365 u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2377,Z6471,Z2377,Z2377⟩,⟨Z3451,Z7180,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R Z7340 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5064,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z5522,Z1931,Z1931⟩,⟨(R u56 Z2683 56),(R Z6829 u94 94),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z304,Z4142,(R Z7471 u47 47),Z304⟩,⟨(R u56 Z1195 56),Z5171,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),(R Z5684 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2918 57),Z6938,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4314 u91 91),(R Z7719 u46 46),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z5276,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2237,(R Z5808 u124 124),Z2237,Z2237⟩,⟨(R (R Z3181 u46 46) u64 64),Z7073,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4556,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1735 u50 50),Z5390,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6677 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3530,(R Z7199 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7367 u47 47),(R u4 Z155 4)⟩,⟨Z1100,(R Z5090 u91 91),Z1100,Z1100⟩,⟨Z1965,Z5543,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z6861,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4179 u124 124),(R (R Z7528 u47 47) u94 94),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2160,(R (R Z5714 u103 103) u124 124),Z2160,Z2160⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z6978 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z595,(R (R Z4360 u91 91) u124 124),(R (R Z7756 u47 47) u94 94),Z595⟩,⟨(R Z1498 u94 94),Z5305,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2267,(R Z5844 u124 124),Z2267,Z2267⟩,⟨(R u128 Z3245 128),Z7109,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z895,Z4601,Z895,Z895⟩,⟨Z1788,(R Z5421 u91 91),Z1788,Z1788⟩,⟨Z2485,(R Z6738 u94 94),Z2485,Z2485⟩,⟨Z3575,(R Z7238 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,Z7411,(R u68 Z173 68)⟩,⟨Z1130,Z5114,Z1130,Z1130⟩,⟨(R Z2001 u47 47),(R Z5569 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2762 53),Z6901,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4222,(R Z7602 u47 47),(R u65 Z422 65)⟩,⟨Z1322,(R Z5221 u91 91),Z1322,Z1322⟩,⟨Z2181,(R Z5745 u103 103),Z2181,Z2181⟩,⟨(R u57 Z3001 57),(R Z7013 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4416,Z7803,(R u14 Z654 14)⟩,⟨Z1566,Z5332,Z1566,Z1566⟩,⟨(R Z2321 u47 47),Z6140,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3341,(R Z7135 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z966,Z4643,Z966,Z966⟩,⟨(R u4 Z1833 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2502,(R Z6761 u47 47),Z2502,Z2502⟩,⟨Z3633,(R Z7269 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7304 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z4723 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1881 53),(R Z5486 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2647,Z6791,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3880,(R Z7447 u94 94),Z264⟩,⟨Z1174,Z5155,Z1174,Z1174⟩,⟨(R Z2082 u120 120),Z5667,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2845 117),Z6924,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,Z4286,(R Z7674 u46 46),Z517⟩,⟨Z1364,(R Z5259 u103 103),Z1364,Z1364⟩,⟨Z2222,Z5782,Z2222,Z2222⟩,⟨(R Z3078 u64 64),Z7057,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4518 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5372 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2385,(R Z6547 u94 94),Z2385,Z2385⟩,⟨Z3456,(R Z7184 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R Z7349 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5071,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6836 u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4150,(R Z7480 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),Z5177,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R Z5690 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z6942 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4326 u91 91) u103 103),(R (R Z7727 u46 46) u47 47),(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5282 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2241,(R Z5815 u124 124),Z2241,Z2241⟩,⟨(R u128 Z3198 128),(R Z7079 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4564,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1743,Z5398,Z1743,Z1743⟩,⟨(R (R Z2453 u79 79) u103 103),Z6719,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3538,(R Z7211 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R Z7379 u46 46),(R u68 Z161 68)⟩,⟨Z1108,(R Z5094 u91 91),Z1108,Z1108⟩,⟨Z1969,Z5549,Z1969,Z1969⟩,⟨(R u117 Z2743 117),Z6872,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4188,(R Z7568 u94 94),(R u68 Z371 68)⟩,⟨Z1288,Z5206,Z1288,Z1288⟩,⟨Z2164,(R (R Z5722 u103 103) u124 124),Z2164,Z2164⟩,⟨(R u57 Z2950 57),Z6986,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4368 u91 91),(R (R Z7764 u46 46) u94 94),(R u14 Z607 14)⟩,⟨Z1507,(R Z5313 u91 91),Z1507,Z1507⟩,⟨Z2275,(R Z5851 u124 124),Z2275,Z2275⟩,⟨(R u128 Z3293 128),Z7119,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u114 Z903 114),Z4614,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1799,(R Z5429 u91 91),Z1799,Z1799⟩,⟨Z2489,(R Z6744 u46 46),Z2489,Z2489⟩,⟨Z3586,(R Z7244 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3854,Z7417,(R u65 Z202 65)⟩,⟨Z1137,Z5130,Z1137,Z1137⟩,⟨Z2032,Z5579,Z2032,Z2032⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6906,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4233,Z7637,(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),Z5226,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2185,Z5753,Z2185,Z2185⟩,⟨(R u57 Z3011 57),(R Z7024 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4472 u103 103),(R Z7824 u47 47),(R u14 Z660 14)⟩,⟨(R u15 Z1570 15),Z5338,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2326,Z6213,Z2326,Z2326⟩,⟨Z3355,(R Z7159 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z970,Z4648,Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R Z5462 u91 91) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2600 114),(R Z6769 u94 94),(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3644,(R Z7280 u47 47),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7323,(R u65 Z28 65)⟩,⟨Z1023,(R Z4727 u124 124),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5492 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z6807,Z2658,Z2658⟩⟩,⟨⟨Z277,Z3884,(R Z7451 u94 94),Z277⟩,⟨Z1178,Z5160,Z1178,Z1178⟩,⟨(R u57 Z2091 57),Z5672,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u56 Z2878 56),(R Z6928 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4301 u124 124),(R Z7691 u94 94),(R Z543 u91 91)⟩,⟨Z1394,(R (R Z5265 u103 103) u124 124),Z1394,Z1394⟩,⟨Z2226,Z5789,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4533 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1692 65),Z5377,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2397 u78 78),Z6581,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3465,Z7191,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R Z7357 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z5077 u103 103),Z1070,Z1070⟩,⟨Z1951,(R Z5532 u103 103),Z1951,Z1951⟩,⟨(R u53 Z2725 53),(R Z6843 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4159,Z7501,(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R Z5191 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2131,Z5700,Z2131,Z2131⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4336 u91 91),(R (R Z7737 u46 46) u94 94),(R u68 Z580 68)⟩,⟨Z1471,Z5287,Z1471,Z1471⟩,⟨Z2248,Z5821,Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z7087,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4580 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1750 114),(R Z5409 u124 124),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6727 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3547,Z7218,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R Z7385 u47 47),(R u68 Z165 68)⟩,⟨Z1121,(R Z5101 u91 91),Z1121,Z1121⟩,⟨Z1973,Z5557,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z6886,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4198,(R Z7578 u94 94),(R u68 Z378 68)⟩,⟨Z1302,(R (R Z5211 u91 91) u103 103),Z1302,Z1302⟩,⟨Z2171,(R (R Z5729 u103 103) u124 124),Z2171,Z2171⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z6995 u94 94),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z645,Z4390,(R Z7778 u46 46),Z645⟩,⟨(R u14 Z1517 14),(R Z5319 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2293 u124 124),(R Z5872 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7125 u47 47),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z917,Z4622,Z917,Z917⟩,⟨Z1815,(R Z5445 u91 91),Z1815,Z1815⟩,⟨Z2493,Z6749,Z2493,Z2493⟩,⟨Z3594,(R (R Z7253 u46 46) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3861,Z7425,(R u65 Z212 65)⟩,⟨Z1152,Z5136,Z1152,Z1152⟩,⟨(R u56 Z2038 56),Z5586,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2806,Z6910,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z453 14),Z4246,(R Z7645 u94 94),(R u14 Z453 14)⟩,⟨(R Z1339 u94 94),Z5233,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7032 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4482,Z7835,(R u14 Z669 14)⟩,⟨(R u96 Z1581 96),Z5354,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2336,(R Z6284 u47 47),Z2336,Z2336⟩,⟨Z3385,(R Z7168 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z980 4),(R Z4663 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5466 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z6775 u46 46),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3671,(R Z7288 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7333 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z5057,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1917 117),(R (R Z5506 u91 91) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2663 u113 113),Z6820,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u15 Z289 15),Z4122,(R Z7458 u47 47),(R u15 Z289 15)⟩,⟨Z1182,Z5165,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5678,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u56 Z2885 56) u64 64),Z6934,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R Z7701 u46 46),(R u4 Z548 4)⟩,⟨Z1403,Z5269,Z1403,Z1403⟩,⟨Z2233,Z5797,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7069,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,(R Z4546 u103 103),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z6653,Z2428,Z2428⟩,⟨Z3493,Z7195,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,Z7362,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5085 u124 124),Z1090,Z1090⟩,⟨Z1959,(R Z5537 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2731 53),Z6850,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4169,(R Z7512 u94 94),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5196,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5707,Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z6968 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4343 u91 91),(R Z7743 u94 94),(R u68 Z587 68)⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨Z2259,Z5831,Z2259,Z2259⟩,⟨(R Z3237 u47 47),Z7098,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z885,Z4588,Z885,Z885⟩,⟨Z1765,(R Z5416 u124 124),Z1765,Z1765⟩,⟨Z2481,Z6734,Z2481,Z2481⟩,⟨Z3566,Z7229,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R Z7393 u46 46),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),Z5108,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1984,(R Z5563 u124 124),Z1984,Z1984⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6892,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4212 u103 103),(R Z7591 u94 94),(R u1 Z389 1)⟩,⟨Z1312,(R Z5215 u91 91),Z1312,Z1312⟩,⟨Z2177,(R (R Z5735 u103 103) u124 124),Z2177,Z2177⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7003,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4395,(R Z7784 u47 47),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1522 u32 32),(R Z5326 u91 91),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6077,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3331,(R Z7131 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z935,(R Z4638 u124 124),Z935,Z935⟩,⟨(R u4 Z1825 4),(R (R Z5451 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2497 128),Z6755,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3603,Z7260,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3868,(R Z7434 u94 94),(R u65 Z219 65)⟩,⟨Z1158,(R (R Z5145 u103 103) u124 124),Z1158,Z1158⟩,⟨(R u56 Z2047 56),(R Z5656 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6914 u47 47),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z482,Z4266,(R (R Z7649 u47 47) u94 94),Z482⟩,⟨Z1344,Z5249,Z1344,Z1344⟩,⟨(R Z2212 u47 47),(R Z5765 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7043 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4493,(R Z7846 u47 47),(R (R u14 Z677 14) u46 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5360 u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2346,Z6425,Z2346,Z2346⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z989 4),Z4672,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5473 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z6781,Z2613,Z2613⟩,⟨Z3677,Z7296,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41116 ok41116)
