import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s16330 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 95663552118830) (lf 155659) (lf 155659)) (node (lf 11476967565) (lf 1153043562209460272) (lf 11476967565) (lf 11476967565)) (lf 119311307415701) (lf 3318163)) (node (node (lf 13624369291) (lf 102263037804602) (lf 13624369291) (lf 13624369291)) (lf 34638441930775) (lf 1827022) (lf 95666571755566)) (node (node (lf 5973155865) (lf 138546921832538) (lf 5973155865) (lf 5973155865)) (lf 4228358193) (lf 8523751535) (lf 8926511200)) (node (node (lf 8191075032088930599054) (lf 8191210134026410508308) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 44535388872717) (lf 3211535) (lf 112156226453532))) (node (node (node (lf 1597603) (lf 918833286070501428) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8191291221909447508030) (lf 1433647) (lf 1433647)) (lf 53332287332425) (lf 3391859)) (node (node (lf 7600842263877932630150) (lf 112156629188684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 94905178124558541550665770) (lf 128108474179749) (lf 102263507337270)) (node (node (lf 85231410240267290920763402) (lf 936836692819181580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 97926681115941660810297348) (lf 13651140117477859147826) (lf 86868935032860)) (node (node (lf 10773132748219717271556) (lf 8191291199919214952470) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 44535523106831) (lf 3277083) (lf 7516897308))) (node (node (node (lf 1368199) (lf 102263037575222) (lf 1368199) (lf 1368199)) (lf 131404458746023) (lf 6107603021) (lf 3441023)) (node (node (lf 11879587985) (lf 113258154115150) (lf 11879587985) (lf 11879587985)) (lf 68723570860061) (lf 909421) (lf 927853682484691020)) (node (node (lf 1946329101) (lf 1153003977508569102) (lf 1946329101) (lf 1946329101)) (lf 113263053914246) (lf 140753059381432) (lf 837768490630152220)) (node (node (lf 3288670247) (lf 855787294031331388) (lf 3288670247) (lf 3288670247)) (lf 113813078204559) (lf 3391803) (lf 138546787516444))) (node (node (node (lf 1646737) (lf 8456503350) (lf 1646737) (lf 1646737)) (lf 3691421747) (lf 53332690034767) (lf 9060433948)) (node (node (lf 810731505810817156) (lf 7516979286) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228309023) (lf 1663147) (lf 9060483158)) (node (node (lf 105014166282395) (lf 1153035863346249742) (lf 105014166282395) (lf 105014166282395)) (lf 14027399365) (lf 2105596) (lf 6040240156)) (node (node (lf 12416589993) (lf 140753058922600) (lf 12416589993) (lf 12416589993)) (lf 101553310987325458780586000) (lf 3260743) (lf 86867861749790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95664357457966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906250917) (lf 1153025970560024632) (lf 15906250917) (lf 15906250917)) (lf 14295793812) (lf 3424613)) (node (node (lf 13758472331) (lf 102262098313274) (lf 13758472331) (lf 13758472331)) (lf 11437260579666835947542) (lf 6510338137) (lf 95666437881902)) (node (node (lf 14563877015) (lf 138546787516512) (lf 14563877015) (lf 14563877015)) (lf 1441185969646010416) (lf 7449927759) (lf 138547391594608)) (node (node (lf 88521290481808) (lf 720660612841160726) (lf 88521290481808) (lf 88521290481808)) (lf 114912724082829) (lf 3178773) (lf 113256140750876))) (node (node (node (lf 303109) (lf 98962489655348) (lf 303109) (lf 303109)) (node (lf 34637770711055) (lf 8191291226307494019142) (lf 34637770711055) (lf 34637770711055)) (lf 12691792317210438467608) (lf 3449251)) (node (node (lf 3288473615) (lf 112158642487372) (lf 3288473615) (lf 3288473615)) (lf 105016045559963) (lf 129757741613220) (lf 6040240133)) (node (node (lf 837756402512576650) (lf 8191093036038052151308) (lf 837756402512576650) (lf 837756402512576650)) (lf 125908377247941) (lf 7852564565) (lf 95661135872028)) (node (node (lf 15369412773) (lf 855771900465889306) (lf 15369412773) (lf 15369412773)) (lf 100949364644900102929465358) (lf 3260709) (lf 125351037190172))) (node (node (node (lf 598057) (lf 116554273030198) (lf 598057) (lf 598057)) (lf 8781505959783715651750) (lf 6107537437) (lf 86870478536732)) (node (node (lf 1543675923) (lf 116554675732564) (lf 1543675923) (lf 1543675923)) (lf 68723570810909) (lf 892971) (lf 112159112429644)) (node (node (lf 17044242358287) (lf 855771899660582926) (lf 17044242358287) (lf 17044242358287)) (lf 5973286983) (lf 1007675) (lf 98962086723612)) (node (node (lf 3825541157) (lf 972881983854805054) (lf 3825541157) (lf 3825541157)) (lf 131405532684431) (lf 3350935) (lf 810734800385507358))) (node (node (node (lf 7379454317793767374980) (lf 918836584605384762) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 31339638579237) (lf 69825498701911) (lf 9060614172)) (node (node (lf 47832447049751) (lf 138546921832534) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 8389533805) (lf 9060483162)) (node (node (lf 122606352326807) (lf 1153006176934510612) (lf 122606352326807) (lf 122606352326807)) (lf 15638077641) (lf 3547567) (lf 8456159260)) (node (node (lf 3959808043) (lf 1153025969217847332) (lf 3959808043) (lf 3959808043)) (lf 941365585509941392) (lf 3490127) (lf 1134993975838195742)))) (node (node (node (node (lf 1204359) (lf 1135002771931267118) (lf 1204359) (lf 1204359)) (node (lf 15906152589) (lf 1153025970828460092) (lf 15906152589) (lf 15906152589)) (lf 48934106488855) (lf 3211625)) (node (node (lf 81604190059559036492267526) (lf 102261427273786) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 3825639465) (lf 1585320401457315920) (lf 954862085975212084)) (node (node (lf 12416458905) (lf 720657313635139596) (lf 12416458905) (lf 12416458905)) (lf 1597507) (lf 16040714415) (lf 810734797835190300)) (node (node (lf 88521290481808) (lf 999887088273571862) (lf 88521290481808) (lf 88521290481808)) (lf 1062963875027697860) (lf 3162391) (lf 116554273030172))) (node (node (node (lf 1351813) (lf 98963563429940) (lf 1351813) (lf 1351813)) (node (lf 97318524510351) (lf 8191327260602071187536) (lf 97318524510351) (lf 97318524510351)) (lf 6376087579) (lf 3391869)) (node (node (lf 5436219409) (lf 112158642667596) (lf 5436219409) (lf 5436219409)) (lf 103366643761306) (lf 13208364209366475784230) (lf 8926396470)) (node (node (lf 102264984453258) (lf 1153024868095590412) (lf 102264984453258) (lf 102264984453258)) (lf 1630279) (lf 2105561) (lf 95663283355676)) (node (node (lf 88858040197222780681601030) (lf 1153024869035114522) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114912858300559) (lf 3260711) (lf 125351037239324))) (node (node (node (lf 1384583) (lf 8456421430) (lf 1384583) (lf 1384583)) (lf 8781505959233624260750) (lf 8389402701) (lf 98965106622492)) (node (node (lf 10403094675) (lf 1135023662652194900) (lf 10403094675) (lf 10403094675)) (lf 16980091061) (lf 811051) (lf 113258758275150)) (node (node (lf 52228882915343) (lf 140748226936846) (lf 52228882915343) (lf 52228882915343)) (lf 7047028805) (lf 140754468831420) (lf 98963563118620)) (node (node (lf 7046897705) (lf 999907979665588294) (lf 7046897705) (lf 7046897705)) (lf 8781650092566125297806) (lf 3522881) (lf 86867861487646))) (node (node (node (lf 1812062219) (lf 927843783860142138) (lf 1812062219) (lf 1812062219)) (lf 103916265447573) (lf 52232909938767) (lf 9060728860)) (node (node (lf 84023517546408279848181766) (lf 138546787385434) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 69823216672815) (lf 16980484325) (lf 9060614234)) (node (node (lf 105014032031895) (lf 855771900063236116) (lf 105014032031895) (lf 105014032031895)) (lf 6107553867) (lf 3227913) (lf 102261024309276)) (node (node (lf 1400971) (lf 1153025969352065062) (lf 1400971) (lf 1400971)) (lf 5839167571) (lf 3178841) (lf 86869875097630)))) (node (node (node (node (lf 1335435) (lf 98962489393204) (lf 1335435) (lf 1335435)) (node (lf 1062946280492531852) (lf 1153040264479834172) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 1777753) (lf 3441009)) (node (node (lf 113810124972175) (lf 1135009369135480890) (lf 113810124972175) (lf 113810124972175)) (lf 12416622745) (lf 57731139018789) (lf 1026919680013271092)) (node (node (lf 32437673631771) (lf 1153006176397639692) (lf 32437673631771) (lf 32437673631771)) (lf 13624729795) (lf 13577312605488510795824) (lf 927828389891653660)) (node (node (lf 11208532131) (lf 1153022669743390742) (lf 11208532131) (lf 11208532131)) (lf 1062962225558880396) (lf 3293463) (lf 6040502300))) (node (node (node (lf 319495) (lf 98964503003188) (lf 319495) (lf 319495)) (lf 105015240155279) (lf 6510305365) (lf 3539325)) (node (node (lf 14026940559) (lf 113257214558286) (lf 14026940559) (lf 14026940559)) (lf 4094124061) (lf 13282160193960214593576) (lf 1026922978548154426)) (node (node (lf 33537051025421) (lf 1153043559793541132) (lf 33537051025421) (lf 33537051025421)) (lf 98531217821735768226848774) (lf 17248887001) (lf 95665028186140)) (node (node (lf 95668787273862) (lf 999895885037682736) (lf 95668787273862) (lf 95668787273862)) (lf 131406606508239) (lf 3424567) (lf 8456503324))) (node (node (node (lf 1384581) (lf 138546787336246) (lf 1384581) (lf 1384581)) (lf 7583703057) (lf 8389304349) (lf 102258473926663)) (node (node (lf 83418980732527781374738436) (lf 7516930134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228341807) (lf 1941707) (lf 6040502277)) (node (node (lf 52231030431767) (lf 8191183109130111352846) (lf 52231030431767) (lf 52231030431767)) (lf 13490512069) (lf 1720444884832075870) (lf 112155286749212)) (node (node (lf 15637749927) (lf 999917875270238296) (lf 15637749927) (lf 15637749927)) (lf 53331750412365) (lf 3293509) (lf 837756400565698590))) (node (node (node (lf 13624254603) (lf 954865382027067450) (lf 13624254603) (lf 13624254603)) (lf 103366442524820) (lf 69825364451359) (lf 1134993976576671774)) (node (node (lf 1677910037) (lf 7517028442) (lf 1677910037) (lf 1677910037)) (lf 12819316894) (lf 2072813) (lf 125353251864672)) (node (node (lf 105014031999119) (lf 1153018271562596372) (lf 105014031999119) (lf 105014031999119)) (lf 13758980235) (lf 3244301) (lf 1135009369000722460)) (node (node (lf 12550758539) (lf 1153029268558086192) (lf 12550758539) (lf 12550758539)) (lf 5704933445) (lf 3359067) (lf 95665967775790))))) (node (node (node (node (node (lf 286731) (lf 95663954772014) (lf 286731) (lf 286731)) (node (lf 12684976269) (lf 1153049059767681072) (lf 12684976269) (lf 12684976269)) (lf 14497259716) (lf 3375457)) (node (node (lf 9887580933094851559428) (lf 102261024571450) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 31339772698647) (lf 1826974) (lf 837765197128482862)) (node (node (lf 10268893333) (lf 1135032458745249888) (lf 10268893333) (lf 10268893333)) (lf 4228325425) (lf 7584211023) (lf 125353251962980)) (node (node (lf 8191210140627843104918) (lf 1153025968144105492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436448781) (lf 3244303) (lf 112156629106716))) (node (node (node (lf 7158066364012550996100) (lf 927840485325258804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 1153040264614051902) (lf 34637904994343) (lf 34637904994343)) (lf 53332287332377) (lf 3424627)) (node (node (lf 7600842271574581174406) (lf 112156629221452) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 94905178124558541550665754) (lf 129757943210180) (lf 112159112134710)) (node (node (lf 85232590831888008332066826) (lf 972865489838211084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 117111747289283) (lf 8389566565) (lf 1134993975837704220)) (node (node (lf 10773348921001831055364) (lf 792721505682587674) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 52232238784527) (lf 3490079) (lf 138546787303452))) (node (node (node (lf 1630343) (lf 112156226453558) (lf 1630343) (lf 1630343)) (lf 131403384938639) (lf 8389353557) (lf 3473791)) (node (node (lf 14027071633) (lf 113257214640206) (lf 14027071633) (lf 14027071633)) (lf 4094074909) (lf 893027) (lf 112159112249420)) (node (node (lf 4093878293) (lf 720660612304289806) (lf 4093878293) (lf 4093878293)) (lf 1646665) (lf 1024123) (lf 918833285130780700)) (node (node (lf 3825541159) (lf 999902482107449404) (lf 3825541159) (lf 3825541159)) (lf 122609439694991) (lf 3440955) (lf 8456634396))) (node (node (node (lf 1384601) (lf 8456634422) (lf 1384601) (lf 1384601)) (lf 3959857203) (lf 69825498701915) (lf 9060483100)) (node (node (lf 954846693886673028) (lf 138546787385430) (lf 954846693886673028) (lf 954846693886673028)) (lf 8523341879) (lf 130857723052202) (lf 8926396502)) (node (node (lf 122606352326811) (lf 8191327224318187470862) (lf 122606352326811) (lf 122606352326811)) (lf 14564270277) (lf 3195139) (lf 6442893340)) (node (node (lf 15637815465) (lf 1153018272636338212) (lf 15637815465) (lf 15637815465)) (lf 114912858316945) (lf 3342663) (lf 86869875015710)))) (node (node (node (node (lf 1138821) (lf 95665028546606) (lf 1138821) (lf 1138821)) (node (lf 12685025421) (lf 8560172056890246201400) (lf 12685025421) (lf 12685025421)) (lf 52232775721043) (lf 3457381)) (node (node (lf 13758505101) (lf 1135009369000984634) (lf 13758505101) (lf 13758505101)) (lf 1515577) (lf 6510338129) (lf 1026916381478387758)) (node (node (lf 10805780629) (lf 8456634464) (lf 10805780629) (lf 10805780629)) (lf 175926021685304) (lf 7449927727) (lf 8926511216)) (node (node (lf 88521290481808) (lf 828750302433181718) (lf 88521290481808) (lf 88521290481808)) (lf 130306155323589) (lf 3195157) (lf 1135020364117164060))) (node (node (node (lf 565253) (lf 98964502921268) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1153035867104346182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14564368585) (lf 3187075)) (node (node (lf 5435957263) (lf 112157703012428) (lf 5435957263) (lf 5435957263)) (lf 104466222637226) (lf 57731273252903) (lf 8926216246)) (node (node (lf 86871821664394) (lf 1153018271025725452) (lf 86871821664394) (lf 86871821664394)) (lf 7822338331541218279556) (lf 7852564533) (lf 837765192095219740)) (node (node (lf 8412526037914533249156) (lf 999887088542007322) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 100949364644900102929432590) (lf 3309861) (lf 7516930076))) (node (node (node (lf 79791760605869320014184452) (lf 116554675683382) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 8781442908838841073806) (lf 8389353501) (lf 95666437472284)) (node (node (lf 1812111379) (lf 1135023662652145748) (lf 1812111379) (lf 1812111379)) (lf 12685107381) (lf 909411) (lf 112159112544332)) (node (node (lf 34636696870935) (lf 936836692953399310) (lf 34636696870935) (lf 34636696870935)) (lf 7047028807) (lf 2072701) (lf 98962489376796)) (node (node (lf 7046766629) (lf 999903581619077182) (lf 7046766629) (lf 7046766629)) (lf 131406606491791) (lf 3375425) (lf 810734802801426462))) (node (node (node (lf 1138699) (lf 918836585008037946) (lf 1138699) (lf 1138699)) (lf 33538930286629) (lf 53332690001951) (lf 138547391594524)) (node (node (lf 84022336846697872777953286) (lf 125351037239386) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 7584194637) (lf 125353251864666)) (node (node (lf 105014166282383) (lf 738678309751390228) (lf 105014166282383) (lf 105014166282383)) (lf 15638143177) (lf 3383707) (lf 918836583665713180)) (node (node (lf 1433771) (lf 1153018272770555942) (lf 1433771) (lf 1433771)) (lf 114912791199888) (lf 3178833) (lf 86869875048478)))) (node (node (node (node (lf 1335431) (lf 95665968119854) (lf 1335431) (lf 1335431)) (node (lf 15906349197) (lf 1153029269363392572) (lf 15906349197) (lf 15906349197)) (lf 52232641372183) (lf 3391851)) (node (node (lf 81605370651179753903570950) (lf 102262098362426) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825639449) (lf 827491) (lf 98962086723589)) (node (node (lf 14563942553) (lf 8191020978444014092300) (lf 14563942553) (lf 14563942553)) (lf 4765294659) (lf 62129454063665) (lf 86865042718748)) (node (node (lf 10805772432) (lf 140748227002390) (lf 10805772432) (lf 10805772432)) (lf 936861435992506508) (lf 3211543) (lf 116554675683356))) (node (node (node (lf 1613957) (lf 1135006070466101300) (lf 1613957) (lf 1613957)) (node (lf 105015240155303) (lf 1153043564356943952) (lf 105015240155303) (lf 105015240155303)) (lf 6107586587) (lf 3416479)) (node (node (lf 9731956877) (lf 1135019264740130892) (lf 9731956877) (lf 9731956877)) (lf 104466155389082) (lf 1908841) (lf 138547391594550)) (node (node (lf 15944730714125) (lf 1153025967607234572) (lf 15944730714125) (lf 15944730714125)) (lf 56630687948871) (lf 2105529) (lf 95663551791132)) (node (node (lf 88859811084653856798556166) (lf 999889287967916068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122609573945543) (lf 3408175) (lf 6845890588))) (node (node (node (lf 1646727) (lf 6443188278) (lf 1646727) (lf 1646727)) (lf 1450033) (lf 6510190621) (lf 8925921308)) (node (node (lf 10403111059) (lf 116556689047636) (lf 10403111059) (lf 10403111059)) (lf 138551150198964) (lf 614443) (lf 113258758389838)) (node (node (lf 52231030431771) (lf 8191093037137563779086) (lf 52231030431771) (lf 52231030431771)) (lf 5973352521) (lf 17181941948) (lf 1135006070465789980)) (node (node (lf 11342766245) (lf 972891879459455056) (lf 11342766245) (lf 11342766245)) (lf 8781650092566125265038) (lf 3547567) (lf 86869874753566))) (node (node (node (lf 9597722763) (lf 927843784262795322) (lf 9597722763) (lf 9597722763)) (lf 101716973625493) (lf 69825364451415) (lf 810734803405406238)) (node (node (lf 711652314142883974) (lf 8456503386) (lf 711652314142883974) (lf 711652314142883974)) (lf 69823216672799) (lf 15906676941) (lf 138547391594586)) (node (node (lf 105014032031887) (lf 999887088139354132) (lf 105014032031887) (lf 105014032031887)) (lf 5302214667) (lf 3260681) (lf 1026922976333217820)) (node (node (lf 11745452195) (lf 1153022671488221232) (lf 11745452195) (lf 11745452195)) (lf 6107603027) (lf 3211609) (lf 810743596478529582)))) (node (node (node (node (lf 1597579) (lf 837768492777685044) (lf 1597579) (lf 1597579)) (node (lf 1062952877965000844) (lf 1153043563014766652) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 53332287348821) (lf 3457393)) (node (node (lf 113811198828687) (lf 927853681880711244) (lf 113811198828687) (lf 113811198828687)) (lf 101716906541208) (lf 107598678076773038304280644) (lf 98964972896308)) (node (node (lf 50029859676187) (lf 738678309214519308) (lf 50029859676187) (lf 50029859676187)) (lf 111063963566275) (lf 958515) (lf 86867458637852)) (node (node (lf 11476967587) (lf 1153024868766679062) (lf 11476967587) (lf 11476967587)) (lf 1062963875027648652) (lf 3326231) (lf 6443155484))) (node (node (node (lf 581639) (lf 102260353220662) (lf 581639) (lf 581639)) (lf 131404458762415) (lf 6510305357) (lf 3359103)) (node (node (lf 10805715085) (lf 113258154082382) (lf 10805715085) (lf 10805715085)) (lf 8389107771) (lf 15638241481) (lf 102263507779642)) (node (node (lf 1946378253) (lf 8191020979543525720078) (lf 1946378253) (lf 1946378253)) (lf 927851487757353094) (lf 17248886969) (lf 1135002771930857500)) (node (node (lf 95668720124038) (lf 140749300826160) (lf 95668720124038) (lf 95668720124038)) (lf 122609573945487) (lf 3277113) (lf 1135032458745249820))) (node (node (node (lf 1646725) (lf 125351037239350) (lf 1646725) (lf 1646725)) (lf 11879702697) (lf 8389238813) (lf 102263641554972)) (node (node (lf 83418980840614172431630340) (lf 138546787336278) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4228341791) (lf 1941675) (lf 8926216278)) (node (node (lf 10551960982613777399830) (lf 1153024868229808142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14027399367) (lf 1720444884832075838) (lf 113254932594716)) (node (node (lf 11879653541) (lf 140751985180760) (lf 11879653541) (lf 11879653541)) (lf 62127843434573) (lf 3342661) (lf 954849988461625374))) (node (node (node (lf 10403045515) (lf 102260621885498) (lf 10403045515) (lf 10403045515)) (lf 101167217803412) (lf 69825364418639) (lf 86870345105438)) (node (node (lf 3825410071) (lf 8456552538) (lf 3825410071) (lf 3825410071)) (lf 105015844126878) (lf 1941709) (lf 8926314592)) (node (node (lf 122606218043535) (lf 8560117993903508357140) (lf 122606218043535) (lf 122606218043535)) (lf 13893198019) (lf 3260685) (lf 102263037575196)) (node (node (lf 11879669925) (lf 1153030368069730352) (lf 11879669925) (lf 11879669925)) (lf 5973385237) (lf 3391835) (lf 837765194645454894))))) (node (node (node (node (node (lf 548875) (lf 95663954804782) (lf 548875) (lf 548875)) (node (lf 12685025445) (lf 1153024871048380472) (lf 12685025445) (lf 12685025445)) (lf 118761551593620) (lf 3514795)) (node (node (lf 81000833945388945089052676) (lf 1026922976333479994) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 34638307581975) (lf 14966964382) (lf 95666572017710)) (node (node (lf 10805780631) (lf 125352782102624) (lf 10805780631) (lf 10805780631)) (lf 4094107697) (lf 7584210991) (lf 1135032459349426276)) (node (node (lf 8191210140627843072142) (lf 8560172037099036901396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5167947789) (lf 3260687) (lf 1135019264605519900))) (node (node (node (lf 106501) (lf 954862083492184116) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1153043563148984382) (lf 26941189316623) (lf 26941189316623)) (lf 103971162662587912732344344) (lf 3539315)) (node (node (lf 1187857) (lf 112157702963276) (lf 1187857) (lf 1187857)) (lf 94905178124558541550600218) (lf 129757943210148) (lf 116557158711350)) (node (node (lf 102815008776339) (lf 999887087602483212) (lf 102815008776339) (lf 102815008776339)) (lf 117111747322053) (lf 8389566549) (lf 86869874556956)) (node (node (lf 10773348927599102173188) (lf 828750302701617178) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 52232104501263) (lf 3178789) (lf 8456421404))) (node (node (node (lf 335889) (lf 1135019264605519926) (lf 335889) (lf 335889)) (lf 131404458745999) (lf 6107602973) (lf 3506559)) (node (node (lf 14027202705) (lf 113258154164302) (lf 14027202705) (lf 14027202705)) (lf 8389107765) (lf 1007725) (lf 112159112298572)) (node (node (lf 4093878285) (lf 828750301896310798) (lf 4093878285) (lf 4093878285)) (lf 4899528773) (lf 1040507) (lf 927840484519739420)) (node (node (lf 7046766631) (lf 140750106132540) (lf 7046766631) (lf 7046766631)) (lf 131406606491847) (lf 3506491) (lf 138546921832476))) (node (node (node (lf 1646745) (lf 138546921832502) (lf 1646745) (lf 1646745)) (lf 3959873587) (lf 53332690034719) (lf 8926314524)) (node (node (lf 954862087250813060) (lf 8456503382) (lf 954862087250813060) (lf 954862087250813060)) (lf 8523341871) (lf 1941613) (lf 9060728918)) (node (node (lf 88521357582479) (lf 1153043559927758862) (lf 88521357582479) (lf 88521357582479)) (lf 15638012101) (lf 3416479) (lf 125351036895260)) (node (node (lf 15637881001) (lf 1153024869706203172) (lf 15637881001) (lf 15637881001)) (lf 114912791199944) (lf 3440975) (lf 86867861782558)))) (node (node (node (node (lf 1204357) (lf 95665968070702) (lf 1204357) (lf 1204357)) (node (lf 15906250893) (lf 8191291218610912624696) (lf 15906250893) (lf 15906250893)) (lf 52232775721031) (lf 3424615)) (node (node (lf 918813498284261508) (lf 102263037837370) (lf 918813498284261508) (lf 918813498284261508)) (lf 3825655861) (lf 53332690018385) (lf 95666438127662)) (node (node (lf 12416393365) (lf 138546921832544) (lf 12416393365) (lf 12416393365)) (lf 175926021685296) (lf 8523735119) (lf 9060728944)) (node (node (lf 10805821592) (lf 846764700942696470) (lf 10805821592) (lf 10805821592)) (lf 114912724033677) (lf 3227925) (lf 113258154016796))) (node (node (node (lf 1155205) (lf 98962489688116) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 8191327255104513048646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14564368537) (lf 3219847)) (node (node (lf 3288473613) (lf 1135019264605683788) (lf 3288473613) (lf 3288473613)) (lf 104466222637210) (lf 13208364209916567371846) (lf 6040240135)) (node (node (lf 102265185853586) (lf 8191183108030599725068) (lf 102265185853586) (lf 102265185853586)) (lf 8412634141899923931268) (lf 7852433461) (lf 918829986595848220)) (node (node (lf 1368103) (lf 140748227035162) (lf 1368103) (lf 1368103)) (lf 114912858300615) (lf 3162407) (lf 138546787336220))) (node (node (node (lf 1187975) (lf 6040502326) (lf 1187975) (lf 1187975)) (lf 8781505959783715651726) (lf 8389402709) (lf 95666571690012)) (node (node (lf 1812127763) (lf 116556688998484) (lf 1812127763) (lf 1812127763)) (lf 139100906021045) (lf 909387) (lf 113258758062158)) (node (node (lf 52228882915351) (lf 972865489972428814) (lf 52228882915351) (lf 52228882915351)) (lf 5436416069) (lf 14020088513050675347516) (lf 1026919677798285340)) (node (node (lf 3825606697) (lf 140750240350270) (lf 3825606697) (lf 3825606697)) (lf 8191291231262545068174) (lf 3408193) (lf 837756396002263070))) (node (node (node (lf 1006739467) (lf 918836586081779770) (lf 1006739467) (lf 1006739467)) (lf 31339638464533) (lf 69825498701903) (lf 138547525812252)) (node (node (lf 84023517438318590189256710) (lf 6845890650) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705583) (lf 8389501029) (lf 125353386082394)) (node (node (lf 122606352326799) (lf 792721505279934484) (lf 122606352326799) (lf 122606352326799)) (lf 1663051) (lf 3178761) (lf 102260353220636)) (node (node (lf 1400995) (lf 1153022670817132582) (lf 1400995) (lf 1400995)) (lf 114912791167120) (lf 3424599) (lf 86868935573534)))) (node (node (node (node (lf 1597575) (lf 95665028644910) (lf 1597575) (lf 1597575)) (node (lf 846773498378748044) (lf 1153030368875036732) (lf 846773498378748044) (lf 846773498378748044)) (lf 12617996333166656897094) (lf 3285391)) (node (node (lf 81605370723245044522893318) (lf 1135009369001033786) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 11511025036863824265240) (lf 843875) (lf 98964972716084)) (node (node (lf 14564139161) (lf 1153002877862707212) (lf 14564139161) (lf 14564139161)) (lf 13356277955) (lf 13577312605488510992464) (lf 837756396002066460)) (node (node (lf 1335331) (lf 1153012774138593302) (lf 1335331) (lf 1335331)) (lf 8707800064226900869260) (lf 3227927) (lf 1135023662652096540))) (node (node (node (lf 122887) (lf 98964502954036) (lf 122887) (lf 122887)) (node (lf 97318524477583) (lf 1153049062854688862) (lf 97318524477583) (lf 97318524477583)) (lf 6107521051) (lf 3441021)) (node (node (lf 10805715087) (lf 113255738163278) (lf 10805715087) (lf 10805715087)) (lf 1548349) (lf 62129454243941) (lf 918836587491065914)) (node (node (lf 33537051025429) (lf 1153029266142167052) (lf 33537051025429) (lf 33537051025429)) (lf 98530627489893313900199942) (lf 1908953) (lf 95663954444316)) (node (node (lf 783718705347707014) (lf 999890387479543846) (lf 783718705347707014) (lf 783718705347707014)) (lf 131405666967751) (lf 3440943) (lf 7516979228))) (node (node (node (lf 1187973) (lf 125351037190198) (lf 1187973) (lf 1187973)) (lf 7583703087) (lf 8389402653) (lf 9060139036)) (node (node (lf 46732801187861) (lf 6443188310) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 109412288176133264657432618) (lf 116557158940756)) (node (node (lf 34636696838159) (lf 1153012773601722382) (lf 34636696838159) (lf 34636696838159)) (lf 7047094345) (lf 140754468831420) (lf 98964502642716)) (node (node (lf 11879653543) (lf 999913477223727184) (lf 11879653543) (lf 11879653543)) (lf 8781650092016033906830) (lf 3227973) (lf 837756398149779486))) (node (node (node (lf 10403029131) (lf 927843785336537146) (lf 10403029131) (lf 10403029131)) (lf 103915996881045) (lf 52232909938719) (lf 86870479028254)) (node (node (lf 83573018345606) (lf 125351842578522) (lf 83573018345606) (lf 83573018345606)) (lf 105015911243935) (lf 1941733) (lf 138547525812314)) (node (node (lf 122606218076303) (lf 140748226986004) (lf 122606218076303) (lf 122606218076303)) (lf 13893214411) (lf 3326217) (lf 102261426962460)) (node (node (lf 12550791339) (lf 1153024870511509552) (lf 12550791339) (lf 12550791339)) (lf 6107619411) (lf 3277145) (lf 837765192095285294)))) (node (node (node (node (lf 1335443) (lf 837768493180338228) (lf 1335443) (lf 1335443)) (node (lf 1062952877562298508) (lf 1153049060572987452) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 53332287348809) (lf 3482023)) (node (node (lf 6420178585566483398790) (lf 954875277229064268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1531963) (lf 107598678076773038304280612) (lf 1135006071070359604)) (node (node (lf 50031738724379) (lf 846764700271607820) (lf 50031738724379) (lf 50031738724379)) (lf 97926090784102505085681668) (lf 811059) (lf 86867861291036)) (node (node (lf 11476983971) (lf 1153025968278323222) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 3162395) (lf 125351037157404))) (node (node (node (lf 1171591) (lf 102261024309302) (lf 1171591) (lf 1171591)) (lf 131403519221903) (lf 8389402715) (lf 3383707)) (node (node (lf 11879456909) (lf 113256140849230) (lf 11879456909) (lf 11879456909)) (lf 33539064504349) (lf 15638241449) (lf 1135009369605242938)) (node (node (lf 4093878299) (lf 720658413281001486) (lf 4093878299) (lf 4093878299)) (lf 109964519030918) (lf 17248755897) (lf 95665967710236)) (node (node (lf 1384489) (lf 999900283084193848) (lf 1384489) (lf 1384489)) (lf 131405666967695) (lf 3309881) (lf 7517028380))) (node (node (node (lf 1253521) (lf 7516979254) (lf 1253521) (lf 1253521)) (lf 11879702673) (lf 1826911) (lf 113258757996572)) (node (node (lf 117108257235091) (lf 8456454230) (lf 117108257235091) (lf 117108257235091)) (lf 8523341883) (lf 1958091) (lf 6040502279)) (node (node (lf 88521357615255) (lf 1153025967741452302) (lf 88521357615255) (lf 88521357615255)) (lf 14564270279) (lf 1720444884831944766) (lf 116553870131228)) (node (node (lf 12416524453) (lf 1044957170078908510) (lf 12416524453) (lf 12416524453)) (lf 62128917192783) (lf 3211591) (lf 954849988864278558))) (node (node (node (lf 13624270987) (lf 102261024538682) (lf 13624270987) (lf 13624270987)) (lf 103366241058964) (lf 69825364418591) (lf 86870479323166)) (node (node (lf 5972893719) (lf 138546787516506) (lf 5972893719) (lf 5972893719)) (lf 12819218590) (lf 1957999) (lf 8926396512)) (node (node (lf 122608365592719) (lf 1153022669609173012) (lf 122608365592719) (lf 122608365592719)) (lf 1679437) (lf 3326221) (lf 954875276826345500)) (node (node (lf 12685025451) (lf 1153035865627951152) (lf 12685025451) (lf 12685025451)) (lf 48933972254741) (lf 3490139) (lf 837765196658720814))))) (node (node (node (node (node (lf 286739) (lf 1026916379263713326) (lf 286739) (lf 286739)) (node (lf 11879620749) (lf 8191210153817619808312) (lf 11879620749) (lf 11879620749)) (lf 14497259668) (lf 3375461)) (node (node (lf 9887797105876965343236) (lf 102261427224634) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 11437260579666835947558) (lf 14966964382) (lf 95666437832750)) (node (node (lf 12416393367) (lf 7517028448) (lf 12416393367) (lf 12416393367)) (lf 1441185969646010416) (lf 8523735143) (lf 125353252077668)) (node (node (lf 8191210140077751713934) (lf 1153043560330412052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912724082885) (lf 3326223) (lf 112158642372636))) (node (node (node (lf 172037) (lf 98962087002164) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 1153035866970128452) (lf 34637904994319) (lf 34637904994319)) (lf 12691760790363645214744) (lf 3252619)) (node (node (lf 1140973581) (lf 1135019264605634636) (lf 1140973581) (lf 1140973581)) (lf 94905178124557991190806554) (lf 1062977070777794724) (lf 8926183478)) (node (node (lf 102815008776331) (lf 140748226920460) (lf 102815008776331) (lf 102815008776331)) (lf 125907840344261) (lf 8389566517) (lf 810743593928343580)) (node (node (lf 15369281699) (lf 846764701211131930) (lf 15369281699) (lf 15369281699)) (lf 100949364644900102929465414) (lf 3195173) (lf 6443188252))) (node (node (node (lf 598033) (lf 113255738097718) (lf 598033) (lf 598033)) (lf 7010555477762724118670) (lf 8389353549) (lf 3539327)) (node (node (lf 1204243) (lf 113258154295374) (lf 1204243) (lf 1204243)) (lf 8389107741) (lf 893003) (lf 1026932874152804428)) (node (node (lf 1302559) (lf 846764700405825550) (lf 1302559) (lf 1302559)) (lf 5436416071) (lf 1007707) (lf 98961818288156)) (node (node (lf 3288670245) (lf 936853186835775550) (lf 3288670245) (lf 3288670245)) (lf 122609439662223) (lf 3522875) (lf 6862999530218191224862))) (node (node (node (lf 1646761) (lf 7600977394952135344186) (lf 1646761) (lf 1646761)) (lf 1482805) (lf 53332690001999) (lf 9060532252)) (node (node (lf 1237015) (lf 125352782102614) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 7584194661) (lf 8926265434)) (node (node (lf 105014166282391) (lf 720660612706942996) (lf 105014166282391) (lf 105014166282391)) (lf 14564335817) (lf 3514795) (lf 138546787041308)) (node (node (lf 1400875) (lf 8191210142822503530532) (lf 1400875) (lf 1400875)) (lf 941365585509941392) (lf 3457359) (lf 86868935524382)))) (node (node (node (node (lf 1138823) (lf 95665028595758) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 1153043562746331192) (lf 12684927117) (lf 12684927117)) (lf 52232775720983) (lf 3457383)) (node (node (lf 1171471) (lf 1026922976333529146) (lf 1171471) (lf 1171471)) (lf 31339772813353) (lf 6510288977) (lf 837768495663366196)) (node (node (lf 14563877013) (lf 1152999579327774732) (lf 14563877013) (lf 14563877013)) (lf 175926021652528) (lf 8523735087) (lf 138547391611004)) (node (node (lf 10805821584) (lf 855771900197453846) (lf 10805821584) (lf 10805821584)) (lf 130306155323533) (lf 3277077) (lf 116554004594716))) (node (node (node (lf 1220741) (lf 98962892341300) (lf 1220741) (lf 1220741)) (node (lf 97318524510375) (lf 1153043563685855302) (lf 97318524510375) (lf 97318524510375)) (lf 119311240331416) (lf 3375485)) (node (node (lf 5435957261) (lf 112158642536524) (lf 5435957261) (lf 5435957261)) (lf 855787295844155546) (lf 13208364209916567371814) (lf 125353251864630)) (node (node (lf 102265185853578) (lf 1153022669072302092) (lf 102265185853578) (lf 102265185853578)) (lf 8412670170696942895236) (lf 2105577) (lf 954858784151683100)) (node (node (lf 56628540203047) (lf 1153018271965249562) (lf 56628540203047) (lf 56628540203047)) (lf 122609573945547) (lf 3227943) (lf 8456454172))) (node (node (node (lf 1253511) (lf 7516897334) (lf 1253511) (lf 1253511)) (lf 8781505959783715618958) (lf 6510256157) (lf 98964972404764)) (node (node (lf 10134659219) (lf 116555749523540) (lf 10134659219) (lf 10134659219)) (lf 16980091067) (lf 909355) (lf 113258624057422)) (node (node (lf 34636696870927) (lf 999887087736700942) (lf 34636696870927) (lf 34636696870927)) (lf 5973286981) (lf 17181941996) (lf 98962892029980)) (node (node (lf 7046832169) (lf 999906880153960516) (lf 7046832169) (lf 7046832169)) (lf 8781587041621250719886) (lf 3473729) (lf 86867458834462))) (node (node (node (lf 1812045835) (lf 9298077849736501100602) (lf 1812045835) (lf 1812045835)) (lf 33538661720085) (lf 69825498701855) (lf 8926511132)) (node (node (lf 84023517546404981246148614) (lf 7516979290) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 69823216705567) (lf 8389501005) (lf 8926396506)) (node (node (lf 122608365609119) (lf 846764700808478740) (lf 122608365609119) (lf 122608365609119)) (lf 6107537483) (lf 3211529) (lf 102260621656092)) (node (node (lf 1532075) (lf 1153024869840420902) (lf 1532075) (lf 1532075)) (lf 114912656949392) (lf 3490135) (lf 1134993975838244894)))) (node (node (node (node (lf 1204363) (lf 98962086740020) (lf 1204363) (lf 1204363)) (node (lf 1062952877965000868) (lf 1153035866433257532) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 12617996333166656897046) (lf 3375473)) (node (node (lf 96217938927759) (lf 102263037886522) (lf 96217938927759) (lf 96217938927759)) (lf 12416622761) (lf 1876069) (lf 98962086723591)) (node (node (lf 1269787) (lf 720660612170072076) (lf 1269787) (lf 1269787)) (lf 13624713411) (lf 13577312605488510992432) (lf 918821190502694940)) (node (node (lf 2617548835) (lf 1153018271696814102) (lf 2617548835) (lf 2617548835)) (lf 1062963875027697804) (lf 3277079) (lf 116556688949276))) (node (node (node (lf 188423) (lf 1135006070466150452) (lf 188423) (lf 188423)) (lf 131403519221927) (lf 104576584825607806998102042) (lf 3473789)) (node (node (lf 11879456911) (lf 113256140816462) (lf 11879456911) (lf 11879456911)) (lf 4094124085) (lf 57731273498665) (lf 954865384510095418)) (node (node (lf 1946378261) (lf 1153035863212032012) (lf 1946378261) (lf 1946378261)) (lf 98531217821732469624815622) (lf 1777849) (lf 1026916379263352860)) (node (node (lf 92370185240710) (lf 140748629737510) (lf 92370185240710) (lf 92370185240710)) (lf 114912858267791) (lf 3457327) (lf 138546787385372))) (node (node (node (lf 1253509) (lf 7516930102) (lf 1253509) (lf 1253509)) (lf 7583703081) (lf 8389304397) (lf 102263507337244)) (node (node (lf 83417800140907063963435012) (lf 125351037190230) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228341815) (lf 1958125) (lf 1135023663256404052)) (node (node (lf 52228882882575) (lf 1153018271159943182) (lf 52228882882575) (lf 52228882882575)) (lf 7047159881) (lf 16980476092) (lf 102258474139676)) (node (node (lf 12416524455) (lf 140751448309840) (lf 12416524455) (lf 12416524455)) (lf 1712209) (lf 3260741) (lf 837756398552432670))) (node (node (node (lf 11476770955) (lf 954865381624414266) (lf 11476770955) (lf 11476770955)) (lf 103366442524836) (lf 69825364451407) (lf 86870479208478)) (node (node (lf 86871620378758) (lf 125352782102618) (lf 86871620378758) (lf 86871620378758)) (lf 12819316910) (lf 16980484301) (lf 8926511194)) (node (node (lf 122608365592731) (lf 8560027921910960783380) (lf 122608365592731) (lf 122608365592731)) (lf 13758980291) (lf 3195149) (lf 102262098051100)) (node (node (lf 12550758563) (lf 1153025970023153712) (lf 12550758563) (lf 12550758563)) (lf 1744981) (lf 3342681) (lf 95663954509870)))) (node (node (node (node (lf 1597587) (lf 9297996781644673400884) (lf 1597587) (lf 1597587)) (node (lf 1062952877964951692) (lf 1153030369009254462) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 53332287348761) (lf 3359091)) (node (node (lf 7600770206283894702214) (lf 112156226535500) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 33539064422427) (lf 130307766132933) (lf 98964973010996)) (node (node (lf 50031738740763) (lf 855771899526365196) (lf 50031738740763) (lf 50031738740763)) (lf 97926681079912863791333380) (lf 679987) (lf 86868263944220)) (node (node (lf 1351717) (lf 8191246163922941165590) (lf 1351717) (lf 1351717)) (lf 52232238784583) (lf 3244315) (lf 6845808668))) (node (node (node (lf 1237127) (lf 1135009369000722486) (lf 1237127) (lf 1237127)) (lf 105015105904783) (lf 6510305309) (lf 3408255)) (node (node (lf 14026940557) (lf 113257214591054) (lf 14026940557) (lf 14026940557)) (lf 68723570860085) (lf 128108407095464) (lf 102263507894330)) (node (node (lf 33537050976269) (lf 8191029986742780477454) (lf 33537050976269) (lf 33537050976269)) (lf 113263121064070) (lf 15638143161) (lf 98959670804508)) (node (node (lf 2751782949) (lf 140749837697080) (lf 2751782949) (lf 2751782949)) (lf 122609439695047) (lf 3359035) (lf 138546787434524))) (node (node (node (lf 1384593) (lf 138546787385398) (lf 1384593) (lf 1384593)) (lf 97318457376912) (lf 53332690034775) (lf 9060401180)) (node (node (lf 117110136283283) (lf 125351037239382) (lf 117110136283283) (lf 117110136283283)) (lf 4228309039) (lf 1958059) (lf 8926265430)) (node (node (lf 88521357615247) (lf 1153030365788028942) (lf 88521357615247) (lf 88521357615247)) (lf 15638012103) (lf 14093884496544365527102) (lf 5771804700)) (node (node (lf 15637749925) (lf 140752387833950) (lf 15637749925) (lf 15637749925)) (lf 62128917192781) (lf 3227975) (lf 86867459096606))) (node (node (node (lf 11476885643) (lf 1135009369000951866) (lf 11476885643) (lf 11476885643)) (lf 34638441930791) (lf 105784551419033653416149022) (lf 95666437537838)) (node (node (lf 5972893717) (lf 8456634458) (lf 5972893717) (lf 5972893717)) (lf 4228358201) (lf 7584211047) (lf 138547525812320)) (node (node (lf 7010483411371519295630) (lf 1153024868632461332) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436448837) (lf 3162383) (lf 112155958018076)) (node (node (lf 11879669901) (lf 1153040263674527792) (lf 11879669901) (lf 11879669901)) (lf 5704818709) (lf 3244383) (lf 954858784554647598))))))
set_option maxRecDepth 524288 in
private def p16330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaaa567c18d139929ee53d854c959b0c5419d4a598a9a2a741514a57821a0a6a4c5c31d0b92012a193c4f3064e128a46bc6210c7d22de0fa82508c7b13c4251463380f602720f9c24d049e07cc0db462d835209da004c0090b01158e07785910ac518ae279863c8c5301ec04f462789e60ca4251462589ee153a30ec0c30315186e278854e8bcb17942f48414879b13741e64615862a0cf226ac54509a913160168a568987131426146138a86184a304c5491315181601b88b68c03078446b45f7821a2962152c5490549126e249849a81af009c06b44ad892a12b20d1c0290345068601481a0863f00ac18f431d80560c72190c02b0641021e0128086810700940414085804a0212077c03701dd03b601b80ec81e300dc07840eb806e03aa06dc02701b5024601a8090812700d40494095806a02520d9c039036506c601c81b0834b00a40d240d9804e036219bc03b066d0cd601d8334867300ec19c455d8a8a1572257c495095d175e30a85d68b6318542d845a98c2a16a22bdc6150af5161630a85848bc318542f045d58c4e17522d7c6270b5d165631385948b1b189c2c645df8c4e177a2f7c6050bdd168e30285a28bc7187430d45db8c5218222e4c5c90bb516b62e485f68b5717242f145758c0216aa004c62d001115be31585ac8a431894290404b8aea012a2b6c56f0095158e2b6804a8013158c004451f88f20bbc08f82a30a3e151415284d3099e2a3c2fdc63f0c6617ec21b42a18a920a82153c549054d0a8e2a482a2886f151c21b449d8926127218cc043063101f601e807c94e307545384a8b83de2a2a53fc51114fd2a1e2868a8694cf010c5334a69808629a252fc02f14bd29ae0ec8a6a94c300bc53041b5808206d20dbc041036d06ee02081ba867b010c19e434180860d0219dc04306750cfe021833e946f010c51b41b9808206e2046c02d0119038e01780e281c300bc07040a1807a028207ac03f01e903de01f80f6814700f4051409d807a027204fc03d013d03ce01f80f281cb00bc07241ab806206aa196c03306590cae019832a865f00cc1974acb807a2b2a564c54315912b2e05c83b100f90eb6125861f04310c661d6831880fb01f404f4ac98a8e15144804ac78226064a562c00f002204aa561c4950a162b0a55fcabf0ca52b0e0d784ae8c77150c31d4ac18a4613b42a6c5430a992afe22c86a4957b260c0a0893294e727944bf826d140928ee017803104f928e651c830a934b07a453a498b83d228ea4a2c28d131625140a489a48c771534539863a8bcf18742f34abb88e6156248ec91d0266269a55cc6390ad20c2255bc1ad04910c1e3628306850f098414682868d8b29342e5460d8c1a18a42f2460b8c3a182a361c6c3087a1b122b8c6270ae2012a55ac5f10b2318ac2c848d78222235a310c6330c42148245dc4110d99162e316858a916f03240764461916e117c2308463117522de45b88c508e2239245bc47308ee22da559c8bd08f62352558c8dd08ce2302557c46908da22d2556c90d11e211cc47145b98c5216e2555c52b0c4718a431185208aff18ac2bf45778c5a15da554c11311af030403446ed88c6235a375c6ed0dd601a2553c0c3032515ce02585730be92a960608aa38222064a550c0b900d12a7e51c8308825f0454034412d825e005c0964a498a1e29222afc54708c60b742af45ed818206422f4c6290bd9174e30285e889ab140423984d48b8f174c2e3460f8c3a183a31dc63b15012a76526862e94eb152416b8a749537058c0c644b1892a12c254cc33309592a5e25a85168b3b18ac2ce4a958ae6012a2dec6010b79105e1fa8416952714042ac46318a8615722b2c5650c612a4604d83d08c7b0ca41c845f98c7a17e2547c5450abd2a3603085cd80ca062a2adc30d0c6218cc2e642f18a1e1514178855a8bfb1514283855a89ab13542ac45678ace17f21bcc6330bf50dde1bc837700450fae1f585fa95170b3c27c8216951329e43204a8788f6156230bc18f0c2d2a1627d8a6495071404540c5450ab529fe04d81f505ea093253ec4f514c929ee539863a8b6b16d453cc6290c1912c619984b094ef02f412f4a498a8e07a4176811d149129d613282a08ab315142ac4a738c7a18ba2dbc61d0b6d15ce30a857294e3010411b81b494df03040c94a6d805e04340344a6b86be2972534c3bf06330c6419d4a67877e28da532c1ef09c529760208a5c94c701040eb806894c303440704a5f81a204340704a5d836e008419e4a5b86b60ecc1f649e193c2144c4eb4a5981a209cc0704a57811a295627d821694a70aa409445a78c5a169a30fc1d30c3d294608881908c3f01040cc81b68b7f0da4034456b8c5e15ac2df861f0542134429044c38986132429082a10c4618a42e148f980ba10ba3dec7bd11f1293e28883d4949b18f42df43eb8aca18fa1f2c3e500c20faa3dec43f0f79292e2a282ed0a1e07a4524c55f14820a92523c28d061529160c182390301180e2ca86270b051746323830d0ad315a42e8415b831e180a074c0e902b5290e0d48a3d865212a22e0c545147a15ac31786130b82159431f855c8c270a8c28d8612948318fc51fc6330b8128f62a2863b0ab928ee13182a08c270a94264854c8bd715fc31585ea89ab135431f86330c2528e62e5818f8c7a18ea0c6c18d00ba063a51bc3190681) (q (ReplayFast.packedGroup 6 0x1e9a0e9c19903a5093e12a8516848f093c26f8246845b14141164bfb89e2155a5fac2ab09b6155a5afc647151d168e31f8a3f15c10e4627d839081d311f4074449189ce2d7a0adca9302b61242074caf501d2168c322479597ea10e421f843d0f2928c63d388c908b223c2516c4e916b9258e4b18a31074228b25fcc1230b3a16225ccc0c917312fd65fa87b717ef110c3c94bf588961114468467d869a0c4c1cf867c965f03e45974bf380da2fca51ec4f314792de60318b7897e7029c0424bf18402138a23fc48b086211fa5f7c19703612fb6599808c97d700ac1a68a94801b0044006810f06ce01a25f4c35d00d12eee0388bba97cf0e0c5ac4be582d2062a5f1c3c702da2c6a2faca950bea10a22d5c5930b162c22025c5ab00952f86088829a97bf0e340464bdd828e062a195c1470319087e3b9857907ee02141be832a842b085426d821e97b7044c5d94bd982be2d5a5e7c133179d2f5e05d808c97ab0c541ac832a97a70d8c2174bd1815e0e040424bcf80de02125e6c34706692f2e0f280689793044c5d1c0b503212e6607c8ba31731034e0ae80d2978f01b40538092978b0d7419d4bc380e602cc046467d88260cd233dc67d0cf601a2262c07509890cb6006801100d1002e005800f00d10c5e18b832c931700ec189898a978309c452f407780ee01e42714bbf89420cb2197c365065d2ef6114809097770e840494bb982922ede1128090972f05245854773804e2e5a3a6c7730e9a0afc3dd4bb582e618ca596c0d11659021e0368381010d2ece01680bb00d12ec61d883bd09c52ebe15b82d90c112eb6171828d153e2a021e4c2d116690f061e083c909c52eae118823d09c52ea620880ec974f0f0c03e48f980c223e25d2c3c70c512e8e57f80d897430d641e38acc8b7f03142df40a1846a06d400c80a0973f01c40484217842e087405e808c973b0adc3b54b8197021ec25cdc0f9173303240754b97952a163c06c409d816601cc04e4b95806200b410e4b9380de020a5a4c06516912e460858192971f02dc11c825e971b003c026808c971701cc0504b738b2e03b2081c10316e52e26046801701c1194604c83d08c9f193c32880688c9b192c3268068970f10fc4444b8586c202fc1c683ee970718fc51f82a2907b0b7441e449b87f2126a5c0c7b3096a1ed25bfc2cf05f12ace2308ab28a9f13e42a7483d85c620f25bec11b11052dee0328063097d2de602f819296ef0da45bac0c507d92506239846310f921ee43d8469110500e601b8039128115ce2b9842494bb135c26d824c92ab109c2f085f4807300e44aa803b12be2dd40db801d14ba03d2084c10901e92dd601d895f00ce018c19e801f01e92dce06780e08baf175c2fa4a5d80ca018c52e4b71819e040c07a4b6f83ee0aaa5b6c4fb04392dae0878a6096d300fc01e818696cf03045634b6587ea10da54cc2c5158116862c285a094f729ec2ac4495892a2a625adc73516b61cec5b1c2cf16691cbe54084cf054114be29787348e5b0ccc543847b0c86179c1d3452f8a5e10ec399452f8e5a2d8c297872e96c71cb4292852d0e761c9c39bc4f705a2155a297cb5b0e7613dc2ab862505a21c9c29587370a5e189a5b0c4f7059e155a521c4b30c4d1ca6171872885e713ec52140e985e603a230ecb5b0896201225ec1130c39128e27983910732128c05f84bd097601a25afc4b509352d7629382bf0a992d6e22a843d0e65241e1948408894b13d425247bd8f7a241a5acc13b02922c7a5abc0730166023458d809d16ab0dd42888b448b0f16ac2c3449f87fa0e6e06480da87270e6c26c83928717127c1c5832c96a7007400c813096a30da41f74b4f8b56166a1e9c3fd06260c721e6c3cd07a5172617282d905be21022bec31d0b9215f25a6c0bf07d92bee0318afa800f03ac00381b096970d7c19f4b4980c2064a26ec4d709ba0e5a5a3c48d13f92d1627d8aea9687030c1f6806503252d065268b3f8b960c2a51ac51314692cf6033805f07d92cee4ef848b13ad2ce605d8ac6966f13a429382c50a992cd627c855696670e241c784e296630724014803701f62a521dbc3b701410cbe250832e965f032406c41d383a606d2596c40101c52cae02f84be965303440714b27819604cc06c4b2587660cea591c3b707d92c8603a808c963f01b404980850b0315dc2c04b1d80ba0fb206bc0d715fe03b21f3c05d07cd167e066812301da16542cf4b1b80e602cc04f4b198b96063c5404b178a3a2c565408b1394820a82588c44708961e0a587c2f701360be2586c46908e623aa585c07101252c261fd80d891cf07a4116461586b2185246fc19703411bb647386ed11bd2b4e1588ad305592c1e08780e4855f07bc1574b0584a6092a581c10501ed028e05a80a29603035c57fc58b0b2504ae03a812a80f701ec09549498292252257ec263056e0a8a57dc05d04bd2bde54a8af695f3143c4074af78bea109a2a8c4f9059e1542069c0d301e50a261468261051121d609689a890db21d41ec886c95eb0bcc2ae4af389a60a9a578c50f151d2bbe0f5821a95db07ac1264aeb83d6138a574c1a904f92b9e08180f2894b06a425241f983f20aba572c5710b052b8e270821a95c309941514adf821203da56ec1a915b713d42544ad9859a155a56bc51109c52b5615482f895a707d417e4ad183de) (ReplayFast.packedGroup 6 0x114c22a88a6974723543cc845511b52a9e0858aa68b5305945d14189818606220d0c2950b520682649c2e30fe917462e885fc99230b8416b87d895cb115443044f395ca2e7a257c4f3095e1c922d3c1110536017c55144b98b4e12e2647c177056129460b58a5083b307640da4c8d868e1dca0c4c10503112cae0308b2a9917117c47b4c8986ce0fb2643c9ad0276249a63ecc8712e92a861b38aa097fb31f43ca8bfd089e232a643c141124d28be172825513ed28ae52e821892c325841d28a2a92cb28cc51783a112c92fa64ee84ab13a10b261648c228da31b44234847311dd1b46470846311b10a1e17182868d9f1b443678022963f0e0c1d18b1e962703f42cf4af380862fa22e2c50f16250a9e23983f50b8a2bcc153863f099e2a3a1e8c37507a132161f884ca81c70b7423983f50572047421b85c501c531a62918c10962718ec540851b162531661758a82984713a42a645678ace1914574c2dd0ab907de0fb82b2899b063c2fc83f508e6133455d44b18a1212c255cc2df157118b61658c2115d218b41798c22981b0b742608c59181a153244ccc690ef60b1c44c4c83806200bc13d465187c61942558c461156129560f782cb14a932064fc849913c515ae2b4856a98ff0ad45604c7d88aa2ff263dc2e30ab916ee1728af08b5316a42dd4c798a022a3a63bc4b5092931d625a8c6c8ab7156c5604c4b80ca018c25f854097970da45e54c0588d22a4a448c2e518091dd63ba8890910f026c28880c30182312a3bac775087e221a639c2b51599001e2ca85af000d31c6036809098df27fc4bc83fd13f12b5e0858a608a3f163c06d435180ba03820fac1f515ad0bbe177851e863f0d4418f4b5981522d62278c4f10951293e04d8a4e8a2b140c1ee851498db13fc28a40d78192035a635c1e9054131a615c82bb0f89319e15c82b70e91319615c82b70ea52bce51f837915e5318e1ee851898c30f7c275851895e72bcc21b461183320ed22d3c5a70c2131762888c5c960b144404d81ad1609301e2888aec8a3f147c5208c068b8b171c32385c50ace0fd42398a8f099b133421b4c5f89c2092a62ec09b0495316e2868477151d170e13282eb0b8507ee0fd820909c53166260863a98af14445754c55823a2012629c11d0fc9116622c87b497cf14045f34c518a0214344614bcd807e00f40bf404b80962f32627c1d903710fae1f58aba989b140455d4081810204c25ebc07517ad2c56176850f03d22c52625ca9109c20932624c4df0435311e317872f831e29343974c4588e61f82050c1d50141027e05a809e9887310462187708b830b742e04c4385761eda61dc58501211486172852088fb11f446a481d98762074162889498830b1c15c8894987f02ec5514c35986a20dc16187b6987b290457044cb8a8a132a2e1c4c1182114762a48a3f0a3914862878a8089a3170c26844cb8996148431185c709a3190439744cb89a2132a61dc2bb056e20da61cca1914260ff44bf4c37856e0ae43a54c35858e0b143a54c339436256c0ab899a986307bc159451d8a3a1882580c0c901f22c02617c13f122d30b61678ad08323044c0c84aeb89f22baa60ac255182930ae12a85050a3112a60198031095115ae170830a89870aec2a182d704ca130c2b5854c8a3b134428e82a089e7047c08c87ae872b13cc1ca431f89320c7a1e8c51107a130a62708218836306c42d8c5b10b2d2c0658080ea894f13cc2534ae185ae2b82071c4d30549005e00b80e28b6b05840c444af823a1faa115c22b0b6a12ba5a0cb4115c1309e018802d042930961ba8396984704345944c2183de0b2c1584c1f85962b4260ec0770119087610b80750439306e1ff897a982b141428b49a385ea30522a3c96d026e268a0ebc1d703690fce2a383f30c412a462888a9098330b8c5414c1783ea0bd41594c1583ea0aaa04cc099079929d60c78a4d1502133c53a424f8a0a093a609c4fb07312a7615d81e915822a7453a4c11857615343178a4d05ba29d4267863a981b18bc2678c0c980f11e42ae4a9784aa2a5a602c50f04aa17445474be789d218ea4c5c34513150c1e15b830686430d241904bbb86ae3012127c4e9049d2ee60558be696b301c45dc494182de063243dc94110f52c5e0538b5895cf033c573472d8a1a1cb2265c4cb162d2ea60558bba816f03f45d440878156021a050c0b701412c7e0538b1e87a70d241e9449f81fa127a57ac46f15e92c4621e8b10876b077c603438b86d20e2a1afc35f07692fd61668bf4965b043c5964bbf86ca2efa5d2c1d9036d237e0df88de96b705d45d244958a121252592c35b1649181607c86048bef00bc2fb472b96b61caa01cc10b165100d601a8038971702cc5c54acd89ee155a1acc35915990c661ad831884a3144404d8250981f0adc12a830695730b1412a8ab9166d0c1e16c8307175d303652682a08baf1e54464424983d60922260c4c109922c52097c1e1025d0c8607e831308220c84213c5d7084d15c61ad83b3067d071601b80fd0ae1068e0e28499032e068a605c0b9077605d43144c098a220f3a603c4a103552c2606580ff026e2c22602c1d1180704042b84c0189be13841ea4bf38aee2fca006c10f001a038a5fec79517f92ffe0618ac68b7f078c2df4081810201fc27143b5876a0cea5efc0bf17bd2ff63d68791089a))) (q (q (ReplayFast.packedGroup 6 0x149c164463786ea194230dc345192d00c61ae80308c2f06fc5f7460d814e31c22fec10d021e150227fc4ff152d176e1718a74805700ac4c545d1805a0dac0f18aa88b9f055c07c80c9082600145b94033891a00ca2e2c565147e098c5ae84c90541157e1678bfa8ab715844ef45398c3614e431e45298822258a286c99f07422682278c043007a27544a783a113a10f2e24789d487870f2c1e184e28997041c07b44a981720fb2253c50d08da0fd41b88415091e0e9a24dc02d1795108e45687a6800b16142f08093000a0cd20e3c1c704462fba1dbc401021e2f4a18ec08d041a01da025c03b0846106c0254309895a18341d3427d8136144417a88b6849f273418189be83e302e41db40d5869e0c7202dc4fb03e2022410c40598fe21f4417587d680af03f4076405587be0f6c439403381fe103c0ab8429156a1812018c109003e0cf2017c281173500b601780d5006601540168add0d1500b601880d500aa1a0c33f826500ae00b415d84ed0a462964278864a80af00c406a80550d060b5c33f4055805a00bc019805500ae09543588add153a1c0a02bc2d9005a0aec01784a900b6153428d8c6b149a172c02b405581aa015402c825f006200b401780330d761a8456e8c2704aa0b7c35c82b50ab5016e01786390ad2015e184828b190500c651d802e805b00b402d870e805f016c385802d0e1e0354346802f166e18dc2f1824f09d230ac38084b300b61c2c01680d50d1a095402a805904be00c401983df0ac21b2c64084a70e0d00be02d869e805b016c02b8055005e00b4018866f032609f44b58141123509f602d827d09961a7a13ec05b00ae01540c980d50d1a00bc01880590e16097c12a8a8b12da1afc1368c0e80b7035402a805904be016c28782e504fa095461382b516320c3213ec0d500aa016412f827d0062126c54586ba8937016c287849b0d362ebc2e386470dde157c37e449b899609f21fcc4e705ca143c54b86170bf909f613e80d500aa00c402c83f904be15844f143f989361c2412a805a84fb126c384805b04aa158424d870900b6035402a802f006200cc02c825f05ca25e413e869d04de09b418486a50b9e1c142f184e719020fe213ec02d01aa015402c825f125600bc4bc805b09361c24517803105ee09f4154866b0a0f04cc4d744f1823a1a1a265c0d500aa0164168825f184d016e06a805700aa016402d864d0d1210fc34344a7806200cc25341e985da07a224dc49b088e1144373449b8d8600cc02a802d00b60e4c1f6845786ea304a0f4c1e90b8909a60d7828681ab13c437b803301aa2b7451d849b08ae1acc38487050d7a3064249852904ca09a222bc0d5147613c437b85250952115c35d8c110d61115e06a86f7147607ac27883f708ae18bc0c78c19157d115e292802d0062308c22b82b505762db435a449b81aa0b445ca4497806e17d21f9ca9f151d035634880d509da13c429486f7005a00c401981eb09360fcc24b82c509f60e4c2a6821907ae18dc12985e30996140428c44cb89e2110c377449b81aa115c27844978dee0fcc3648b370c5e063c60c86a287f3140428b43f389e2110c34a42698c7e0fcc37940d58d22125c278805900b612fc06a8665089e1bea06ac6f7005a00c406a869d03d613e45fe8b9504321a3c15a825305ba174206ac69901aa0adc161865681ab1a6437b84f10d2214a406a87090d7a139c25a82dd04c6132c26885db0935035637b850709e21a44294849300ae00b401880590536035425a86b103d613e4355821881ab13c437b8545005e00c401980d512ee26144bd83f9051a09a431186a105ba134206ac4f100660354353828d0ca51a9e1ff8a0a8d331a44278805700b20a6c5fe802f00661c2435984b5051a306c50546918d221a9434c46918dee00b401886a50e0607ac28086910e0a2e5427c82b50432094c5d686ae8d231bdc64e8b3689e3015c02a805900b61a4435384f10dd62aac363843b0df11a9e34886a68d6f094c53f46a7806200cc3538adb0e091a9e02b805500b2016c35286f9087a1baa352c03300622b6a348c691005e00cc20446918d4a1a9c34886d50d6d1a465fe8a3b0dae2a6434846d58dee00b401881eb0daa14042738c690dae2e5427c82d1056a086434886ab84a62eb2353c6f70d4e18bc0c786db0a021aac2ac46db8dee18bc0c786e30dfa11a463d46ab8d561b7c23186da8d5711a423986e68d4f18bc0c786f70d4e1ac42808abb0d553276317818f18321aba2b1c0370ac52aae02a802d0066016c64e46f78dee0154016803300b62aac3658ca10e1e327627b8393193a0e62650c43d0e012aae37b843b0e0113962498aaa8953139427684e909521c0a0a8c1510292264264fc94f029a24f2632c2bb18c925264d48949131d32761ba83ec97fb0b3c5ca4a3b859628ea041c06d014e020c6384b9583d613e45ca4b2381720d6c5914a31887a1dba3cacbfd0f2a28c264dc44b11d5326613282a6992f0c4c19a41b1836203aa301c603173529b60f28a6c992b030c1f640d781f2035a2cfc4310826167a601c34918052e8e05d81909567013c0c94aaf887e2e8a2d0caaf1565034e08280d28b03058c25e40838b02020a091c5a102452c46076859b0b5a10a2340c2850d0122b65888c95087e11244564c9596221edc21d87848f031eb42288780914f) (ReplayFast.packedGroup 6 0x1eda4a8c2c705761dc2350c74b0ee21a843dc494990f6225a4a1c981140e09b44f3493d81120c6a47eca310ef1231e22a843f11f922c6457844911e50f6645883d9118d24de5608c9a90bb099442e45c78b8e2d7a462c2e71395226e46584550f210a5e14b80688e3710fc41846bf851a02422e9ca410ba51166226845887bf0b9416cc2d90ef50f6e1ef83db07ba226a1efc3df07b5141e2ca8604868b141c4bc433786260d1419b407d86ea01f2002c605000a165a23cc71b08cb11943dc84790f4d1196232846f0f5d0e6e07c839a8a1303e435f43098a120c220d0c1c903410f6e46283db115d1c6e38d872508c61c7249ac2cf025924b615482f692530b44583489d93ee265c14089f28dc710fc229844f11390e6627d86e30731249e12789ba923f2c8463e46d5815e1b5248ec67f120110265198a3514010cf619e83150811246e5128a0f0606280231bc7230c6d245e0a18972920b26f418289c28dd71bac4de46ed8dda2c3464589048d5726e405889d48d37097412d80688d231a6c3dc86910f491a6e34d86910d55244e4d5813712e5244648889170282259a488c13b026e2442421c43f09bb114c42143cf86ea13741e78392916f26b44c9814d13bd22b60618c88867f0cfc357c6af12c22592453c2d310db083c13d47eb8fd625d2433c0ab0162255a3f5c14313891f8e4df8993050626da3efc37518110e461ba83908d471a8c4d647cd86ea1bba3c0c133026a24c2396c4fb04351c8e06180bb09b91c3e1428283141109fe4ce899504fe2662183c28d060d1c2e35289c48d8b1b144dd470992f20ffc4fc47079902280a382c54f0c991c0e2a782d28c5727844dd439786ea18aa191c37509ee0e5a000c0fb00010c6e1bb8323063507e65b782ad03f1193615f88ad0f021e9a000c283000108960878b288273089409c8c2f12cd0afe32682be8e031c6c38e843d0e451bf65308c3105a51bee0ff820d09c51be603a80d102611bde1c8808c89b3136457146f389ae312219fc35d067d1bbe27d83968dd726e418189ca8dcf192c3e682dd0fa508461088bf08dc71364614466f84aa19ba18dc31b00451b7e2938c228db7052c4d346d7879a0dec19e41579292055c4a181551311035e20880d68d830f7c1ee86c08ca7194c4e64003869a000a36ac58f0af62f3a365c04100d1167e0a6859e8d9326b44a88149132502ce01e80b300d11b1e1408b008d8b271418289be8d870e345df4405970a101235fc0c901dd1af621e84550f5d1a46234845f0f5d1a3e348868e8d77181457f8b2e8d7308cc17b46b5869a0c4c001458787422ea42c3861a8673104405b8b4f067107e60fc8022827304d409c8910844b24744b741579292053c0a5893c80030894000415182ae054464f4157928626240ab89aa8d67089c1428000814705ac05145cf868e0e7c2e74385870a0e0c1bf8934870b289c1c289368d63255c1d089fa8d5f25941d1839f12bd141e283892a8d57118c3cc43238646008a353c6190a291a960a289268d4704dc4ba43a984b20ea227ac46318f6098431f449b8222030c24d44a183d60fa627a84e282570344095402d807a00b20d8c0cd06a606c21b2c0b9007a045424d4317818a0da41f441fb833229c40208365094207ec1bb8316885f044c21746a184c60adc2938c0c8acf159c071466f85b20adc33745138e5a144c2f2469f823a0a9a0f9c51103e51a7625787d88d371e6c23987a68d33200c239880488fb05fc0c1809b0901047e08f871d18a61f5a08fc11f16fa1dc208fc119023e1e9a23ac46108fa1fc4472847511e51a56489892d04da24a20c3cb69030e060c05a806883e7026c0f943d589b2135c01e804307a91a46348846308d2209a348c82d08e620a2347c839106a117c415447d8d1e11f43f2468f88f231122d0c91f138204fc4b8446b8f6a1e0c1ed878880ab0154436889280ab015443583dd10cd1186230846f08d6119446e446188c21fac22f87e288c311a423187de865b11842d0400b80160cb4098406780ce018c21745a18b422ac4479468d847e2b2c271468b85862eb2279cc3d18310ea62f185e707ba145412b83a9074e0d2c279468984c60adc15045a38b463162156c12505591a1e296826319091a0e56e890489d713ac1ef8c6c89cb098c272467f88d2118c46d466b88d211cc478464585ba2a045208afc8b8b07840ee8214840302fc100807780ee2fb22bec0b516b50afe45688a306fa108c22d866a836303f4588409185c628e463d4007857e1712001cbd1070215f2000c1c1000e160c0488001000606c22f7c16915cd17b60b785ec8ba70bb457844a78c8a17bc2e98333094d191623186450ab919be18686c50c110f3e30a83ce8c5b077414d45e5892a2a24543421d98be30220d4c4f503de0b2c61081a90c5a0872090c0cd029604820ddc1b90376019c010833a88e30ccc284847106e20fd42f283a68cd722b432688f0805b00b45504665805a2bca097c02d025d16fe01685be894700b42514657805a2aa2300c02d0c010dde01683768c4300b45314023805a008a034c02d00d10986249852b04c21882329c95102aa264a2f5c0fb01d50f861d1848b02ae0f842f58bc680670d4c01946518076300a27fc4e709fd13b62768c688c9b10fc453464b85c6324231ec0b514a118e60828be48593)) (q (ReplayFast.packedGroup 6 0x140408b82dd14962a3c401863f0a2228fc34d82a480f3016c22e817702ea10b42158481049e01e4280811700621564321863f0bc60de407182530722139c1fa8449086e131c28c83d706462d8c43544e7872210ac21686e911061a6c0bb8805079f19fc16782e516d61682071c0e308922d8c1e8886a81c711744418a7f1122201203cc501022e1564525863f06f228fc03c8511054a038c374869a854b045c12681e705ba0a92127c97511d2016c127829d986a19fc620424f8a02016c22e8117049e156431f85650c8217a432185e302ee10b4240829d02ea10644b1864d06ea105c49b890311e2225427383f5024a049c20a833106362dbc2a78253041614641eb83ce8a9f29fc448881089472b0447544178652128a14ec8e90a020a7412785590c7e0de462080e30b8223c2127c8d50896238a03ccae10fed016e018805b00f21e6c34887a7049e10642ad87b904a61ed42808abb0c8619042db85e9082e039c0c18181148a0b54047873511ce11022a3c7930f721ed422187b70a9e110659a8409859e1dc2127c0790d2200c4127855a80f3042403c43d18a6218921c8c20b017a2b34590433f88961ba203cc03100b6158403c855b155a0b1c4e2820b190d01e6018805b00f21584326833f18fa2cb422b433f8ac2082c10387eb16d614dc13b40798ac201fa02dc33f00b600c420c80790f721e6c3c987b50d221e9c28084430ab21edc320863f0bd2105c073818305aa277c3c9879b07e200c429e83cb05a21d2c5b1852d0a3a1dc203cc33f00b600c429883910c4a23e403c89290aa50e4603388f9006219344ef86a3065a0edc006839080f3151c4888913011a01e41e8433f80b6045c018833f08121ee43c987b50a9e1dc434887a708821e0c27b86250aae14f415486ea8a9f140432283c90e9511c629889de88130cfc02d88f9006214c4312840887a30cb41e888128813089448f43d184aa315c34c433f8f2a016e02d81098a62153a02dc0310ac2016c084418795821ec202dc5610062156c02d89c5058e2ab202dc03100b6156c32685610d46321c1db85351026158431386ed065a083c383825516aa1a6202dc05b030e093e3dc879b022e10643da85010d221e9c2ac83f50c8218fc2f48379082a10dc198836d06e20dbc3c48783149e2b3439a82b51121061e02d80310ac2042634889de80ff0cb44ef405b8a62153c298803100b601fc3f58b6b0c9a29542fb86c480ff016c29880310552049429b810912360cb41278a7f030e1a6202dc5310062016c3f580d1026201fc03a821b843613ec326405b85a60cfc06882750262016c326433f85a614c4215803118fa01d409888a700220a5c045864c81331ed4485881312d900c629b803101322b1c0b7833f0c6e14c42a8864c867f00c40b5816f16ce2ffc19685310a6a102419f88c281332d9c29a803105ee2b1c0308bff02de05ac04c853107a21b5c54843d188320cb41e88409115511ae2ed828d167d0f463d3879b0f1211ac23887b281330bdc56388f917fe05bc0b583d1065a14c43128627081225d446b403197fe00c2000c0a9000100c63828ac712de0264443805f00c22d9c08985310062034c48d88130d3209540c3c89d13ee0b9443040318062061a4bac921121125be298870516ce0cb448d496d912623bc524880e92d722544b3c44b110525764fb899d12ba282400089f08e0b2ffc38249658a4623aa4b1c6e90dfe112c33148d79592235c3dc47cd91e6047444b47058a62120459c87cd0e0922ae4778449115525863da8921889623ba46dc8db1395054e0a989a902b22622032c0651639243e0378071121d24762ab85608fdf03145a84153829a054c4c745eb850217aa3f2c7ef08961f92409c6d112151a6634c8812920b1edc5fb87a691fb23c4471889510be047464c48d78f6e1e6c3b887630f6a1e9c3d883f504ca2a4c249852311ad23a64b1890c91b726ac0a5899091172eec2c144db89b6272a352c48f1241128628884a087b702fc59043d987b60f62335c9c9091e271a26dc4891391092e26d824a8bf7220c224886a87d714041f58436853f2cd414f451d84c60adc28e454988761e1a272c54909c91186241846105f22312292c52518450a661ed890a852f0a6414b43cb920a26e21cbc39707950f9e03283e689ff073c54a44f593b6123c4eb43cb8796276226ac96b13bd0e5e244848b13a50a7e4b28397053e193426a82c5058e1e9c3dc874b0f361a443da8c2103520fd454981170f62190c31f85e306f210dc1b68371150a1e24288873509fe1eca26ac56111c624343db866b0586050c09e883712ea277c35289ad0cfe04aa21ac3710bf6316a1cbc965053e0e5c2b0896b13be120c22a843d058a19fc3a4439789aa10d414f83970ac2277c24187ad058619fc4194397887e1f141fa829f0c9a10d42b089df0902120c5648375087e1e5433f8753150a0ee43b3839709ea1eea33fcc2102ee307a21ac67f086a23a214fc96712c20a7c445843f11f90a7e14f896489ab236c21f87a2886b117c48e429f92ce25b415c87ad05721f143ca82dd18ca0ae4326876705e609943dd82a7053e10d43e0849309ce13524b6c2b90f4525ae24489da92cf258421e84550ede0aec4b2496392c623ca4b2c561138925862b0896092c7112c3dc4961988627124afc2bb0572) (ReplayFast.packedGroup 6 0x220446e82c3023a0a4a0adc02b02ea056c1b64175887e23620adc02b058200ac161815b10f6061a0adc2c30a0200ac0a382630cde056c1ba817518ae20020bac463023a05d20adc66f05ba098c1618501065a05d4547811d0c8618fc32386dd0db222d451f85690d120c2c0ad830c85270de442841878d7e20ea0adc4c909a60a4c1d4402b828e00ac0ad843f1069056e21f83730d1e2b3415a869710621a4c40d85011122301416e87f30c86191c5aa856910460c3418583dd04b220bc0ad85e511160cc2015c02b063600ac0c38453087e21a20c3c46905861afc14e84dc805700ac0c382bd887e22320c3c18716aa10fc47f866f1019061e0c382c3057a23fc08e837910c50af621f8ab111820f7447d8333057a12541848a79098e1a9a15ec4b3064d061e21f844f119900ae1c88acd0056061c5aa8b8708d20b0c35f88910fe9061e5c38c050c86183c21f88710eea179463b84b30c4e2212015c3f708d20b0c35f837d04c60a7416e81870aba130439784d10c7e181c2e58a79147e0c341858afd05420a4c14884cf09a60eac5aa82bd1016201c40482590a56124425a802b09590eae23482dd0aba190c14e8857028e211c35486ad07510e462348391089e10fc43b439185861afc14e82dd0d0e21221bcc2d7051a2d021b9c453087e20821b6c453087e227a198c60f0bce0ccc25883a707560dcc5db42ed85da171c63543278c4e12d447b432388aa10fc419431b88a610fc45442c1887e209a15ec329147a083c22b42af89760c9a153c455087e2402152c3f507d50a8e151847708e622e2151c8bf08f6236214ec4730acd098657d85be83eb0b946494187857a0c8a087c6191829019e1468ab8801b061c006810f00b7016c03387b50f7214040c3879b0e961a443d385590c7e0fd42a2876304c2157c3d8418780ce0f2402d87b90f6a140434885590e961dc416e86470ad230dc523876280cf061c033800d021d061e02d877100ce1edc3dc86910f4e257c16e86310886111c31f87930f061594179818680cf016c0338691053a13ec3db874b0a4e1ee43da81f509d230d453d429d80b6108a033c05b0d421eda02dc05b053a2d8403388e8853b019c45841f598a20a9c0f4c37503e9019e0338b6300b5019e02d800d00ce043e60f8c210596058414f40999432266c2078a1a80cf25d42b0805b00ce0bd461a85010c9a2d5419684810ab2289431f82e30aca0a9442f4067854e019c225890910be20dc14e881080cf0a9c15788ee80b7019c02d8879088a220a02dc06700b6225c4a488930a021564321860f0bf62b3415a8099112e21f45aa88730eea31dc2f28a43111d026644b88910ff5019e15c806680f31c0c2a9406780b6019c03c88f308921cdc457407980ce218416b8839051a1f345a0406780b60f2441e806700f20264131810f0d3e23ba087c26309a216e42808a830c8a18fc08e8a3f10a623b4344868b050e07ac2698253035a144c62e88bc80f3238441488d50a0204743224067907a0a9c540863f147e019c3fb826500f10266416868f0acd01e658a8c550545019e4d286091031016e474896b00b60b5447e89210582016c16a850109d22a0c31d863f0a36149c51f8565054604743ca8937011220b202dc8e912d625d402d806708ba14042ac863f0aca0b0415280790f2a0226179864c80f30b0418d406790be0bac47e405b801a31042b0805b11ca225c486886105ae28445128a2305a610342058a1f09861854291868280b71584620883d144a23f402d8813150618fc51f856512d6184c08e845b11462d54196405b80b6224c087880e80b713a430e81e912cd00c61fd897e802f05fc1dd8182801b016c0068031002e11043dc879b08ba1ed428085590c7e1e4c1f882dd07921d2c296851c806300343dc80170f6a140402d845d0ab218fc51f86410b7210ac216866316c62cd41e48771056a1d2c16e86090d121cd40f3869b090231740d682870ec5005e0068905001a016c3db87b908ba1ed4549863f0aca005c33f8b370e95005e22e87b90f6e1ed4549863f0aca1dc4516874b0f4e111c3c182f311ad003608488e90212016c240809900ce23e403c8031002e15841ba86a3190e0edc00680890ded0c8e17685d30c11043e42e8b14802f158464386a3011a043c00b42af900a20b4429829d84aa1a2a071c2cf055d0266084805b053a016c240842d00f2258c04c864d01c624242808c3105ea204442f82550d1619fc41b40e386ea117461882d505ea0a9c5478417063502660188561138a016c22e8963090210ac21682d30c9a0bcc04c88e311e2159c44a40998132038c16a855d063718fc22585650945038e04d80e28133026415384e90896259453d42a78a022be2152c6df089620b203cc0790f36016c0bb81170f6a0a9409281270f4e151c3d383f50f721404331811708ba10642168559099a190431f862f0bd20de420a843706620db41b78783082e0f4418d87b10f6e31fc5b742a580f21dc43dc879b022e0b743d382a704ca1d8a127cb630f2901e603c81090f2905d616e8b83151d01e6127807907a222aa03cc24f00f20f4445840e38a221a6c5764079849e01e415a8acd05722d8c2fd4079849e016c240842b085a05d40bb845d00f21b84071887d054a0e4434d817700620f3c40142a594fe224440140e38dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0ce8199049a07cc4f18341005227ec20889ff022622b4004806913fa1c8c02a408581f606da004c07106ce0d8c4fe89f917520c4c004406d81f606e2002c0331402058c4d7816d12ae01c40ae8997019a05bc4fb8147000a27fc02b85970b0a01b44fe886717522ef45cf809313f627ac110839d037501b60198a01028e058c4d78005037e27fa002c15d132e00cc500816302de27dc0b6895701f6051c0898187000a030c0364005828e00cc500816302da061c4d7815d132e03ec4fe800500862f6c534892b010a27e41c086ef06d9021623183b70b06141c4bc4005806628040b689fd10ce05744cb816312ae051c4fd80bf073e0d1c00283b712f100ce0ae899701f600cc4ff8113010a26bc0768957007a02d4016866500d227f44fd8363082627e433e85df0bfe0ea2076c03313fe044c0ae899701f603b420989fb0cca030c07f40ed811e021401989ff028e03b40c3c36706c60d7405f40ed82ba265c04289af006627fc07d80ed17b62ffc49589fd07462ee2076c08502ba265c4d780cd028e010c02689fb074a061c2cb80ed154627ca0c3c5850bc22f1c5d4861b125627f45c289f8810b021407fc9fd01e3122c006408582c227dc0af8957006627fc089815d132e03ec061836700db1b2c03489eb048e08a4340403382ba265c0a3840f036226bc0af816112ae03c4085811112f2181401985930b2e27f42bb858500da24ac172838d0e1101b64bc89f7132e051c03680a7178e1834115839d044227ac1f3837d010a09ec01540f1969204740d889af02ba265c20780fd006e03ec07f80f103262ecc01c8aa7014a24ac1fb89fd004a061a0d8c15d132e103c0a381b113fa06fe0ae8997019a015c2c9858b154e2c244bc41b1881e12340d840f1809205840ae8997081e03f40a380ff037e2274078859b0b5a2a9c5a38428837f03fc2fb89e3039606fc50189eb0082126c4fe848d001903fe0b089f702be255c0ae8997081e03ec4bc80c9006627f406180ff00d21b2c4f5824704521a1207dc06300be064c4dd40ed82ba265c07d81470bd603b44fb841302de28021d4c14708fe0e7e4fd86b1073e05b45004335877612a207fc97906860d9c1b0835b13fe27e463789fb01fe0c4c1d2840d066a17742c580d907520d16133802a82bb11dc4ab8105031a064c5b8815d02d228040a380bb018624ac1a28b1f13f911de08285a88247048c049446397420d644ab8867073a2e5a1c6c38d17ad01ee068815f00f5116e5a28bc2865710c409d806f16250b96195811113e604144cb845b05ca104419989fa85cb0b9418d814304da27d410789e288b7265c5008489081e00343f0444f81922cc4136851e80eb034403a8c1f0261086643382188897143449f4449814e253a222c3fb084903ae066828501d508ae0aa82850c062ef20d7c50b035e08aa18dc31b0c09110e221879300561f74469882510960a3416188cf183215ac32344438f26232422583c911a111061468a3918b110de2a5879488470aec292436d91420db43bf441982c2308220bc7330e721cc439e873508c61cac16e8c790c7e10f439d852f07ea14741e4872683eb17240fa440b8f7210ec3d741f583ea102a172c0fd019216ac302411b895e1dec08d888c85b30b9416c873c882b1dec16b876888171fe416b87fc87fb091434642e585ca1ca2011cb6f00450fc631986528237046c34e43ef85ba1f521f5c2dd0ead054e0a988da8527083414943e385ba1c521f0c2f902ad0a9623982a486f30adc1bc42ed8a1e0bb21ecc46f11890e0e1c183d883f3022c0fc404b868e012a1ecc0af07c10ce61a48338818b03141b3812e87a310f43d543cf805606321d5c46908da1b321d4c3fd01b50876288821c8723014c02683ee84f7074c13d43738416249a18dcaff073509fe13f828106350d463ef848083571bcc10a84d914fa06aa199c0c314b50cc64e086db13190cb64f8870f1339023650c848f142d00761dc8c948033006400e835101190c9e02f8063171107e627d83e31849049e3f2843f08aa1fa2011c1f9024e008a191c0a90d650c6e14289ec8557323c155430d92fa05044974145863605140a18914827b0c3409e814312d10c6e498814112fd0c364d8813712fd038603280e0853b03ec14e40bf817e27f20f4ca5d03d102fe4fd895713f2161c4d74077817e01da184caeb14ca0bda160c2030426138a0c3c48d030d0a665b1856084330e8c58541e983d60a6410c405580aa0b740f4429d8502158a000c991137226f44da8001129d0a6630f8246852702f411d8c1c83eb0b740fa41e987b20a620bac2c302e9061e1a9857282b707bc27c86f309b2138a015c15b00560a9c006415b805600340ad832282eb0ae4163881e82b700ac0068aaf058611a435f8455087e2162015c02b001904760268ab2805700ac0ad831a80570474160811d0e360474347802b087e301432185e30a021fcc4488255056a318456688208057301432185e3023a00ac21f82f50a02205c171817514fe094c630882109ee07a20bac68f0902208c4e583dd1686288208ec2c302ea061c368811c830f05d4161802b0a02061c231832d053a1404149429d909a200435b8bac852709545d6884c830f05d416186bf087e21320bac2c308d21afc421815b96c200aa08ec6bf109d00ae015815b1056) (ReplayFast.packedGroup 6 0x182c13084e903521ec429187b3170231d42488517093a0dfc129819f14aa1e0a14dc66b02ee0e5a14cc3290a710a5e3a5827b966e18bc0c7826398321d7c626876084c301b43db422b8f4a08ac3d0424f8f4609363cd843d0f3108ae115876d0e8e0b7415b84410ebd08ae1268c1f049e0bd4115879a849f09340d4879d082e0fe43cf424d8f361db41e487a30ebe1144276844d06da1e74179878e845708ac049846f0ac20634123c48313bd08ae5b187a5012606342304229839e2bda0fbc0670ed1004e009894c83e7102c3c341ed930e04fc49c41b1836211d208cc02b031a2d8c17c81ed03e607dc420811905b621d20fbcb6303da07dc15e889683ef00ac5b182f9031a07b432581f3023221d20f9c02b0fa61f2c3ec84af06f107b60158b6305f206340f682e7025a26a408f848307b107b65b1802b00b207b421f87c90faa1b9c23587ce83db00ac16182b90f8d072e1018b32826b26a409a8970837f1d243b78c670c1106ee23789de83730b0c5ce41b180561a420cac4430dc61df20c3c3c9005505d6221889b0f22061c3ed802b05a205d20c3c4430f222334127887702ea0ad40a3846f023206340968a4b13561ffc2428b550dc505d621b8b351195055e4dc80ad1249024e3808093082e0f24388872508f22d8c38a810f84c60adc176409388f21c84392850102ae07ac5b183c90e22024c1f18a8f0c8216e438982f9156e0a1a049c0590e4a14045b1871507921c4412983e301262a3c2f1863f18c228fc38b868916aa1324087871882af2d8c27e871f0a221c64390872500b211b42ac863f147e19042dc86430bc6179c1ee83c90e221c54131871305d60adc34482870982134c28a84ab074d008e5aa84168017002c01140c580160312098c00b093504be00582608253002c49e411d80160a5a034c00b17b5014e00585d080a3002c536404f801604ba026c00b1765010e00585be8083002c32b403f8016180201ec00b06ed005600580688027123c4a540118d4a248a007cb33072d002e094800f007a010c026800b079a1b940ba803d0086013400583cd0d9a0474278400f807a010c026800b079a00fc3698129007a010c026800b079a0054009800f00221b3c02081750a6200f4021804d00160f34029404182ae00f4021804d00160f34094815d02ea28cc31286c0807f002c0268043007a1abc020870d02520574028803e808304a40208131009e0572098c47b007f04a40ae8531007d014e08e8186807f002c0268043007a00fc1ee81310895014601e8043009a002c1e6812902ea1b9423386d280170474029800b00a20bda029c483001605dc0298041009a010c01e8c8706a22e32005c0510016120a028c0510905014e020848300560f242b0405183720102027c43f0de10136094804d008206ec0ae404d8362013c02681950326002e027804d007a00fc0288053001605fa0cac0410362055c5fa802a82af01040ca81570dfd06560ca8040837710fc33a41b18082013c0268043007a014402981b103760fb41c88375037e00ac0bb8a4f1802002c154825f039615843f58041009a1c2c26282730d89072e026805100a60fb40d881bf02ee013c020800b07aa2b6401541bf958a06c20ddc1b1009e01342da41b1823a06c4026805307da0e445aa82f683630b540d8803d007e06040948c210ce62d8c0948041058619dc027804d00a2014c33c852717ce19ea0d8c041036206e633f802a83630b54094804f009a0144029867b025219dc22e804118f218fc2b28c210ce60b245b186788253051c5628129009e01340a3818b007a00fc14c86c8835f0ee403b4129835e051c008800f007a00fc09483e0835f013c0268bdc832b115419f4187808600fc4e8899113b213c445d417587560576006805882af10fc37a41318a5228a2020c04f009a064c020815d166a19b2020c15702ea196c15a813105aa0574336804f009a010401e803f00a2014c32a826505a2193c146867105ee061c0f5863f147e0a8457e84cf09a6045c0c0845d0cd20fcc1298c5d0cba197c2898666830f19543388c190cd105d60ae82cf0cd9055e0988011001e294c3248157009a014c02780510c9e00f401f8655053625120abc13102ba19b416682f8826305d4008800f023a04c401e803f02ae2f34324417582ba2d8c336415d8cc610f4330410f8a06318a07fc43d12c103ee27d81ed09c503b612a8ac3035e29e4264810e817f1d842238758812b319404a81750ef102560ba82c505761d02049c6430ab90216173884080db003404287a700b21ed43dc806d056a0bbc204406d8f721e9c0368ad3023d02163d381170f6a1ee449a806d8f360a941b78acd0f05016602c8b6300d901663f6871d0fae0ae43f88059023e168c3e8406d824e1c7202ac36f054900ce0aa832280530c14002c9bb000a0632004c3c5169500164dd814702ba265c0198a0102c605b40b789af12ae27dc066800913d6091c1148285000a160c2ca85af0bd62e6c30b89f312f2278c139802b082d00160a3815d132e00cc500816d02c626bc0b789f7000a00244f5802913fe255c1148071173e02540528867073a32244fe402992ae08a407e841101d627ec2cb8585173e219c2b889fc801300140ae8997006628040b189af019a05bc4fb816d12ae00dc07d8147008201b40428021032a)) (q (ReplayFast.packedGroup 6 0x3e401d8a13187210942f885f30b22162c284828f093d00960108a19003e266c001897f019203e40248353069e0d5c1a48261142e284c50e8a150fd604c4502802501de16642de802f14e60a52017c6c30289009600f899b050606744f74021803e266c001897f019203e401c802f1362014c4e2802101b22e8c3c040218042285c01f8a1b003e266c01789b1029a014c02c89c50082000c4bf85890b1e1644302841308d228541ae8033004a1f2a029c01f133600fc50d802f1362053401c8021142e000c4bf80c901f22714020802b01b21aec5cc85890b1e104c2bf8591142a0d740198a050bd60a0c50889ef02d601a410c895a8083007c4cd803f143600bc4d8814d0072008450b800312fe099c1cd831b0b1e104c50a835d006609e2017c03f143600e40108a17000625fc00f899b0082051c4e2815f02c2256c50880ab0b9e28541ae805f0056099c1cd85890b1e1644017805280bf000c4bf801f1336008450b8041007200fc50d89c502be256c05585cf142a0d740b08a11028e032407c80d91732163c140805380662812020c9c5179200fc50d8021142e007c619848b00b100fe01f8a9b138900fe4e289b1007e00e40108a17000625fc089805300822ce43c040419362007c4cd800312fe032407c80d9173216242bf859d012605b40b7895b142201c402082e90241014e00f899b000625fc06480f9006e051c0a4814b12b6284404e80a30bda18f44988781078e001450280af142a0734646404181562e7a01fc221138a00fc01c801f1336000c4bf80c901f201044ad818d028e058c4d88b9f0b06163406c834501b501060b68bc8807f27140108a17014a02ac0c8816d12b500e6001897f007e0d8c01c403f87ee10bc4e24033803e266c001897f01f2009c01b803f0a7e001450e80b106aa13fa012c267003e266c001897f01f2009c01b8a0514e6010400280b1039a2a545f583551426014c50e4021938a12f4012805f1362007c4cd800312fe03e40198a1102d605bc4ad8a1b00e2167c0108a148067051c1b380c30226005400f899b000625fc07c8061018a188408e862d000a27bc4f2803301d6256a030c01f1336000c4bf8a050d8e29cc0ed81c680bf000c09e403987fe284a012c0030072154c012403997fe1faa012c0250b022712012ca1b003e266c0128a150826093a012c003138a00861b3833d033d000e4e280ad138a00e44d8807b014a030405a80bb000a256c4988025000628641a980b7073a0e8450a8359142600842c98577010d008601c89b100f602944e280c1000a02d44ad80bb126200940018a1906a602dc1ce80610742285419d8021003e266c0a4805f019a015c0698b9f16b208840da89ee81a7271403d80bb126200e44d880a50182001405a895b004a000c50c8353016e0e741d08a1506b2284c1c0806106760c4400f899b0292160c2ea80d50836057205bc01f133605240668b970b0616540e280b7039e070450a80c7943a29ac4f74003807226c44e2807b016a02ec487893112b601841eb801f133610bc1db83f714260e1458b813b073a0e840018a1506222f1203dcb91138900e64e28a9b138a042c00f8a1b0916031c01c80990fc2062c05a8c3280732714063812b1262286c01c801f13361004509834d070601ec4ad40c781e2286a056caa7142d010e0a6832a803f007c4e240358f0226c200fcb0301a626c401a8a19003e286c0a3816512b601c45b889b112fe032c09e8b0908622fe201ac10501ea2b7c06989b1006a24c403780cf12fe1e04063801f1436051c0b28167055a256c053806d0456119c22f8122806b02ec0828192803f27140b48adf138a05a400f8035126202bc0c48a16803f007c49880358392271200fc229140a2864080828503f626c44e2810502d2010c50a80ad01e617bc00f80c712fe2c9450b82a1024a0e04509803500761dca150c025140a286408083f7187200d45d0803b17aa256c2b6837d17e5010e14289b1004a08a45028a1903f6010c32885791725010e14289b100de07ec1148a05138a04140b481cd03a22b9c01d89f5143a03f40218a16850b034c4e24229938a05a426541fb938a05a4573897f13621e040e4c0bb0c7103f65098c390d6900ee50281c900762792056c35304c22c9450b40a194260c8401b8a1d1426104407e834b12aa02b44fa834b004a0cdc30d84ab096e0e744f78af70142029c4ad40ad869600940568228838f0c0c00240df978613ec1c481ff17622eac5c5403d807a0e5201dca05038607340e889ef13ea28740fd801f01bd00d601d803517422852075c14702d6057c50889b1050a03ac2d881c6852f09cc52b412f825e1fbc5aa8b7681bf184419781fb01be09e2130c349069e285418a8a12824b1b54593400b824a05dc005404183b601020cfc367085d067618a835f07162e940ce831909c5066e2c58b0880d30754020405386c6014c1da81df0042066c034872d177d0226170886080db067c3b887b504c21ee4036876305d625442d1406d8ec61ed43dc806d052e067c3b8826118b218fc2b282a10f62108c04485d685431ed43dc819f0ee23164320826504c2150c24985230c4610cc3d3429784c21d2c293819f00da20743b887b90b861d8a0cfc7b504c21ee40cf8c1f052d067e3dc87b504c20a5c3dc87b50a020b5454086430bc6) (ReplayFast.packedGroup 6 0x3c0f58047129e02a402889b8808f090c5998bc2805b003c016894f015226e4105820d123a277a016c02d00122c8c5f4402d801e016c016808717160ec4023807c810f016c0078073014a2fb402d800f09c2116a016c02d008f037c007402d801e01cc0d68009014a26e404389cb011a2e2c04e81f1176a0e740a3817913a226ac4c880cd0672276408a802d03ba26cc12c8046811b016c0078073014a08fc5f640879372088c02d808704b22052043c2d5035a092202dc00f09ae137c00d823d137209643de400f924a112405789d502ae156c27c855709f207f416882cf17622cf408c8b8f00c2272a004c00f129e02a44dc812f0011014611b801e801f00241b480a5001e055c02d8b8b077a0ec416089c30142021c0468051122d02860f283ca811b003c0ab800900b62e2c1de83b10582270c10889b300e607c44e8809d028e0da405280b3013202344c8808706ca01444ec80d712e5021e00781570012016c5c583bd076201f616083ca80b70294004800f02ae07ac0398bed06d20ef45a6400f8012003c27d805b17622dda007c009001e016e0f580a0801f0c5c1d883bd03c60da41f484be80132754355807b015e249405182391396082c4e180870d5601ec11e86fb04160834103823100e6029403a8009042e01f4007805a8147275405789250d56078c53b40a183c6027e052825e813309bc1358973021a26f2046c9c302f2041c4e5808785fe26f2023c0a9129e094c0ab80730d56011c5ef89ce808f26d44ee8499008e011425c81a280eb01d44ea80af124901d603a86ab03c229da03dc9d50156253a03ac9d50d5602ac4a78235136a02bc4928231047a0884022826713be081c37d820d1366237c0cb85a50ade06cc29d8be9078228da038c181012501be4ac893b04da254a035c76510b610fc42a406996ae1b22020c2d30081018620a82e307d5017e57386a280af00ac01d4053827604dc48a404f800a0c341818abc8097135c125404996de06aa021c1ef02b6086a01fc07515ad00ee036803b0e8a00e43a087550e920b743a384a70e9d00e65b18038807701b401f874116c600ea01fc7510eaa1d24036803f0ea6098c31f8a3f09f2155c15a843b0e862d5420b89a50e7d01066328002807700ec3a9403f80da00ee21e874880731d243a9843d00d900de21c806c806b120c0a9403382be0632012c111004900c616f80ec805f04d44e0401f817a007a013c42b085a0052012c1131895008613f832c803b24cc09f898280372ec45c5400986d6013a001c9c50012029400d895b0156029c0548a17126227d4001801f1692007200fc31d03fe2cca001c0090036011c0108a19003e266c001897f019203e450d80991866015c2cd85ad0912111200dc0211432007c4cd800312fe032400d8bd916ae26c40a3816d0132015c0cd8592803700240108a19003e266c49880af142e006c50d8099031a057c02189b0803705b41dd8a8d095100260138a05005e008450c80090836009450b848d1436271400d895b003e266c001897f01922a940028031028e058c0b78057136228442cb8071044e30ea018c18d1389009e0018021001230e40178a190836009450b848d14360d4c4e2801f133625fc0648027051600ec14e80328013271400f899b000625fc06480f90062008450c801f133600d42088a15005e009450b848d14360d4c001897f01f2009c01b858f152a00e4502844f038607340e889e513de27d450e819903b200241048a67045e138a01cc01f133600dc001897f004e03e40108a19004a285c1a9858f152a00d42088a15138a2a9400281cf0382031a01ac021143200bc0128a17091a286c4e2801b12b6007c4cd800312fe032401a85890b2200e402b4035803e266c001897f01f203244e2803181b2036c13383ce804b00bc0108a19007e271401283331429009601280211432007c4cd800312fe03e401b8349082200c402489c5018600d450983e506fa109c1e9402580422864001897f07f6007c0108a191336010450a8411073a000c4bf8025138a030c07c8037009200d450989550c3501260138af6808300bc0108a19076600fa012c01b005e008450c800312fe007c4cd841d069210840128a150d760ecc619401b80422864017801b007f122450d403586c2017a00dc0211432006c1a18353066a285a00dc03f142a010450b89c502da2a6c05a89b100360e745ab8931009200d401780211432000c4bf801f1336017c06480f9004e00dc099806f0ee6014c188804a803702d40108a19003e266c001897f013e2c6c00d806b12621e0407e804900a6017e0de803b02220052029c0c901f2009c01b81c5043d012605a85cc8083008450c801f1336000c1dd89c502da2c6c19a893106c20da461c80a0807f00fc1ad8334807f00bc010808c806b008400f899b000625fc07c8a1318720e04092402f8042286400f899b00da00bc04c8411142a00fc4e2800312fe2f8c2be8034807f00bc010801f013227144ad899b02ba00e60aa803392822842017c06d0042286400f899b000625fc06480f9004a00bc01981bd006210942f9858b01b6099c5f089c48063008450c8003006100ce03680250042286400f899b000625fc07c8027092d00be03680250042286400f899b000625fc07c8027006e17d450280211432007c4cd800312fe))) (q (q (ReplayFast.packedGroup 6 0x85201cc06d00520ad401c804880db00a461f89cc805300a4504405380ee0264029406583ba0a5a024c049000100e660f80008063001c001402d805a2732011c02b0001001e00382c5058e0ad401c80230126307c01882ab056205843488471053d00c60f780068047008c16380a680470b1c232824d058e001c15a814715a6045c01180e90ec1008e0a382c7000e0ad456882fd05ce2b4c08b83f5086a03a405f8b550eb5001e163800180fa0194000800700de0194003803505ba08ac03684690aba190c2f1806100a600c42f2802300b500c625984b5094a003a011c4eb0062008c02b400780da0f44032808d057610f435e808105ba098c31f8565000e2b0401d82f30f51029e35e806c80cb01b45188064813b027404940498b8a0122051c2cb007500464348011087a21aa050c475048d027e20c8c1e80eb2e4403a8401018602ec1c9808c80eb23e45c84041858e0ae403a40018002010204ac0010129027600081268137000415340998002231a047c001114d0236000864c810f000437e408580020afa041c00111310206000879480fb00042b0407b800220fa03cc00110b101de000890880eb000443f407180021eb2037c0010ecd01ae00087a280cb00043bc406180021efa02dc0010f15015e000878480a700043e040518002217a01bc001121900d600087c4803300044324017800222ca009c00110890046000886e801f00043dd400b80020b4a004c05312d2050448c400196c60f24004812d000213e40d880570056105c03a82550a0a155c15a800b00a21dea005c10f00b50006005800f00220b4417a80790a660002007c001001204b42998550801700240058c2d0259002e005800100220b4416781b1001e00ac4ef853d0025004600084f90a661552005c1eb001213e42418481078605dc62b8251180e0dec0ea8017059e002a000c4f90aae088400484f905a20b3c0d8812d028e015c015800104b6082c1028017002205cc11d808101a200d2008c2cf0002096c00b820504160b44004812d0056015c0a381b10022088400c823d030a040c01ac695010601ba00cc00909f2020406880611285005e0048b53025a07ac2408177036e0942000c009059e04b40f584f9000212041e18177180d000616782d1001204b40068147036200440f584f90dd6277c16a817302e214c414d800100ee0eb2000c6eb04820002008cb3505a20b3c007c18d0056015c0078010801300240c681870012063400b83c900ad005e5b18009002e003e1338691031a00345a4801916aa120464a800f0f1a1f0c2d3876907ba0a34506400f84561a44030855d0c82003c1fa8035006e1d5c3ae84e500d60a64022c3290805006634884170032043c3ab803598e61afa00cc41707be1dec15b8baf149a172c5238768802f00245b1801180221ebc3b782dd001d00460c6800d00c2152421d876b037211ac3ac400f8f5e1dbc3b082b708d50026084807d04ce06c4022806d001e004416a80090906120400b801916c61574320863f0b7228fc01a841703d601943b787ab0ec20adc2808287160a2eb2032c06d087610e42038194806b099c03d843b037d0066004848100222d545b182f6802f0024022807d09f2155c24082cf0f86005c20b8b5503e500265b180450456004416a800f00da01f413381b1021200244d589d912e6032c20d841f083a03642c7857b1726249400c85cb031e00d42ae877a806b01b413381b115d20e5c20287968033002400c82b713860c2c107826d1365006632c87770ee6095c148830e8023011408480e30022004e036806109b50046071804500fa0424241801301ce05ec2418147090201b427c8019082e315c5aa8511180e0ebc12e8c1d0021006613381b107be01d400b855d021e19042dc82890ead005e12a80708027120424180e3008a01f413381b109f205fc23e808f0786105c0f383df00ea095411685b30b6e28fc3218baf0b761dea007c4f90aae01f4133810309f2003c241848100260ee41d78309002d004e0078483059e01f41338103008a01b4084801308fa0b6433540138906051c240806d04ce05f417b822118ae2d5400883bf05260c9c00c81b70439003e167807d04ce040c022806d021200d41cb807d04ce040c0c18045001e042417b809b010a01941f2801301c900d6022800f059e01b408484f9006a0e5c1fe82fa808b01f413381b1058600ac24189ab13860b3c043811f0236272c21f804480fb01f41e48118810f00ac5bf408589f20bdc1228308806b00d4049407d879200ea03ac69100e901ee3c3810f0ed501d63e1810f0eed004e1c3840280230044041801280e7192c37382db010901c63bd805b860e1da2028cbad0ead011e5bd85fc808b0b9c1f7402d93be05644c9401f804e101a00dc36901860052007c15100e1002600d800f0d56081c007801b00f61aac4d9820b16ae270c00489bd04d609dc02b4009801e006c03d86ab0416270c0ff8b57178626cc00489dd00ea078402b802b013209bc059897314be03945668627064a273c15884990e99006e007801f09ae011c26f801b129e02a44dc802d136a075404f401f808e00b44da800f00122774022801f137202a44a78073178607c45ef837d071e0e2407d81cb13a2273c10089c3062626cc18f84990bb215d40d2826b03ae26f2023c02d136a) (ReplayFast.packedGroup 5 0x3c00d807d16e2000c4df80310d8a0ae417f807b139a1ae43f140038006003c5b880050056268c13b81d300fa1f8c00680310029000e007807d16e200144c989bf00061f8c14089cd05fa08cc362400380260bf4001401f80e60be44e640058052007c007810b032602d40528b4916f201340c68147079e29bc00d807d16e20014011809f00960bda002c0050602257200fcb49001e042c5bc804d14de009400f4029801e042c5378b4916f20134012c0650429007e1e7861f04ed003e0078081003e00a40b0802b0036307c04281630082003401582f300fa2de45a480250106013423481ec805301f409e401f831a003e03e87ea8003001c03e8001007200a417a8417001e007c3b4803100ce028a00fc00f000201f400f400f80c2000401a82630c8216e401c802900de0bd420b83f904d2003c0d4803a805300040248029082e307c022402980520ad402480390002305c08b8c1f00761b7c13d862f0f4a1ebc2fc84470f0e1a445aa8b6506e21e32024c001006a07bc035802905660ad408b807108e60a9402a837100ae016c5aa8891082d00e603e8038808b00ec13d81f6803f09ec05180308033002c08e808e8027007c037801900a2114c009401f813a00c402282e7003e06345678ad50085007e000827b0145006600c801f008b2b943b4401f806202741738acf15aa121400f4019831a027400c8051090e06ea009cb550025010e0a3805f00d2321a017c4070101007e040802f15ce03dc031805d003d00be04e818d00fa22da00ecc0716aa097459040038006007417f89be8047010c57782f68017008c096800b008a02540008023013a01241988103027200bc4d3814f16ae251a024c02305f10116011818c807b2d341f6809703d100e60c680a0804f01f4567401b80fa000a00ac43f00f1001e00380ff00a5001e003885711fe0b8c47f80391112006c3f3885700a6009c4188527002a18d431785b9031e0a1c31882f1035a0a8c13e880a804f23fc01c888900361f9c01e82f51016148431f8565004e003201ec039183e222201cc01b0fce00e416b8856807323fc006885704ca311c013401b91de006c00380268037215c317818f15ea23fa00ac01b02ea014c560854d11ea13bc00a4027803605d40298ac108a223d400ac0151149006e22c8052802b241c51e862703be00540fc8027008900563138b4b055e0bcc51e81df065200e406780dd01a2005404583930902014c00d80b90302054402c843d0fcd00e651e81a7065204a4070803c800f001c029401d803a0ad4014cad1000100764e6801d0216050c4c1401d94de0ad401489cd00da00e41e7801d04e6)) (q (ReplayFast.packedGroup 4 0x16001800b00560034004827100fa2dc40028c8706e60b2c101821304160bdc00781810022004c0d783e4802713d429a862a80232d54240400f82fa2c3c03f400980fa003c0028008801f002c0158003001e30fc436400f800a01f4351400b80fa0274002818d00850016001800b00fa001456a800e800b002c03e8005000600ac0068013002a31f4008845d002e0a2c15a8455087e024403c40178006001403e802b001a004c00a8c7d002205dc1b9401196760d9c1ed82cb002100560b08b670a6e2ce40274013800a00ba008c08b0031002e005809b006d002e22a8003001a05740448ad5004d00160018005055201f45b8800b183e00ac56b8087013a01740238653005a2e9c2508628801f02741738ace8017000c002807d16e20aa4165802b15ae021c04e805d07e1001600280031782002c1338275001e01f449681f516e215045118a0913d20404627802113e2065c0d0400f800607ac5e0800b000a09d403e8541001e00440858161007e00cc5378a2a802301f400684f509aa04bc605836902ee07a400e803c801f063400f400580062dac112842b00ea01f40028ad5183e007a002cb6b001a0b2c5b58275076e045c15a800f0df20012007c45508a6210c00884f3002d00161cc845716ea0e4a001c005000614dc14f4003800a) (ReplayFast.packedGroup 1 0x2001c005802b00060024138800500fa01d40858541011a02041798b2b0325)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16330 : (runProg 6 (evenMask 217) (s16330,get4 s16330 0) p16330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h86 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16330 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5277 u107 107) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1108 86),(R Z7686 u64 64),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2177,Z3756⟩,⟨⟨(R u65 Z219 65),(R (R Z5558 u107 107) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1347,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z4196 u91 91)⟩,⟨⟨(R u4 Z566 4),(R (R Z5837 u109 109) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u32 Z1608 32),(R u53 Z2808 53),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z753,Z7142,Z753,Z753⟩,Z1937,Z3384,(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5355 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z7784,Z1129,Z1129⟩,Z2253,Z3835⟩,⟨⟨Z330,(R (R Z5673 u107 107) u112 112),Z330,Z330⟩,Z1469,Z2602,(R Z4314 u91 91)⟩,⟨⟨Z620,(R Z6787 u16 16),Z620,Z620⟩,Z1736,(R (R u57 Z2929 57) u59 59),(R (R Z4747 u78 78) u120 120)⟩,⟨⟨(R Z885 u22 22),Z7280,(R Z885 u22 22),(R Z885 u22 22)⟩,Z1984,Z3446,(R (R (R Z4872 u78 78) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5430 u91 91) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1173,(R u46 Z2353 46),Z3883⟩,⟨⟨(R u68 Z377 68),(R (R Z5731 u109 109) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1510,(R u53 Z2721 53),Z4472⟩,⟨⟨(R u46 Z670 46),(R Z6916 u64 64),(R u46 Z670 46),(R u46 Z670 46)⟩,(R (R Z1817 u107 107) u115 115),(R u124 (R Z3104 u122 122) 124),(R Z4785 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z7444 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2016,Z3591,(R (R Z4899 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u57 Z1239 57),Z2403,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5798 u107 107) u112 112) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 Z1559 32),(R u117 Z2751 117),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨Z734,(R Z7026 u64 64),Z734,Z734⟩,(R u68 Z1857 68),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7488 u16 16) u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2052,Z3647,(R (R Z5022 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5287 u109 109) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1115 86),(R Z7704 u64 64),(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3778⟩,⟨⟨(R u86 Z264 86),(R (R Z5562 u109 109) u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,(R Z1364 u59 59),(R u46 Z2455 46),(R Z4226 u112 112)⟩,⟨⟨(R u68 Z581 68),(R (R Z5848 u112 112) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R u32 Z1628 32) u64 64),(R u53 Z2818 53),(R Z4714 u120 120)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7173 u16 16),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1954,Z3412,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5383 u107 107) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,Z7820,Z1146,Z1146⟩,(R Z2267 u60 60),Z3861⟩,⟨⟨(R u4 Z340 4),(R (R Z5686 u109 109) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1476,(R (R Z2611 u113 113) u122 122),(R (R Z4337 u91 91) u109 109)⟩,⟨⟨(R Z646 u78 78),Z6803,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1755,(R u57 Z2954 57),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u86 Z908 86),(R Z7298 u16 16),(R u86 Z908 86),(R u86 Z908 86)⟩,Z2001,Z3493,(R (R Z4877 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5465 u91 91) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1177,(R u46 Z2357 46),(R Z3976 u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R Z5761 u109 109) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1519,(R u53 Z2725 53),(R Z4498 u120 120)⟩,⟨⟨Z716,(R Z6937 u16 16),Z716,Z716⟩,(R u4 Z1827 4),(R u57 (R u53 Z3123 53) 57),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R u4 Z984 4),(R Z7456 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2022,Z3613,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5524 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1290,Z2407,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z512,(R (R Z5816 u107 107) u127 127),Z512,Z512⟩,Z1564,(R u53 Z2755 53),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z738,(R Z7067 u64 64),Z738,Z738⟩,(R u68 Z1863 68),Z3339,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u53 Z1038 53),(R Z7538 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2079 u120 120),Z3686,(R Z5034 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5296 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1121 86),(R Z7740 u64 64),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2198,Z3794⟩,⟨⟨Z302,(R (R Z5567 u112 112) u115 115),Z302,Z302⟩,(R u32 Z1405 32),(R (R Z2479 u16 16) u64 64),Z4274⟩,⟨⟨(R u68 Z589 68),(R Z6733 u16 16),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1659,(R u117 Z2848 117),(R Z4735 u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z7199 u16 16),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R Z1971 u110 110),Z3422,(R (R Z4860 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5393 u109 109) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,Z7834,Z1158,Z1158⟩,(R u46 Z2299 46),Z3874⟩,⟨⟨(R u4 Z353 4),(R (R Z5704 u120 120) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1498 u89 89) u125 125),(R Z2639 u59 59),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6847 u64 64),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1765,(R u124 (R u123 Z3084 123) 124),(R (R Z4775 u78 78) u107 107)⟩,⟨⟨Z938,(R Z7361 u64 64),Z938,Z938⟩,Z2007,Z3503,(R (R Z4883 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1181,(R u46 Z2362 46),(R Z3988 u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z5772 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u86 Z1544 86),(R u53 Z2732 53),(R Z4540 u120 120)⟩,⟨⟨Z720,(R (R Z6945 u16 16) u64 64),Z720,Z720⟩,(R u4 Z1834 4),(R (R Z3206 u122 122) u125 125),(R (R Z4795 u78 78) u120 120)⟩,⟨⟨(R u4 Z990 4),(R Z7471 u16 16),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2027,Z3619,(R (R Z4959 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5534 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1326,Z2412,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z518,(R (R Z5821 u109 109) u112 112),Z518,Z518⟩,Z1571,(R u117 Z2784 117),(R (R Z4636 u109 109) u120 120)⟩,⟨⟨Z743,(R Z7073 u16 16),Z743,Z743⟩,(R u53 Z1885 53),Z3353,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z7604 u64 64),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u57 Z2086 57),Z3725,(R (R Z5041 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5320 u91 91) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1125 86),(R Z7762 u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2242,Z3828⟩,⟨⟨Z316,(R Z5586 u127 127),Z316,Z316⟩,(R u124 Z1436 124),Z2576,Z4290⟩,⟨⟨Z602,(R Z6778 u64 64),Z602,Z602⟩,(R u65 Z1698 65),(R Z2883 u64 64),(R Z4740 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z7247 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1975 u110 110),Z3428,(R (R (R Z4868 u78 78) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5402 u112 112) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1163,(R u46 Z2349 46),Z3879⟩,⟨⟨(R u68 Z367 68),(R (R Z5721 u107 107) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1503 32),(R Z2692 u60 60),Z4398⟩,⟨⟨Z660,(R Z6882 u64 64),Z660,Z660⟩,Z1790,(R u124 Z3095 124),(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z7431 u16 16),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2011,Z3575,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5486 u91 91) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1202 32),(R u46 Z2367 46),(R Z3995 u78 78)⟩,⟨⟨Z462,(R (R (R Z5792 u107 107) u109 109) u120 120),Z462,Z462⟩,(R u32 Z1555 32),(R u117 Z2740 117),(R (R Z4589 u107 107) u109 109)⟩,⟨⟨Z724,Z6989,Z724,Z724⟩,(R u68 Z1848 68),(R (R Z3232 u59 59) u64 64),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z7480 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2032,Z3639,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5544 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1337 u89 89) u122 122),Z2417,Z4116⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u117 (R u86 Z2788 86) 117),(R Z4650 u112 112)⟩,⟨⟨Z748,(R Z7117 u64 64),Z748,Z748⟩,(R u117 Z1907 117),Z3375,(R Z4824 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z7666 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u46 Z2141 46),Z3733,(R (R Z5221 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5278 u107 107) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1110 86),(R Z7687 u64 64),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3758⟩,⟨⟨(R Z249 u22 22),(R (R Z5559 u109 109) u112 112),(R Z249 u22 22),(R Z249 u22 22)⟩,Z1349,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z4198⟩,⟨⟨(R u68 Z574 68),(R Z5841 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u32 Z1611 32),(R u53 Z2809 53),(R Z4678 u120 120)⟩,⟨⟨Z754,(R Z7144 u64 64),Z754,Z754⟩,(R u46 Z1939 46),Z3385,(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5365 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R Z7790 u64 64),Z1134,Z1134⟩,Z2255,Z3837⟩,⟨⟨Z332,(R (R Z5680 u109 109) u112 112),Z332,Z332⟩,Z1470,(R (R Z2607 u113 113) u122 122),(R Z4322 u91 91)⟩,⟨⟨Z621,(R Z6788 u16 16),Z621,Z621⟩,Z1743,(R u57 Z2951 57),(R Z4749 u78 78)⟩,⟨⟨(R Z887 u22 22),(R Z7295 u16 16),(R Z887 u22 22),(R Z887 u22 22)⟩,Z1986,Z3465,(R (R Z4874 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5446 u91 91) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1174,(R u46 Z2354 46),Z3884⟩,⟨⟨(R u68 Z378 68),(R (R Z5734 u112 112) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1512 32),(R u53 Z2722 53),(R Z4482 u109 109)⟩,⟨⟨(R u46 Z671 46),(R Z6917 u16 16),(R u46 Z671 46),(R u46 Z671 46)⟩,Z1818,(R u57 (R u53 Z3110 53) 57),(R Z4787 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z7450 u16 16),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2018,Z3593,(R (R (R Z4900 u78 78) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u57 Z1242 57),Z2404,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R Z488 u78 78),(R (R Z5800 u107 107) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u32 Z1560 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4606 u107 107) u120 120)⟩,⟨⟨Z735,Z7028,Z735,Z735⟩,(R u68 Z1859 68),Z3319,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z7511 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2060,Z3651,(R (R Z5028 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5288 u109 109) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1116 86),Z7710,(R u86 Z1116 86),(R u86 Z1116 86)⟩,Z2190,Z3780⟩,⟨⟨(R u86 Z270 86),(R Z5564 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,Z1394,(R u46 Z2456 46),Z4230⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u53 Z2819 53),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7191 u16 16),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1962,Z3413,(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5389 u107 107) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z7822 u64 64),Z1151,Z1151⟩,(R u124 Z2282 124),Z3866⟩,⟨⟨(R u4 Z341 4),(R (R Z5689 u112 112) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1495 u89 89) u125 125),Z2623,(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6828 u64 64),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1760,(R u57 Z2955 57),(R Z4770 u78 78)⟩,⟨⟨Z914,(R Z7304 u16 16),Z914,Z914⟩,Z2002,Z3495,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5466 u91 91) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1178,(R u46 Z2358 46),(R Z3982 u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z5766 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u86 Z1531 86),(R u53 Z2726 53),(R Z4510 u127 127)⟩,⟨⟨Z717,(R Z6940 u16 16),Z717,Z717⟩,(R u4 Z1828 4),Z3158,(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z7458 u16 16),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2023,Z3614,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5525 u112 112),Z175,Z175⟩,Z1299,Z2408,(R Z4042 u78 78)⟩,⟨⟨Z514,(R (R Z5817 u109 109) u112 112),Z514,Z514⟩,Z1566,(R u53 Z2756 53),(R Z4626 u109 109)⟩,⟨⟨Z739,(R Z7068 u16 16),Z739,Z739⟩,(R u68 Z1864 68),Z3341,(R Z4814 u78 78)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z7577 u64 64),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R (R Z2080 u112 112) u120 120),Z3689,(R (R Z5035 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5297 u112 112) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1122 86),(R Z7747 u64 64),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2207,Z3803⟩,⟨⟨Z303,(R (R Z5568 u112 112) u120 120),Z303,Z303⟩,(R u32 Z1406 32),(R u57 (R u53 Z2512 53) 57),(R Z4281 u109 109)⟩,⟨⟨(R u68 Z590 68),Z6745,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u1 Z1663 1),Z2878,(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z7201 u16 16) u64 64),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R Z1972 u110 110),Z3424,(R (R Z4861 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5395 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1160,(R Z7841 u64 64),Z1160,Z1160⟩,(R u46 Z2302 46),Z3875⟩,⟨⟨(R u68 Z361 68),(R Z5707 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1499 u89 89) u125 125),Z2666,(R Z4362 u91 91)⟩,⟨⟨Z657,(R Z6855 u64 64),Z657,Z657⟩,Z1782,(R u124 (R u123 Z3085 123) 124),(R (R Z4776 u78 78) u109 109)⟩,⟨⟨Z940,(R Z7408 u16 16),Z940,Z940⟩,Z2008,Z3538,(R (R (R Z4884 u78 78) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1182,(R u46 Z2363 46),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z5773 u112 112) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2735 53),(R Z4552 u127 127)⟩,⟨⟨Z721,Z6956,Z721,Z721⟩,(R u4 Z1836 4),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4797 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z7474 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2028,Z3620,(R (R Z4965 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5535 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1328,Z2413,Z4060⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5822 u109 109) u112 112) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1572,(R u117 Z2785 117),(R Z4642 u109 109)⟩,⟨⟨Z745,(R Z7079 u16 16),Z745,Z745⟩,(R u53 Z1887 53),Z3355,(R Z4820 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z7642 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u57 Z2089 57),Z3726,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5332 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1126 86),(R Z7767 u64 64),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2243,Z3829⟩,⟨⟨Z327,(R Z5662 u127 127),Z327,Z327⟩,(R (R Z1441 u91 91) u96 96),Z2581,(R Z4298 u120 120)⟩,⟨⟨Z603,(R Z6779 u16 16),Z603,Z603⟩,(R (R Z1706 u105 105) u113 113),(R u57 Z2918 57),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z7256 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1976 u110 110),Z3430,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5422 u91 91) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1164,(R u46 Z2350 46),Z3880⟩,⟨⟨(R u68 Z371 68),(R (R Z5724 u107 107) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1504 32),(R u124 Z2706 124),(R Z4406 u120 120)⟩,⟨⟨(R u46 Z661 46),Z6898,(R u46 Z661 46),(R u46 Z661 46)⟩,(R Z1813 u107 107),(R u124 Z3096 124),(R Z4782 u78 78)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z7433 u16 16) u64 64),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,Z2012,Z3585,(R Z4892 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5488 u91 91) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u86 Z1209 86),(R u46 Z2368 46),(R Z3996 u78 78)⟩,⟨⟨Z464,(R (R Z5794 u107 107) u109 109),Z464,Z464⟩,(R u32 Z1556 32),(R u117 Z2741 117),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R Z728 u16 16),(R Z7000 u64 64),(R Z728 u16 16),(R Z728 u16 16)⟩,(R u68 Z1851 68),(R (R Z3233 u59 59) u64 64),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7482 u16 16) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2033,Z3641,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5551 u107 107) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1338 u89 89) u122 122),Z2418,(R Z4118 u127 127)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1603 u96 96) u127 127),(R u117 (R u86 Z2789 86) 117),(R (R Z4654 u112 112) u115 115)⟩,⟨⟨Z749,Z7126,Z749,Z749⟩,(R u117 Z1909 117),Z3376,(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u86 Z1103 86),(R Z7672 u64 64),(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u46 Z2149 46),Z3735,(R Z5228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5285 u109 109) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1113 86),(R Z7696 u64 64),(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R (R Z2184 u105 105) u110 110),Z3763⟩,⟨⟨Z250,(R Z5560 u109 109),Z250,Z250⟩,Z1358,(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z4220 u107 107)⟩,⟨⟨(R u68 Z577 68),(R (R Z5842 u112 112) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u32 Z1617 32),(R u53 Z2810 53),Z4686⟩,⟨⟨Z756,Z7150,Z756,Z756⟩,(R u46 Z1942 46),Z3386,(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5375 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R Z7795 u64 64),Z1135,Z1135⟩,Z2264,Z3841⟩,⟨⟨Z334,(R (R Z5683 u109 109) u120 120),Z334,Z334⟩,Z1471,(R (R Z2608 u113 113) u122 122),(R Z4330 u91 91)⟩,⟨⟨Z637,(R Z6790 u16 16),Z637,Z637⟩,Z1749,(R u57 Z2952 57),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R Z890 u22 22),(R Z7296 u16 16),(R Z890 u22 22),(R Z890 u22 22)⟩,Z1995,Z3488,(R (R (R Z4875 u78 78) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5452 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1175,(R u46 Z2355 46),Z3885⟩,⟨⟨(R u68 Z379 68),(R (R Z5737 u112 112) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1513 32),(R u53 Z2723 53),(R Z4486 u112 112)⟩,⟨⟨(R u46 Z672 46),(R Z6935 u16 16),(R u46 Z672 46),(R u46 Z672 46)⟩,(R u4 Z1822 4),(R u57 (R u53 Z3116 53) 57),(R Z4788 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z7452 u16 16) u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2020,Z3595,(R (R Z4903 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5508 u91 91) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u57 Z1248 57),Z2405,(R (R Z4030 u78 78) u115 115)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5801 u107 107) u112 112) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,(R u32 Z1562 32),Z2753,(R (R Z4620 u107 107) u127 127)⟩,⟨⟨Z736,(R Z7035 u64 64),Z736,Z736⟩,(R u68 Z1860 68),Z3331,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z7530 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2077 u112 112) u120 120),Z3683,(R (R Z5029 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5291 u109 109) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1118 86),Z7720,(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2194,Z3787⟩,⟨⟨(R Z276 u78 78),(R (R Z5565 u109 109) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u32 Z1395 32),Z2459,(R Z4250 u127 127)⟩,⟨⟨(R u68 Z586 68),(R (R Z5852 u112 112) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u53 Z2820 53),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z7192 u16 16),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z1963,Z3415,(R (R Z4858 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5390 u109 109) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,Z7824,Z1153,Z1153⟩,(R u124 Z2284 124),Z3868⟩,⟨⟨(R u4 Z346 4),(R Z5691 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R Z1496 u89 89) u125 125),(R Z2634 u59 59),(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z6836,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1761,(R u57 Z2956 57),(R Z4772 u78 78)⟩,⟨⟨Z917,(R (R Z7306 u16 16) u64 64),Z917,Z917⟩,Z2004,Z3498,(R (R Z4881 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1179,(R u46 Z2360 46),(R Z3984 u78 78)⟩,⟨⟨(R u1 Z398 1),(R (R Z5767 u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1533,(R u53 Z2728 53),(R Z4520 u107 107)⟩,⟨⟨Z718,(R Z6941 u16 16),Z718,Z718⟩,(R u4 Z1831 4),(R Z3180 u64 64),(R Z4793 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z7460 u16 16) u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2025,Z3615,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5528 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1302,Z2409,(R Z4044 u78 78)⟩,⟨⟨Z515,(R (R (R Z5818 u109 109) u112 112) u115 115),Z515,Z515⟩,Z1568,(R u53 Z2758 53),(R Z4628 u109 109)⟩,⟨⟨Z740,(R Z7070 u16 16),Z740,Z740⟩,Z1871,Z3351,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z7587 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R (R Z2081 u112 112) u120 120),Z3719,(R (R Z5038 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5303 u115 115) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1123 86),(R Z7753 u64 64),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R Z2210 u59 59),Z3823⟩,⟨⟨Z307,(R Z5570 u112 112),Z307,Z307⟩,(R Z1418 u60 60),(R u57 (R u53 Z2518 53) 57),(R Z4282 u109 109)⟩,⟨⟨(R u68 Z592 68),(R Z6747 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u65 Z1689 65),(R Z2880 u64 64),(R Z4737 u78 78)⟩,⟨⟨Z811,(R Z7226 u64 64),Z811,Z811⟩,Z1973,Z3425,(R Z4866 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5396 u109 109) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,(R Z7852 u64 64),Z1161,Z1161⟩,(R u46 Z2304 46),Z3876⟩,⟨⟨(R u68 Z365 68),(R (R Z5717 u107 107) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1500,Z2667,Z4374⟩,⟨⟨Z658,(R Z6862 u64 64),Z658,Z658⟩,Z1787,(R u124 (R u123 Z3086 123) 124),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R Z966 u115 115),(R Z7420 u16 16),(R Z966 u115 115),(R Z966 u115 115)⟩,Z2009,Z3539,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5482 u91 91) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1191 32),(R u46 Z2364 46),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z459,(R (R (R Z5789 u107 107) u109 109) u112 112),Z459,Z459⟩,Z1553,(R u53 Z2736 53),(R Z4574 u120 120)⟩,⟨⟨Z722,(R Z6970 u64 64),Z722,Z722⟩,(R u4 Z1837 4),(R (R Z3208 u110 110) u125 125),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z7476 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2029,Z3635,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5538 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1331,Z2414,(R Z4092 u109 109)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5824 u109 109) u120 120),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1593,(R u117 (R u86 Z2786 86) 117),(R Z4644 u109 109)⟩,⟨⟨Z746,(R (R Z7081 u16 16) u64 64),Z746,Z746⟩,(R u117 Z1900 117),Z3359,(R (R Z4821 u78 78) u115 115)⟩,⟨⟨(R u117 Z1064 117),(R Z7651 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 Z2095 57),Z3729,(R Z5208 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5333 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1127 86),(R Z7768 u64 64),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2247,Z3830⟩,⟨⟨Z328,(R Z5664 u109 109),Z328,Z328⟩,Z1447,Z2582,Z4306⟩,⟨⟨Z609,(R Z6783 u16 16),Z609,Z609⟩,Z1734,(R u57 Z2927 57),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z7264 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,Z3441,(R (R Z4870 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5424 u91 91) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1165,(R u46 Z2351 46),Z3881⟩,⟨⟨(R u68 Z372 68),(R (R Z5725 u109 109) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1506,(R u124 Z2707 124),Z4414⟩,⟨⟨(R u46 Z662 46),(R Z6902 u16 16),(R u46 Z662 46),(R u46 Z662 46)⟩,(R (R Z1815 u107 107) u115 115),(R u124 Z3097 124),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z970,(R Z7441 u16 16),Z970,Z970⟩,Z2013,Z3586,(R (R (R Z4894 u78 78) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u86 Z1211 86),Z2401,(R Z4008 u78 78)⟩,⟨⟨Z470,(R (R (R Z5795 u107 107) u109 109) u127 127),Z470,Z470⟩,(R u32 Z1557 32),(R u117 Z2744 117),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨Z732,(R Z7008 u64 64),Z732,Z732⟩,(R u68 Z1853 68),(R (R Z3234 u59 59) u64 64),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R u68 Z1010 68),(R Z7486 u16 16),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2038,Z3644,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5552 u107 107) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1339 u89 89) u122 122),Z2420,(R Z4120 u127 127)⟩,⟨⟨(R u4 Z555 4),(R (R Z5833 u109 109) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),Z2806,(R (R Z4658 u112 112) u120 120)⟩,⟨⟨Z751,(R Z7127 u64 64),Z751,Z751⟩,Z1924,Z3380,(R Z4839 u78 78)⟩,⟨⟨(R u86 Z1104 86),(R Z7677 u64 64),(R u86 Z1104 86),(R u86 Z1104 86)⟩,Z2151,Z3739,(R Z5234 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5286 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1114 86),Z7702,(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3775⟩,⟨⟨(R Z251 u22 22),(R (R Z5561 u109 109) u115 115),(R Z251 u22 22),(R Z251 u22 22)⟩,(R Z1363 u59 59),(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z4222 u109 109)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5843 u112 112) u115 115) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u32 (R Z1627 u16 16) 32),(R u53 Z2817 53),(R Z4690 u127 127)⟩,⟨⟨Z757,(R Z7171 u64 64),Z757,Z757⟩,Z1951,Z3390,(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5382 u107 107) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R Z7807 u64 64),Z1137,Z1137⟩,(R Z2266 u60 60),Z3854⟩,⟨⟨(R u4 Z335 4),(R Z5685 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1473,(R Z2609 u113 113),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z639,(R (R Z6792 u16 16) u64 64),Z639,Z639⟩,Z1750,(R u57 Z2953 57),(R Z4768 u78 78)⟩,⟨⟨(R u86 Z897 86),(R Z7297 u16 16),(R u86 Z897 86),(R u86 Z897 86)⟩,Z1998,Z3489,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5456 u91 91) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1176,(R u46 Z2356 46),Z3886⟩,⟨⟨Z387,(R (R Z5749 u120 120) u127 127),Z387,Z387⟩,(R u32 Z1516 32),(R u53 Z2724 53),Z4490⟩,⟨⟨Z705,(R Z6936 u16 16),Z705,Z705⟩,(R u4 Z1825 4),(R u57 (R u53 Z3122 53) 57),(R (R Z4790 u78 78) u107 107)⟩,⟨⟨(R u4 Z982 4),(R Z7455 u16 16),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2021,Z3596,Z4938⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5521,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1288,Z2406,(R (R Z4032 u78 78) u115 115)⟩,⟨⟨Z493,(R (R Z5806 u107 107) u127 127),Z493,Z493⟩,(R u32 Z1563 32),(R u53 Z2754 53),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨Z737,(R Z7053 u16 16),Z737,Z737⟩,(R u68 Z1862 68),Z3337,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z1023,Z7536,Z1023,Z1023⟩,(R Z2078 u112 112),Z3684,(R (R Z5032 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5294 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),(R Z7731 u64 64),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2196,Z3789⟩,⟨⟨Z281,(R Z5566 u112 112),Z281,Z281⟩,Z1396,(R u46 Z2465 46),Z4258⟩,⟨⟨(R u68 Z587 68),(R Z6730 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R u53 Z2821 53),(R Z4730 u127 127)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z7193 u16 16),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1966,Z3417,(R (R Z4859 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5392 u109 109) u115 115),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1156,(R Z7831 u64 64),Z1156,Z1156⟩,(R (R Z2290 u107 107) u112 112),Z3873⟩,⟨⟨(R u4 Z347 4),(R (R Z5692 u112 112) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1497 u125 125),(R Z2635 u59 59),(R Z4346 u91 91)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z6838 u64 64),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1762,(R u124 (R u123 Z3083 123) 124),(R Z4774 u78 78)⟩,⟨⟨Z935,(R Z7342 u64 64),Z935,Z935⟩,Z2005,Z3501,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5477 u91 91) u107 107) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1180,(R u46 Z2361 46),(R Z3986 u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R Z5770 u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u86 Z1535 86),(R u53 Z2729 53),(R Z4538 u120 120)⟩,⟨⟨Z719,(R Z6943 u16 16),Z719,Z719⟩,(R u4 Z1833 4),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4794 u78 78) u115 115)⟩,⟨⟨(R u4 Z989 4),(R Z7465 u16 16),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2026,Z3617,(R (R Z4958 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5530,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1305,Z2411,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z517,(R (R (R Z5819 u109 109) u112 112) u120 120),Z517,Z517⟩,Z1569,(R u53 Z2761 53),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z741,(R Z7072 u16 16),Z741,Z741⟩,(R u53 Z1879 53),Z3352,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z7596 u64 64),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R (R Z2082 u112 112) u120 120),Z3722,(R Z5040 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5319 u91 91) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1124 86),(R Z7758 u64 64),(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R Z2212 u59 59),Z3826⟩,⟨⟨Z315,(R (R Z5571 u112 112) u127 127),Z315,Z315⟩,(R u124 Z1435 124),Z2560,(R Z4283 u109 109)⟩,⟨⟨Z599,(R Z6764 u16 16),Z599,Z599⟩,(R u65 Z1692 65),(R Z2881 u64 64),(R Z4739 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z7237 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1974 u110 110),Z3427,(R (R Z4867 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5401 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1162,Z2321,Z3877⟩,⟨⟨(R u68 Z366 68),(R (R Z5718 u107 107) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1501 32),Z2670,Z4382⟩,⟨⟨(R u46 Z659 46),(R Z6873 u64 64),(R u46 Z659 46),(R u46 Z659 46)⟩,Z1789,(R u124 (R u123 Z3088 123) 124),(R Z4778 u78 78)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z7422 u16 16) u64 64),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2010,Z3540,(R (R Z4887 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1200 32),(R u46 Z2365 46),(R Z3994 u78 78)⟩,⟨⟨Z461,(R (R Z5790 u107 107) u109 109),Z461,Z461⟩,(R u32 Z1554 32),(R u117 Z2737 117),Z4582⟩,⟨⟨Z723,(R Z6981 u64 64),Z723,Z723⟩,(R u4 Z1838 4),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7478 u16 16) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2030,Z3637,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5543 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1336 u89 89) u122 122),Z2415,(R Z4108 u120 120)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5827 u109 109) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u117 Z2787 117),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z747,Z7093,Z747,Z747⟩,(R u117 Z1903 117),Z3373,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨(R u117 Z1067 117),(R Z7659 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2136,Z3732,(R (R Z5215 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5338,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1128 86),(R Z7781 u64 64),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2249,Z3833⟩,⟨⟨Z329,(R (R Z5672 u107 107) u109 109),Z329,Z329⟩,Z1455,Z2598,(R Z4310 u127 127)⟩,⟨⟨Z615,(R Z6784 u16 16),Z615,Z615⟩,Z1735,(R u57 Z2928 57),(R (R Z4746 u78 78) u115 115)⟩,⟨⟨Z864,Z7275,Z864,Z864⟩,Z1982,Z3445,(R (R (R Z4871 u78 78) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5429 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1169,(R u46 Z2352 46),Z3882⟩,⟨⟨(R u68 Z373 68),(R (R Z5728 u109 109) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1507,(R (R Z2715 u115 115) u120 120),(R Z4418 u127 127)⟩,⟨⟨Z669,Z6914,Z669,Z669⟩,(R (R Z1816 u107 107) u115 115),(R u124 Z3098 124),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R u4 Z973 4),(R (R Z7443 u16 16) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2014,Z3589,(R (R Z4896 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5492 u91 91) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1233 u96 96) u120 120),Z2402,(R (R Z4016 u78 78) u107 107)⟩,⟨⟨Z476,(R (R Z5796 u107 107) u112 112),Z476,Z476⟩,(R u32 Z1558 32),(R u117 Z2745 117),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z733,(R Z7021 u64 64),Z733,Z733⟩,(R u68 Z1854 68),(R Z3235 u64 64),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7487 u16 16) u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2044,Z3645,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5557 u107 107),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1346,Z2423,(R Z4194 u91 91)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1607 32),(R u53 Z2807 53),(R Z4668 u112 112)⟩,⟨⟨Z752,(R Z7136 u64 64),Z752,Z752⟩,(R u46 Z1935 46),Z3382,(R (R Z4840 u78 78) u107 107)⟩,⟨⟨(R u86 Z1105 86),(R Z7681 u64 64),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u46 Z2154 46),Z3753,(R Z5269 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16330 ok16330)
