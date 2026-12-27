import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s26464 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144001175697211422) (lf 155659) (lf 155659)) (node (lf 10773132748219717271556) (lf 9371909846634584522782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124497688531386380) (lf 9372081028500401651824) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8892402629997261095088) (lf 6789194540624220913696) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 131950455947342) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 9298239971626505338924) (lf 11879637135) (lf 11879637135)) (node (lf 12544308436063486509076) (lf 990873291277369356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436586065756220) (lf 7674701319752812838968) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 83418980840614172431630340) (lf 810742494416699420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 1080981565829988406) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944788) (lf 8559982882616152113166) (lf 138553297944788) (lf 138553297944788)) (lf 3408183)) (node (node (lf 33537319477275) (lf 1035945568885194780) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515681) (lf 9372081008709192351820) (lf 1515681) (lf 1515681)) (node (lf 893027) (lf 990910675210141716) (lf 893027) (lf 893027)) (lf 3408249))) (node (node (node (lf 1335443) (lf 1035926877187244037) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 8855247897879028072492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 1130511269347491872) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 936836688792485920) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 116557159006292) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 8855355988668131672116) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 720652910220017676) (lf 48934106587207) (lf 48934106587207)) (node (lf 3416479) (lf 990910679236673616) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532435) (lf 963869282075574300) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308765289616048152) (lf 9371864826031473524794) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107553823) (lf 936826793187835918) (lf 6107553823) (lf 6107553823)) (lf 3195205)) (node (node (lf 18144022421519) (lf 6641602572536254922782) (lf 18144022421519) (lf 18144022421519)) (node (lf 117111747322053) (lf 119854821228622) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958059) (lf 747680005542428694) (lf 1958059) (lf 1958059)) (lf 3408255))) (node (node (node (lf 581639) (lf 131950321729590) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 837764096744439852) (lf 12416589993) (lf 12416589993)) (node (lf 7583965263) (lf 138002668585020) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 8560226086891635212320) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1035947767908483077) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 963869284357554228) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (lf 3293461)) (node (node (lf 5973155865) (lf 918836583665713180) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 9298122885732774887482) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134156258181284) (lf 6493974571253223391252) (lf 134156258181284) (lf 134156258181284)) (lf 3359067)) (node (node (lf 88521357615255) (lf 86869472100382) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286983) (lf 9298122900026426048596) (lf 5973286983) (lf 5973286983)) (node (lf 1941709) (lf 7010483408616565243930) (lf 1941709) (lf 1941709)) (lf 119855827861532))) (node (node (node (lf 1646725) (lf 1144016568860000314) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 5534662810227242549260) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466164312) (lf 7674674293757002055728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 1144052852743716988) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1080976068271767606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 7674512145478718750734) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 50031738740763) (lf 1144026463994478620) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 112158239735884) (lf 69823216672799) (lf 69823216672799)) (node (lf 1108016365787996358) (lf 990888684977258516) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3359083)) (node (node (lf 2214846493) (lf 981871586225799198) (lf 2214846493) (lf 2214846493)) (node (lf 15638077641) (lf 1035945570093285462) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 990899680496353306) (lf 2089199) (lf 2089199)) (lf 837756401035460638)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764097616855084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9371927861033094037534) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301387) (lf 138003474448404) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 138546787237895) (lf 1155085) (lf 1155085)) (node (lf 11476983951) (lf 9372080991117006307372) (lf 11476983951) (lf 11476983951)) (node (lf 121510599237829) (lf 675616913946230796) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980484317) (lf 972881979022753852) (lf 16980484317) (lf 16980484317))) (node (node (lf 810731505810817156) (lf 94563234840604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1080983764853276726) (lf 31339772698647) (lf 31339772698647)) (node (lf 745551) (lf 7010483402019495477262) (lf 745551) (lf 745551)) (lf 3277113)) (node (node (lf 18143888187405) (lf 1144031961552699420) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1080980466318344270) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 7010456384819777716246) (lf 909387) (lf 909387)) (lf 3506553))) (node (node (node (lf 1089541) (lf 1144013270325116980) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 837764092583657516) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 138003474546720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389599349) (lf 7231979448788838760480) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956875) (lf 981902375437156438) (lf 9731956875) (lf 9731956875)) (node (lf 1450157) (lf 1035926877187457076) (lf 1450157) (lf 1450157)) (node (lf 119311441748167) (lf 990879888347234316) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 963857191877664902) (lf 1135006070465789980) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 1035930175722340410) (lf 1531963) (lf 1531963)) (node (lf 8523472927) (lf 8560226076996030562318) (lf 8523472927) (lf 8523472927)) (lf 3375437)) (node (node (lf 2214846479) (lf 8486276979910565527582) (lf 2214846479) (lf 2214846479)) (node (lf 7822338331541218279556) (lf 126451891093582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1126030764565676202) (lf 828744798835245078) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3539327))) (node (node (node (lf 1630343) (lf 139646903238710) (lf 1630343) (lf 1630343)) (node (lf 3959791659) (lf 7822338316140471222316) (lf 3959791659) (lf 3959791659)) (node (lf 132505178579089) (lf 16846127164) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 7969786163542802956324) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 1144034161180262490) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 9371927873127721943092) (lf 3691405347) (lf 3691405347)) (node (lf 8120901717) (lf 936825693676208140) (lf 8120901717) (lf 8120901717)) (lf 3227927)) (node (node (lf 14563877015) (lf 981886979388424220) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 9298140900131284402234) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 105014166282391) (lf 8486340030305348829214) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047028805) (lf 981901275053113428) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 738675005310926874) (lf 15906480301) (lf 15906480301)) (lf 9060679708))) (node (node (node (lf 1384601) (lf 1135019265209892940) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 954857687056285740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 639588116927201292) (lf 14430134467) (lf 14430134467)) (node (lf 13872496542763149099064) (lf 120958090706992) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14161191059) (lf 810734797835190300) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 116553870327862) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 6493929531958414721038) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 102815008776331) (lf 126450682937372) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 8043744298613848326220) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 7969822183543728963604) (lf 1908841) (lf 1908841)) (lf 3375473)) (node (node (lf 10805829777) (lf 1134993975838097438) (lf 10805829777) (lf 10805829777)) (node (lf 6107537483) (lf 9372026971011221946454) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992432) (lf 990906277566218266) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 86866653331463)))) (node (node (node (node (lf 1597573) (lf 1144008872278605868) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 9372026940224896368670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 1130491477735243802) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 7010591498306157215776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 139647037456462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 837768491972378676) (lf 16040583311) (lf 16040583311)) (node (lf 121510330671253) (lf 6493947545257412608012) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783983) (lf 972891874627551292) (lf 17114783983) (lf 17114783983))) (node (node (lf 1237015) (lf 1080958476085461020) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1144046255204073526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1040471) (lf 990879888481452046) (lf 1040471) (lf 1040471)) (lf 3440955)) (node (node (lf 10478020867438799962132) (lf 1144034160575987740) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 945866985711370435) (lf 981902372551442510) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 614443) (lf 6789122477532624715798) (lf 614443) (lf 614443)) (lf 3391869))) (node (node (node (lf 565253) (lf 112159112134710) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 94566053494828) (lf 7046897705) (lf 7046897705)) (node (lf 5436465223) (lf 138003474677808) (lf 5436465223) (lf 5436465223)) (node (lf 8389566517) (lf 990896382364074016) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 1080981567373705302) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 1144013269854961716) (lf 1974449) (lf 1974449)) (node (lf 118211661586583) (lf 7969732107153134878732) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 2214797335) (lf 5234933788) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1144016568389845050) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973352481) (lf 7674521155976508391444) (lf 5973352481) (lf 5973352481)) (lf 3490125)) (node (node (lf 2080595991) (lf 810734799580200990) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 1144046255204073550) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 972859988790181910) (lf 7584194605) (lf 7584194605)) (lf 94566925828124))) (node (node (node (lf 79791760605869320014184452) (lf 102259816349703) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9371864818334892130348) (lf 11611234443) (lf 11611234443)) (node (lf 131955422757008) (lf 1130517868833275972) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798647) (lf 7674638259462424887334) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1144040757645852677) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 9372026952319524274228) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 7674701295563557027852) (lf 119311441764553) (lf 119311441764553)) (lf 3391773)) (node (node (lf 12416458905) (lf 1144016568389681180) (lf 12416458905) (lf 12416458905)) (node (lf 33538661785629) (lf 9372026955618059157562) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563297027211302) (lf 8560009907512451268628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473761)) (node (node (lf 105014032031887) (lf 9371783745845017919518) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512069) (lf 1080980466855444564) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 990888685379911706) (lf 7584211023) (lf 7584211023)) (lf 139646903238684))) (node (node (node (lf 1006739467) (lf 116557158711374) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 8486466138791496826924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 7674737344151785357360) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 954849988058529820) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 131948912164918) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224362949183415074970) (lf 7674521152677973508110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506477)) (node (node (lf 837756402512576650) (lf 139646433083420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325087) (lf 9298122895628379537484) (lf 12819325087) (lf 12819325087)) (node (lf 13282160193960348811304) (lf 936830091722719252) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3482023)) (node (node (lf 11208532131) (lf 8855392005370522796062) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 9371981937213971415130) (lf 13758980235) (lf 13758980235)) (node (lf 132507192074449) (lf 6789140497428692369440) (lf 132507192074449) (lf 132507192074449)) (lf 981871589111578654)))) (node (node (node (node (lf 1597575) (lf 918833288956182580) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 6862999537914772619308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 1130500274231050272) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007219) (lf 8560118000500578123808) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 1035944469373550597) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369614) (lf 9297996781644673400884) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9002984002601856041108) (lf 990876589812301836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089201) (lf 7674728344649111994430) (lf 2089201) (lf 2089201))) (node (node (lf 84023517546404981246148614) (lf 98959670804508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 7896125300132025040954) (lf 66524279136309) (lf 66524279136309)) (node (lf 1040415) (lf 7674593210272011567118) (lf 1040415) (lf 1040415)) (lf 3162431)) (node (node (lf 18144022454295) (lf 1144046255204073500) (lf 18144022454295) (lf 18144022454295)) (node (lf 11953868503918762827780) (lf 1135024762163740750) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941707) (lf 7674566193072293806102) (lf 1941707) (lf 1941707)) (lf 3506557))) (node (node (node (lf 1613957) (lf 116557158711350) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 837764093925867564) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 972878681226281016) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 7674737335355692335136) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957263) (lf 117656804851798) (lf 5435957263) (lf 5435957263)) (node (lf 16174686381) (lf 9298113875234985246772) (lf 16174686381) (lf 16174686381)) (node (lf 1108004270019068054) (lf 7674638245168773726220) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260687)) (node (node (lf 3825410069) (lf 131948911968284) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 8043744288718243676218) (lf 105015911211163) (lf 105015911211163)) (node (lf 811043) (lf 693635710502256660) (lf 811043) (lf 811043)) (lf 3391829)) (node (node (lf 34636696838159) (lf 9297969747952281223198) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035945575462789254) (lf 8043744303011894837332) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974509) (lf 8560145016600784257046) (lf 1974509) (lf 1974509)) (lf 102263641554972))) (node (node (node (lf 1646727) (lf 1080966174076698682) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 1080958476085739564) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 138003474939984) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 936839987327369254) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252850316) (lf 138547525812344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 102262634922038) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374647448) (lf 990910674673270796) (lf 119311374647448) (lf 119311374647448)) (lf 3211553)) (node (node (lf 32437673631771) (lf 981896874993221660) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 963882476215320652) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 747678906030800916) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 855771900802187406) (lf 918821193455861790) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027399365) (lf 8855419057754612645974) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 936833390257602586) (lf 16175194343) (lf 16175194343)) (lf 810734803271188510))) (node (node (node (lf 11476770955) (lf 126450682937349) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693858444) (lf 9371909854331165917228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623812) (lf 7010429357724455305228) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 855785088431390776) (lf 2056379) (lf 2056379))) (node (node (lf 46731190509587) (lf 1080950779503951900) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 963886874261880886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766861) (lf 5903651735997144842254) (lf 139103053766861) (lf 139103053766861)) (lf 3391797)) (node (node (lf 981886983751221386) (lf 116556286296092) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564857) (lf 9371981929517390020684) (lf 1564857) (lf 1564857)) (node (lf 16175145161) (lf 7674701299961603538964) (lf 16175145161) (lf 16175145161)) (lf 3424627)) (node (node (lf 12013887651) (lf 8486466131094915432478) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 16175177937) (lf 6789149504627947126816) (lf 16175177937) (lf 16175177937)) (lf 1080950781048127518))))) (node (node (node (node (node (lf 286731) (lf 1144001175831429150) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 8486484145493424947230) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124496039062568972) (lf 1130491477332590612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958563) (lf 792721499374354464) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 8926462030) (lf 11476885643) (lf 11476885643)) (node (lf 16040583345) (lf 9372026947921477763116) (lf 16040583345) (lf 16040583345)) (node (lf 121510599237843) (lf 8559955859918876213260) (lf 121510599237843) (lf 121510599237843)) (node (lf 1711436586065690684) (lf 990899682509619256) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83418980840616371656237060) (lf 94561624227868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930791) (lf 117655797940278) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553297944780) (lf 6493974567954688507918) (lf 138553297944780) (lf 138553297944780)) (lf 3424567)) (node (node (lf 15944730714125) (lf 1080981565829988380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 963886874261880910) (lf 1450145) (lf 1450145)) (node (lf 893003) (lf 5903651740395191353366) (lf 893003) (lf 893003)) (lf 3424633))) (node (node (node (lf 1597587) (lf 1035926879268028468) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 810742498980167724) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 1130512368859136032) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056371) (lf 972865486348320800) (lf 2056371) (lf 2056371))) (node (node (lf 9961376916589078724614) (lf 1135023663256404052) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369121227708629008) (lf 9371864822732938641460) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973401671) (lf 7010483400919983849484) (lf 5973401671) (lf 5973401671)) (lf 3514795)) (node (node (lf 711652314142883974) (lf 1035926877187244060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622761) (lf 954865381221711930) (lf 12416622761) (lf 12416622761)) (node (lf 8523538511) (lf 120955809005582) (lf 8523538511) (lf 8523538511)) (lf 3342661)) (node (node (lf 34636831121431) (lf 774706000950558750) (lf 34636831121431) (lf 34636831121431)) (node (lf 13758963909) (lf 1135026961187029070) (lf 13758963909) (lf 13758963909)) (node (lf 2056395) (lf 7674593214670058078230) (lf 2056395) (lf 2056395)) (lf 3441023))) (node (node (node (lf 1171591) (lf 8926462006) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 9297996777246626889772) (lf 15637815465) (lf 15637815465)) (node (lf 7583965261) (lf 118753900298300) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 990910676015448096) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 119855693889626) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 9298122882434240004148) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 990893082486964236) (lf 5973401685) (lf 5973401685)) (lf 3326229)) (node (node (lf 10268893333) (lf 102259816349724) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9371909862027747311674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 129757942939812) (lf 6789122476433113088020) (lf 129757942939812) (lf 129757942939812)) (lf 3391835)) (node (node (lf 88521357615247) (lf 1144001175226859550) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 9371909876321398472788) (lf 7047028807) (lf 7047028807)) (node (lf 1941677) (lf 7674566195271317061658) (lf 1941677) (lf 1941677)) (lf 126450682527749))) (node (node (node (lf 1253521) (lf 1144016568994218042) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 8043735273822407524396) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916739) (lf 5903597691702104670220) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164280) (lf 855780690384879664) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 1144052852273938439) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 112158239719478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 990873291411587086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326245)) (node (node (lf 85232590831888008332066826) (lf 116553870327836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432213954964668446) (lf 1135019264605536332) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1108016365787996326) (lf 828743699323617300) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457387)) (node (node (lf 2214830097) (lf 1035914782559551518) (lf 2214830097) (lf 2214830097)) (node (lf 15638143177) (lf 9298194958719975735382) (lf 15638143177) (lf 15638143177)) (node (lf 1974385) (lf 990900780007997466) (lf 1974385) (lf 1974385)) (lf 837756401169678366)))) (node (node (node (node (lf 1138821) (lf 954857687928700972) (lf 1138821) (lf 1138821)) (node (lf 11611218085) (lf 9298194927933650157598) (lf 11611218085) (lf 11611218085)) (node (lf 114912724082829) (lf 1130491477466808342) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 990888685782564896) (lf 811091) (lf 811091))) (node (node (lf 42333143965709) (lf 138547525812302) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819193999) (lf 98961281433652) (lf 12819193999) (lf 12819193999)) (node (lf 134705007239381) (lf 7674521151578461880332) (lf 134705007239381) (lf 134705007239381)) (node (lf 1139548161054703836) (lf 120959030247484) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 954846693886673028) (lf 954857684640038940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 119854821228598) (lf 34638307581975) (lf 34638307581975)) (node (lf 1040475) (lf 7305631307199385174030) (lf 1040475) (lf 1040475)) (lf 3309881)) (node (node (lf 33537319477269) (lf 1080983764853276700) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 116556286296142) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 7674539171474529533974) (lf 909355) (lf 909355)) (lf 3187075))) (node (node (node (lf 106501) (lf 1144013269854748679) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 918828887084285996) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 936839988602601510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121131093) (lf 7305766425083811184672) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671497359) (lf 1035945568885194757) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 1080962874132250676) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 8560009903114404757516) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 963857191810515078) (lf 1144013269854748700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638710399003) (lf 1080966172667134010) (lf 34638710399003) (lf 34638710399003)) (node (lf 729169) (lf 5903633724897170210836) (lf 729169) (lf 729169)) (lf 3391821)) (node (node (lf 4228128799) (lf 774706005379743774) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 1135033558256894030) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 7674674279463350894614) (lf 1941613) (lf 1941613)) (lf 8925921287))) (node (node (node (lf 335879) (lf 139647037456438) (lf 335879) (lf 335879)) (node (lf 1417387) (lf 8043699245025388494892) (lf 1417387) (lf 1417387)) (node (lf 131955422757064) (lf 1130517868430622782) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800679) (lf 7674674287159932289060) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 1080990361923141637) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9298194940028278063156) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 972854491232043020) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 10805780629) (lf 1080966172666970140) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 9371927876426256826426) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 105014166282383) (lf 8855274911780210950174) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973352521) (lf 9298140914424935563348) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 990883187821690906) (lf 1957999) (lf 1957999)) (lf 138547391594524))) (node (node (node (lf 1646745) (lf 1144026464464650316) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 9298113870836938735660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 7674485122781442850828) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 7674701315354766327856) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 86865042718748) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 117653516173366) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020867820241098) (lf 6789077437138304417806) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3391789)) (node (node (lf 120407194820747) (lf 131948912164892) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564831) (lf 8486466156383682871372) (lf 1564831) (lf 1564831)) (node (lf 66528037642343) (lf 990893083023835156) (lf 66528037642343) (lf 66528037642343)) (lf 3408241)) (node (node (lf 88521290481808) (lf 1144001175227056158) (lf 88521290481808) (lf 88521290481808)) (node (lf 5167996939) (lf 1135024762164019286) (lf 5167996939) (lf 5167996939)) (node (lf 13577312605488510795824) (lf 8560226083593100328986) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 86870478929950)))) (node (node (node (node (lf 1138823) (lf 1144008872412823596) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1144001175227400222) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1130507970409906202) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 7231952427191074488352) (lf 2023669) (lf 2023669))) (node (node (lf 112709673787531) (lf 963886877416013908) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780697633505422) (lf 7896044232040197341236) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002018649834406084) (lf 693631312455745548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783935) (lf 120960238354492) (lf 17114783935) (lf 17114783935))) (node (node (lf 47832447049751) (lf 94566053412892) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 139646433427510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 712735) (lf 8560009904213916385294) (lf 712735) (lf 712735)) (lf 3473723)) (node (node (lf 10478020867438799962124) (lf 1135033558256893980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 1035945568885194830) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 720658407778156566) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3416479))) (node (node (node (lf 1155205) (lf 8926117942) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 1135001672419295276) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 882806688678707256) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 8560145022098342395936) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973581) (lf 117655797940229) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 7896161325630509187124) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 747674507984289804) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 3825410071) (lf 116553870131228) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 7896161328929044070458) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193519952724000) (lf 7969669061156398088212) (lf 193519952724000) (lf 193519952724000)) (lf 3244369)) (node (node (lf 34636696870927) (lf 7822230222052832739358) (lf 34636696870927) (lf 34636696870927)) (node (lf 963880284776317062) (lf 138546787582030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 120956345876502) (lf 8389501005) (lf 8389501005)) (lf 94567060045852))) (node (node (node (lf 1187975) (lf 102263641718842) (lf 1187975) (lf 1187975)) (node (lf 1400995) (lf 963864884029276204) (lf 1400995) (lf 1400995)) (node (lf 131955422724240) (lf 138003474841668) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986667575) (lf 828753594928267302) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 1144046255673950320) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1144013269855305780) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 990896381021896716) (lf 119311441764505) (lf 119311441764505)) (lf 3490077)) (node (node (lf 14563942553) (lf 112155421147164) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 1135009369001230394) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805726957799) (lf 6493992585651732906004) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)) (node (node (lf 105014031999119) (lf 918821190637289502) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399367) (lf 9372026969911710318676) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 828746997858500634) (lf 8523735143) (lf 8523735143)) (lf 139646432673799))) (node (node (node (lf 1812062219) (lf 117656670355534) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 8855401020266358947884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369429) (lf 6493920523659648335884) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072827) (lf 7969930285327948841008) (lf 2072827) (lf 2072827))) (node (node (lf 14161240211) (lf 963857187447488540) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 8053702710) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 7969669057857863204878) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178801)) (node (node (lf 981871590588432522) (lf 963886874261880860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 17114325179) (lf 9371909871923351961676) (lf 17114325179) (lf 17114325179)) (node (lf 16175145191) (lf 972858889278554132) (lf 16175145191) (lf 16175145191)) (lf 3506545)) (node (node (lf 12013838499) (lf 954849990474891294) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 9372026973210245202010) (lf 14698504387) (lf 14698504387)) (node (lf 16175194321) (lf 738678303845810208) (lf 16175194321) (lf 16175194321)) (lf 981871589245796382)))) (node (node (node (node (lf 1204363) (lf 954862085975212084) (lf 1204363) (lf 1204363)) (node (lf 11342766243) (lf 810742496161595436) (lf 11342766243) (lf 11342766243)) (node (lf 121510062301325) (lf 828750299010629664) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 855771894291857440) (lf 2056439) (lf 2056439))) (node (node (lf 918813498284261508) (lf 1035944471454072916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176731336846) (lf 9371783757939645825076) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002017000365523092) (lf 6051252709085342334988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072817) (lf 7969930293024530235454) (lf 2072817) (lf 2072817))) (node (node (lf 84023517546408279848181766) (lf 837768490630152220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279136297) (lf 8855355991966666555450) (lf 66524279136297) (lf 66524279136297)) (node (lf 6107619407) (lf 7674638246268285353998) (lf 6107619407) (lf 6107619407)) (lf 3244351)) (node (node (lf 18144022454287) (lf 138546787581980) (lf 18144022454287) (lf 18144022454287)) (node (lf 117111747289283) (lf 1144031961552699470) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 7969714098252183502870) (lf 1941675) (lf 1941675)) (lf 3539325))) (node (node (node (lf 122887) (lf 117656670355510) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 7896044227642150830124) (lf 11879653541) (lf 11879653541)) (node (lf 5436465229) (lf 138003474743352) (lf 5436465229) (lf 5436465229)) (node (lf 2007253) (lf 7969885240535582031904) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 1135024762902249558) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 9371900851529957670964) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 7969786150348663422988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178773)) (node (node (lf 5972893717) (lf 8053506076) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 8486466146488078221370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15637979301) (lf 7674539170375017906196) (lf 15637979301) (lf 15637979301)) (lf 3424597)) (node (node (lf 2080563215) (lf 9371756724247253647390) (lf 2080563215) (lf 2080563215)) (node (lf 1646665) (lf 8486466160781729382484) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 7674737329858134196246) (lf 16175177933) (lf 16175177933)) (lf 9060335644))) (node (node (node (lf 1187973) (lf 102263507845178) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 94566053691436) (lf 12550758539) (lf 12550758539)) (node (lf 6107603027) (lf 1130531063778312272) (lf 6107603027) (lf 6107603027)) (node (lf 139654554501334) (lf 7674701309857208188966) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1204243) (lf 139646903238776) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1135009369000722486) (lf 33538930286613) (lf 33538930286613)) (node (lf 977398781112287384) (lf 5534689832924518449166) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277089)) (node (node (lf 50029859676187) (lf 1080976068271767580) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148511) (lf 981896874993238092) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805324288167) (lf 6789194534027151147028) (lf 135805324288167) (lf 135805324288167)) (lf 3424615)) (node (node (lf 855771900802154638) (lf 9371864810638310735902) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14564270277) (lf 981902374564741206) (lf 14564270277) (lf 14564270277)) (node (lf 1974511) (lf 972862187813437466) (lf 1974511) (lf 1974511)) (lf 810734803405406238))) (node (node (node (lf 13624254603) (lf 126452897726542) (lf 13624254603) (lf 13624254603)) (node (lf 11879669927) (lf 9371927868729675431980) (lf 11879669927) (lf 11879669927)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072701) (lf 936849882932019256) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 86869471903772) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 981901273039798326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717709) (lf 693632411967373326) (lf 139103053717709) (lf 139103053717709)) (lf 3424565)) (node (node (lf 8043618172539877081226) (lf 1135023662652096540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564849) (lf 9372026965513663807564) (lf 1564849) (lf 1564849)) (node (lf 16175145129) (lf 990896381558767636) (lf 16175145129) (lf 16175145129)) (lf 3506547)) (node (node (lf 801734203301724323) (lf 8855401012569777553438) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 44535388872717) (lf 9298240003512342544486) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145169) (lf 747685503100567584) (lf 16175145169) (lf 16175145169)) (lf 86870345056286))))) (node (node (node (node (node (lf 548875) (lf 810742499852582956) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 8855419026968287068190) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531337228) (lf 81370504724500) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958547) (lf 7010555469509138186272) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 9060679758) (lf 13624369291) (lf 13624369291)) (node (lf 16040468623) (lf 1135001672419835948) (lf 16040468623) (lf 16040468623)) (node (lf 119311307530389) (lf 5682272791614206427148) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 990910677626060856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117110136283283) (lf 837764092583575580) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 1135024762163740726) (lf 34638441930775) (lf 34638441930775)) (node (lf 138553297895628) (lf 6789122473134578204686) (lf 138553297895628) (lf 138553297895628)) (lf 3178809)) (node (node (lf 33537051025429) (lf 117655797940252) (lf 33537051025429) (lf 33537051025429)) (node (lf 104465954111648) (lf 981901273039798350) (lf 104465954111648) (lf 104465954111648)) (node (lf 892971) (lf 6493947550754970746902) (lf 892971) (lf 892971)) (lf 3449251))) (node (node (node (lf 1597603) (lf 1080962875541815348) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 9297969755648862617644) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1130517866417356832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 120957016965152) (lf 1728691) (lf 1728691))) (node (node (lf 81605370651179753903570950) (lf 1144030862511161428) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1369155862660481064) (lf 963869282075787316) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 5973401623) (lf 7674566187574735667212) (lf 5973401623) (lf 5973401623)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 1080962874132037660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 963872580610670650) (lf 12416622745) (lf 12416622745)) (node (lf 5839118367) (lf 7674701296663068655630) (lf 5839118367) (lf 5839118367)) (lf 3211591)) (node (node (lf 2214846487) (lf 6862963501421172195358) (lf 2214846487) (lf 2214846487)) (node (lf 14295834821) (lf 1144034160575987790) (lf 14295834821) (lf 14295834821)) (node (lf 2056363) (lf 792716001816215574) (lf 2056363) (lf 2056363)) (lf 3473791))) (node (node (node (lf 1237127) (lf 138547391594550) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 9371783753541599313964) (lf 15637881001) (lf 15637881001)) (node (lf 101553901283135817486237712) (lf 138003205521468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 6789194542823244169252) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1135026961791287386) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 9371909858729212428340) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 855760899175579660) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 10805780631) (lf 954865381221548060) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 8855419042361449857082) (lf 33539064504365) (lf 33539064504365)) (node (lf 134155989450916) (lf 720657308266528788) (lf 134155989450916) (lf 134155989450916)) (lf 3440987)) (node (node (lf 105014166282395) (lf 7527109338470707314718) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416069) (lf 8486484175180238897236) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 7969714100451206758426) (lf 16980484301) (lf 16980484301)) (lf 126452897726492))) (node (node (node (lf 1384593) (lf 981896878013235276) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 8486457131592242069548) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466033208) (lf 936845484885508144) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403094675) (lf 1144052852877934716) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 1135019264605519926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439179) (lf 5682272792713718054926) (lf 121510733439179) (lf 121510733439179)) (lf 3162407)) (node (node (lf 102815008776339) (lf 117653516173340) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564859) (lf 1144026463994495052) (lf 1564859) (lf 1564859)) (node (lf 1071984270166769830) (lf 7010591491709087449108) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539307)) (node (node (lf 10625473221738958618640) (lf 1080950779504345118) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 1080981566367072342) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 8560181047596826542106) (lf 62129454063665) (lf 62129454063665)) (lf 86866653331461)))) (node (node (node (node (lf 1204357) (lf 1035922479140667397) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 1080950780041494558) (lf 12148088997) (lf 12148088997)) (node (lf 121509793849541) (lf 1130517865746268182) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 8560081971703559094304) (lf 811059) (lf 811059))) (node (node (lf 42334217707533) (lf 139646903238734) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819161231) (lf 963869282075590708) (lf 12819161231) (lf 12819161231)) (node (lf 121510599237781) (lf 990874390789013516) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 1044942872669356092) (lf 2089087) (lf 2089087))) (node (node (lf 954862087049461892) (lf 981879282806915100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 1135026961187029046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 745503) (lf 7674566188674247294990) (lf 745503) (lf 745503)) (lf 3359035)) (node (node (lf 33537319477261) (lf 119854821228572) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 1135023662652096590) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 990876590483390486) (lf 811083) (lf 811083)) (lf 3219847))) (node (node (node (lf 172037) (lf 1144013270459334708) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 94563234922540) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 1130517866820010022) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131061) (lf 7674701306558673305632) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671480971) (lf 1035945568885194759) (lf 10671480971) (lf 10671480971)) (node (lf 1450153) (lf 98964100202548) (lf 1450153) (lf 1450153)) (node (lf 119311441649815) (lf 738667308729532428) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 1253401) (lf 102258474139676) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 102262635085882) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 729121) (lf 6789077440436839301140) (lf 729121) (lf 729121)) (lf 3440973)) (node (node (lf 17044242358287) (lf 9297933719155262193694) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 131949449314382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 855766396733718550) (lf 8389533805) (lf 8389533805)) (lf 126452897726469))) (node (node (node (lf 598041) (lf 918836587491065914) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 8855355984270085161004) (lf 11611234467) (lf 11611234467)) (node (lf 114912656949392) (lf 972881979761164350) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800631) (lf 936838887815741476) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 126451891093509) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 120955674787852) (lf 8120901705) (lf 8120901705)) (lf 3293463)) (node (node (lf 12416393365) (lf 102262634922012) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 9371981919621785370682) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 87421577519247) (lf 837756400163045406) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 9371927890719907987540) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 792718200839471130) (lf 7584211047) (lf 7584211047)) (lf 138547525812252))) (node (node (node (lf 1646761) (lf 1144026463994478599) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 9371900847131911159852) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 990869992742436876) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 7674728336952530599984) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 837756396002066460) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 119852807864374) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020867820241050) (lf 675618013457858574) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3440941)) (node (node (lf 120409073901723) (lf 8053702684) (lf 120409073901723) (lf 120409073901723)) (node (lf 2089151) (lf 8855401037858544992332) (lf 2089151) (lf 2089151)) (node (lf 62129454243913) (lf 855765297222090772) (lf 62129454243913) (lf 62129454243913)) (lf 3441009)) (node (node (lf 1335331) (lf 7896161313535881281566) (lf 1335331) (lf 1335331)) (node (lf 13758980291) (lf 1144031961552978006) (lf 13758980291) (lf 13758980291)) (node (lf 13577312604388730732592) (lf 990910675612794906) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 954849991347306526)))) (node (node (node (node (lf 1204359) (lf 98964972421172) (lf 1204359) (lf 1204359)) (node (lf 10846928731713944436742) (lf 9372080983420424912926) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306155323589) (lf 1130517866014703642) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 7305739403486046912544) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835723) (lf 981901275925528660) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176731369638) (lf 8043618184630142189620) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8117540287063797563540) (lf 7674539165976971395084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1148555360443678910) (lf 1044949469739221052) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84022336846697872777953286) (lf 1135001672419213340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 1144052852273938486) (lf 1515577) (lf 1515577)) (node (lf 1040463) (lf 738668408241160206) (lf 1040463) (lf 1040463)) (lf 3506491)) (node (node (lf 10478020865789331144716) (lf 1144040757645852700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926090784102505085681668) (lf 1080981565829988430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958125) (lf 7010483406417541988374) (lf 1958125) (lf 1958125)) (lf 3441021))) (node (node (node (lf 1220741) (lf 5234933767) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 1144008871808253996) (lf 11879653543) (lf 11879653543)) (node (lf 5436465167) (lf 936849884207251512) (lf 5436465167) (lf 5436465167)) (node (lf 2072821) (lf 7674728328156437577760) (lf 2072821) (lf 2072821))) (node (node (lf 2214731791) (lf 117656670634070) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 8043735278220454035508) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108004270019068102) (lf 7674593209172499939340) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162383)) (node (node (lf 5972893719) (lf 117653515976732) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 8043735281518988918842) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 990874391325884436) (lf 843875) (lf 843875)) (lf 3260753)) (node (node (lf 2080595983) (lf 8855247890182446678046) (lf 2080595983) (lf 2080595983)) (node (lf 1035937878814244998) (lf 139646433427534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 7674701301061115166742) (lf 8389500973) (lf 8389500973)) (lf 8925921308))) (node (node (node (lf 1253511) (lf 954865384510095418) (lf 1253511) (lf 1253511)) (node (lf 1532075) (lf 981879282807193644) (lf 1532075) (lf 1532075)) (node (lf 1080978823225868432) (lf 1130517868967493702) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783975) (lf 7674674288259443916838) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1144046255808168048) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 9372080995515052818484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311374647496) (lf 7969930265536739541004) (lf 119311374647496) (lf 119311374647496)) (lf 3522845)) (node (node (lf 14564139161) (lf 954875276826345500) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 1144016568390189114) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777095) (lf 738671706776043540) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 720663361889681550) (lf 7896125284738862252062) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564270279) (lf 1144030862041350228) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 990893083426488346) (lf 7449927759) (lf 7449927759)) (lf 139647037456412))) (node (node (node (lf 9597722763) (lf 117656804573262) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907596) (lf 963864886311043116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 6789068428839538032652) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089211) (lf 990906279042613296) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 981871586225405980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 138546787237942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733455565) (lf 990874390923231246) (lf 121510733455565) (lf 121510733455565)) (lf 3244337)) (node (node (lf 981886983952621714) (lf 981901273039798300) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200551866527) (lf 9371927886321861476428) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404873) (lf 120956211658772) (lf 132506789404873) (lf 132506789404873)) (lf 3359091)) (node (node (lf 11476983971) (lf 9371900839435329765406) (lf 11476983971) (lf 11476983971)) (node (lf 14698504331) (lf 1135026961187274842) (lf 14698504331) (lf 14698504331)) (node (lf 16175177961) (lf 7010501426313609642016) (lf 16175177961) (lf 16175177961)) (lf 1035914782559158277)))) (node (node (node (node (lf 1335435) (lf 963869285229969460) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 7822230229749414133804) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323533) (lf 137999447195680) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 882793492458733600) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 1080980467727859796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 918833285265195060) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834291348) (lf 6493974566855176880140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17047716080) (lf 990906279982137406) (lf 17047716080) (lf 17047716080))) (node (node (lf 118207768879251) (lf 918833285130780700) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136281) (lf 918836586618650682) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107619359) (lf 7674674275065304383502) (lf 6107619359) (lf 6107619359)) (lf 3350935)) (node (node (lf 34636831121435) (lf 139646433427484) (lf 34636831121435) (lf 34636831121435)) (node (lf 13758931139) (lf 1035947767908483150) (lf 13758931139) (lf 13758931139)) (node (lf 2056431) (lf 990879889018322966) (lf 2056431) (lf 2056431)) (lf 3359103))) (node (node (node (lf 188423) (lf 119855693643830) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 8043618180232095678508) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 138001863180348) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007221) (lf 7969930276531855818784) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 1144031962022789206) (lf 3288473613) (lf 3288473613)) (node (lf 16174686377) (lf 8486466143189543338036) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270018969750) (lf 990888684440387596) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195157)) (node (node (lf 3825475609) (lf 138546787041308) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 8855401027962940342330) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443285669) (lf 990876590349172756) (lf 16443285669) (lf 16443285669)) (lf 3490133)) (node (node (lf 4228112407) (lf 86866653528094) (lf 4228112407) (lf 4228112407)) (node (lf 4899528773) (lf 8855401042256591503444) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 6493974574551758274586) (lf 16175177901) (lf 16175177901)) (lf 116557158711324))) (node (node (node (lf 1253509) (lf 1135009369605242938) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 1135001672419491884) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 120960775381080) (lf 5704933395) (lf 5704933395)) (node (lf 66528440295481) (lf 990910676418101286) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1543675923) (lf 139647037456504) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 112155421147190) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 5903624714399380570126) (lf 119311374549144) (lf 119311374549144)) (lf 3178789)) (node (node (lf 32437539397643) (lf 112158239719452) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705591) (lf 1035940071326990412) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 792714902304587796) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)) (node (node (lf 855771350710796430) (lf 954849988058923038) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012101) (lf 9298140915524447191126) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 120956614311962) (lf 17114718439) (lf 17114718439)) (lf 86870344515614))) (node (node (node (lf 10403045515) (lf 131950321729614) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 9298194935630231552044) (lf 11879669903) (lf 11879669903)) (node (lf 12544308436063486623764) (lf 7674512144379207122956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 972878680487854136) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83417800140907063963435012) (lf 1134993975837704220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 1144030862041055286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1135028616763703500) (lf 7010456380421731205134) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3522869)) (node (node (lf 18143888236565) (lf 1144030862041055260) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564833) (lf 1135019264605880396) (lf 1564833) (lf 1564833)) (node (lf 1080992019110232232) (lf 7969930269934786052116) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3252619)) (node (node (lf 1351717) (lf 963857189729648670) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 9372026979807314968678) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145137) (lf 7010510433512864399392) (lf 16175145137) (lf 16175145137)) (lf 86870479274014))))) (node (node (node (node (node (lf 286739) (lf 94566925910060) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 981871588239163422) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082885) (lf 1130517865612050452) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 7674638256163890004000) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 138547391594574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819194023) (lf 1144008871808794668) (lf 12819194023) (lf 12819194023)) (node (lf 121510330785989) (lf 5903633720499123699724) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549853) (lf 936853181466918972) (lf 16980549853) (lf 16980549853))) (node (node (lf 117110136316053) (lf 918828887084204060) (lf 117110136316053) (lf 117110136316053)) (node (lf 65425170178103) (lf 1144031961552699446) (lf 65425170178103) (lf 65425170178103)) (node (lf 745559) (lf 720654009731645454) (lf 745559) (lf 745559)) (lf 3227961)) (node (node (lf 33537051025421) (lf 1135024762163740700) (lf 33537051025421) (lf 33537051025421)) (node (lf 4765294659) (lf 1035944469373550670) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 693636810013884438) (lf 909411) (lf 909411)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 1135006071070359604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 9371756731943835041836) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1130522264463933472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126035163149123762) (lf 1044923081459990560) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 9961593089371192508422) (lf 1144030862645379156) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369155862660448272) (lf 981883680853704756) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5839052823) (lf 7969714092754625363980) (lf 5839052823) (lf 5839052823)) (lf 3178761)) (node (node (lf 963853893275631750) (lf 98964099989532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 981886979388588090) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523538463) (lf 990896381156114446) (lf 8523538463) (lf 8523538463)) (lf 3260743)) (node (node (lf 34636831121423) (lf 774706002561171486) (lf 34636831121423) (lf 34636831121423)) (node (lf 14295867589) (lf 1080990361923141710) (lf 14295867589) (lf 14295867589)) (node (lf 1663147) (lf 7674638250666331865110) (lf 1663147) (lf 1663147)) (lf 3506559))) (node (node (node (lf 1368199) (lf 138547525812278) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 918828887218683948) (lf 1400875) (lf 1400875)) (node (lf 132505178579145) (lf 14764761148) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147479) (lf 792723698397610020) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 1144034161046044762) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 9298140896832749518900) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 882782497342455820) (lf 8120901719) (lf 8120901719)) (lf 3211543)) (node (node (lf 12416393367) (lf 963872580610506780) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 981886981401952314) (lf 33539064504349) (lf 33539064504349)) (node (lf 134156257886372) (lf 7010483405318030360596) (lf 134156257886372) (lf 134156257886372)) (lf 3473755)) (node (node (lf 88521357582479) (lf 837756397344473118) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286981) (lf 8855419056655101018196) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 990879889286758426) (lf 16980484269) (lf 16980484269)) (lf 131950455947292))) (node (node (node (lf 1646737) (lf 1035940071326973957) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 8855392013067104190508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698602707) (lf 6493893502061884063756) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 972874282441343024) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013707411) (lf 774706000279355420) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1144026463994478646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439131) (lf 5903633721598635327502) (lf 121510733439131) (lf 121510733439131)) (lf 3227943)) (node (node (lf 120407194820755) (lf 119852807864348) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 9371900864724097204300) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720617126) (lf 7674674278363839266836) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391)) (node (node (lf 10805829785) (lf 86869472296990) (lf 10805829785) (lf 10805829785)) (node (lf 5302231115) (lf 9298239994716249522262) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992464) (lf 7969930273233320935450) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 86870344712222)))) (node (node (node (node (lf 1335429) (lf 1080958476085460997) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 9298239963929923944478) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 138003474464790) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 828750296393383968) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 139646433083399) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040386703) (lf 1144013269854765108) (lf 16040386703) (lf 16040386703)) (node (lf 119311307415701) (lf 5903651734897633214476) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 936857579513495612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954862087250813060) (lf 1035922479140667420) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 1144034160575987766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712783) (lf 7969714093854136991758) (lf 712783) (lf 712783)) (lf 3391803)) (node (node (lf 33537050976269) (lf 1135026961187029020) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 1144030862041055310) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 6493974572352735019030) (lf 811051) (lf 811051)) (lf 3375485))) (node (node (node (lf 303109) (lf 102263507337270) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 963864884029079596) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 1130517867491098672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566549) (lf 7969849211738563002400) (lf 8389566549) (lf 8389566549))) (node (node (lf 711647915559436422) (lf 1035945571099918422) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450129) (lf 1135006070466002996) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 7674584201973245181964) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 1677910037) (lf 112155286749212) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1135009369000886330) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 663585) (lf 675621311992741908) (lf 663585) (lf 663585)) (lf 3457357)) (node (node (lf 34636696870935) (lf 9371720695450234617886) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023060679) (lf 1135039055815114830) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 936831191234347030) (lf 7584194637) (lf 7584194637)) (lf 86870478536732))) (node (node (node (lf 598057) (lf 102263507501114) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 918828890037256236) (lf 12550774955) (lf 12550774955)) (node (lf 1080978823225868432) (lf 138003474792510) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798679) (lf 972867685371576356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1135033558256893957) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 9298239976024551850036) (lf 12148170899) (lf 12148170899)) (node (lf 8120901657) (lf 1044912086343712780) (lf 8120901657) (lf 8120901657)) (lf 3162395)) (node (node (lf 14563877013) (lf 1135009369000722460) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 9298239979323086733370) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 990879888884105236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)) (node (node (lf 105014032031895) (lf 9297996769550045495326) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047159881) (lf 8855473099850629562452) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 7674638252865355120666) (lf 8523751535) (lf 8523751535)) (lf 139646432673797))) (node (node (node (lf 7379454317793767374980) (lf 1144026464598868044) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 8043744281021662281772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 8560172052492199690288) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 86866653331484) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 126450682937398) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020867820175514) (lf 7010438366023221690382) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457325)) (node (node (lf 120409073868947) (lf 138546787237916) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325151) (lf 963882478497087564) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 882786895388966932) (lf 66528037642313) (lf 66528037642313)) (lf 3457393)) (node (node (lf 2617548835) (lf 8043735266125826129950) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 9372081014206750490710) (lf 14698520779) (lf 14698520779)) (node (lf 16175194345) (lf 6125057710773940551712) (lf 16175194345) (lf 16175194345)) (lf 963857190736281630)))) (node (node (node (node (lf 1335431) (lf 837768495663366196) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 810742494550982700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 138003474497562) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7674674284960909033504) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 981901276059746388) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071953479747289230) (lf 8855274923874838855732) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9003002018649834406036) (lf 7969687071156861091852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089213) (lf 120960775290940) (lf 2089213) (lf 2089213))) (node (node (lf 84023517438318590189256710) (lf 1144008871808172060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 918836583800078394) (lf 31339772813337) (lf 31339772813337)) (node (lf 647199) (lf 747675607495917582) (lf 647199) (lf 647199)) (lf 3522875)) (node (node (lf 1302559) (lf 1135039055815114780) (lf 1302559) (lf 1302559)) (node (lf 11953832472922519257092) (lf 117655797940302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056429) (lf 7231844335302459260950) (lf 2056429) (lf 2056429)) (lf 3473789))) (node (node (node (lf 1351813) (lf 9060335670) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 7527109346167288709164) (lf 12416524455) (lf 12416524455)) (node (lf 5302181903) (lf 1130517868027969592) (lf 5302181903) (lf 5302181903)) (node (lf 16980549845) (lf 8560172043696106668064) (lf 16980549845) (lf 16980549845))) (node (node (lf 3288473615) (lf 117655797940231) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 8855392017465150701620) (lf 11879686289) (lf 11879686289)) (node (lf 972895731106496662) (lf 792710504258076684) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244303)) (node (node (lf 2214797333) (lf 119852807667740) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 9371900854828492554298) (lf 105015911276699) (lf 105015911276699)) (node (lf 811075) (lf 5903651739295679725588) (lf 811075) (lf 811075)) (lf 3375445)) (node (node (lf 4228112411) (lf 810734802398773278) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 1144052852273938510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 990896381692985366) (lf 7315497005) (lf 7315497005)) (lf 9060139036))) (node (node (node (lf 1384583) (lf 963872583764852794) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 1035922479140945964) (lf 1400971) (lf 1400971)) (node (lf 1728595) (lf 1130522267685158992) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 855775192826740774) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 138547391594616) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 102259816349750) (lf 1482805) (lf 1482805)) (node (lf 977398781112287384) (lf 990906276626694156) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178785)) (node (node (lf 1269787) (lf 963882476215304220) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 9372080998813587701818) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407277777063) (lf 7674584206371291693076) (lf 131407277777063) (lf 131407277777063)) (lf 3539297)) (node (node (lf 855771900802187414) (lf 8855355976573503766558) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15638012103) (lf 8486484176279750525014) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 855768595756974106) (lf 8523735119) (lf 8523735119)) (lf 774706006386376734))) (node (node (node (lf 10403029131) (lf 119855693643854) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9298122878036193493036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 666609714691473420) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 8560226095687728234544) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1035914782559158300) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 139646433083446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766869) (lf 8559964868217642598414) (lf 139103053766869) (lf 139103053766869)) (lf 3309873)) (node (node (lf 981886983952621706) (lf 1080980466318344220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325151) (lf 8855473095452583051340) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404841) (lf 1044916484390223892) (lf 132506789404841) (lf 132506789404841)) (lf 3391859)) (node (node (lf 12013854883) (lf 8043744273325080887326) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 1144034160576233562) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507057856721) (lf 7674584212968361459744) (lf 132507057856721) (lf 132507057856721)) (lf 1035914784774340638)))) (node (node (node (node (lf 1597579) (lf 981883683739484212) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 8043591158634331406380) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 1130507970812559392) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 891800691847692320) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401540) (lf 1080980467862077524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6789122472035066576908) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 990910678028714046) (lf 3162371) (lf 3162371))) (node (node (lf 118208171548823) (lf 98961281417244) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 9298077849736501100602) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523571279) (lf 855761998687207438) (lf 8523571279) (lf 8523571279)) (lf 3547567)) (node (node (lf 2214846491) (lf 1144052852273938460) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1080983764853276750) (lf 14295802051) (lf 14295802051)) (node (lf 1958091) (lf 8560009908611962896406) (lf 1958091) (lf 1958091)) (lf 3383707))) (node (node (node (lf 319495) (lf 126452763508790) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 8855274919476792344620) (lf 15637749925) (lf 15637749925)) (node (lf 5436465225) (lf 138001997414460) (lf 5436465225) (lf 5436465225)) (node (lf 16443416757) (lf 990906277968871456) (lf 16443416757) (lf 16443416757))) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 8855401024664405458996) (lf 16174686353) (lf 16174686353)) (node (lf 1108003719927611542) (lf 828739301277106188) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277077)) (node (node (lf 5972959257) (lf 139646432886812) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 963872582892437562) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 134156258181316) (lf 6051252713483388846100) (lf 134156258181316) (lf 134156258181316)) (lf 3539285)) (node (node (lf 4228112399) (lf 1080950779504148510) (lf 4228112399) (lf 4228112399)) (node (lf 5436416071) (lf 963886876543598676) (lf 5436416071) (lf 5436416071)) (node (lf 2072813) (lf 720660606801412122) (lf 2072813) (lf 2072813)) (lf 119855693643804))) (node (node (node (lf 1384581) (lf 1135009369739460666) (lf 1384581) (lf 1384581)) (node (lf 33538393350181) (lf 1144008871808450604) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 5460875833932270125068) (lf 14430150867) (lf 14430150867)) (node (lf 66527500640313) (lf 828759092486406192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 1144052852273938437) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 963882476215304246) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311240331416) (lf 666610814203101198) (lf 119311240331416) (lf 119311240331416)) (lf 3227941)) (node (node (lf 50031738724379) (lf 1135019264605519900) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 1080976068271784012) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 7674638249566820237332) (lf 135805189808295) (lf 135805189808295)) (lf 3178857)) (node (node (lf 1318945) (lf 963857187447881758) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 9371927891819419615318) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 990896381961420826) (lf 1958119) (lf 1958119)) (lf 86870478733342))) (node (node (node (lf 11476787339) (lf 131948912164871) (lf 11476787339) (lf 11476787339)) (node (lf 12819243175) (lf 9371981911925203976236) (lf 12819243175) (lf 12819243175)) (node (lf 12544308434414017740820) (lf 7969660049559096819724) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 120958627577912) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 1144001175226662940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 1035945568885194806) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510666338508) (lf 990876589946519566) (lf 121510666338508) (lf 121510666338508)) (lf 3359031)) (node (node (lf 18143888236557) (lf 981902372551442460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515697) (lf 1144026463994839116) (lf 1515697) (lf 1515697)) (node (lf 909421) (lf 990906277163565076) (lf 909421) (lf 909421)) (lf 3375481)) (node (node (lf 10773096719422698307588) (lf 9298122870339612098590) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12248998395249496195084) (lf 1144046255204139120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16174948529) (lf 8560036935707285307424) (lf 16174948529) (lf 16174948529)) (lf 1134993976576671774))))))
set_option maxRecDepth 524288 in
private def p26464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c37e46d58e3e1b5239ec7550e791cc63aa87308da71d5436947638ee21d8a3a5c7710edd1cee3c287828df71e1437d47238f0a1cea38ec71d0e451bde3a586f68dc31d2c37047218f1a1c82004c78b00111c663c587188dcb1e2c37246118ef61842358c7750c21164e3b2859280a31ac402846af8d5e0142354c6a900a11a9e3538050865b19c419643358ce20cd2197c671065d0cce33883328d0719ac34144e38cde138a7bfc0431efd3d6e0228f5a9e87010c7a14f5384963d4a781c0471e053aae3398eaa85ff012417f4f2b808a3caa758c6771d6103a633b80e89dff19e477f4eef806a3bba1dbc239076d3bce01a8ef28443011c11043b580920ed21d9c04907650ee602483b88d2b19d434a44ef8cee13ba276c67709d90d0e33c834289e719dc27944eb8cee13aa278c67709e13a8e33b8ea2813b00cc04e409b8066026a086c0350219042e01a810a821300d40844125808a0492093c045024d04ae022812a8253011409440af808602ba04fc033013d048e0228122821f00d40874211806e08421d4c03907510cee33c833a867b19e419e433f8cf20cfa1a0c67906813aee3358eba8d1719cc3454f6980863e0a754c6771d511a7e2de8f6880131a7c0044081810216a27c3c25b04b2189c234c46908d6009a7c2c5d30a9d3e0e0668f7e9f033b741394f7f810202ba7bec049096d3dee28a851117313de620f850108be12627bbc5150a162e8a7baccd31af606247184f7387aa0f6c1c84f7182fa062464c4f6f9b8e36740d68d109edb004c00a81728d0b19ac342467f8cd619fa377c7710ddd1a0633586809ed71c3465081831b7d1c360be818919251a16342870c9ed300cc01b8f678556092c1394f658bb2158a355c77d0d56014236fc6df00a11b163c586c48eef1e4c3bb86108d7b1e3435e4f63944e0d245224f6181ba045a7aec6751eba3d7e28385090a162e6a7aec6770cea2e465c88bdf0a1e2e925c8c5110a2a2e427adc14902451c0e3c287028ef31e143bc86108df31e4c37c46b58f161ad27acc34d069220127abc0d500dd3d561c984788e671cdc23e46df8d561df439942bf8efa1b7a0bbc0cd00dd05d60bb801b02e90af615f82bd00dd3d4e155849d8bb60a6224ac4950c2e12727a2c67709de13b42cf8f449ea30b4c1688f229db719c40af8eda8e2f1c7c38b4f4f85520a527a6c2a905311d763b8875c9e2719c41ae8f129e9719c4163835b06593d265fe878e9e8f0b1c33885990b2e1654757832d02ae0d642798f458c3a1a522a8c5350aa13d0e06580ae87570eac2a64f418c320b44249839b004d3cfe2db808f1d9d3cf61ee806e9d530fbc23084f509e13a9e33c8ea706823aa416882d31e4d1b3e3c586ce8db71b6c356c6ad00a13a9e33c85a704b2096c75347078efa1c1a79dc23f0af91c2e3a5870a8ec71d8c2c94f258bb60a523c8c6790c4a0b441698f2509e51a8635087909e7310f42f54f378cf209541b2833e9e6b09542d44f33874e1092798c6190c4a125a797c67904aa0dcc2f0833b0c3e1a52796c4c1092d1d063cf87409d8b019c03581ea8ea719e476246a38d461d4a795c0eb02551366346869c89ab135403584d89e53118c23280269e3f19e41ba86949e0b19e478f44bd8cf23c1225bc4bd0c3a12da33ec66d0cfa1e74347c66d0c96174c3474761847208cc2a046a58d4a1d842c947438f261d0a793c3f51e4b0fcc0134f2387e20fb40134f21804605ca78fc36706851cbe3b8872e9e3b16c421e83e7011e100278dc7910f261daa772c5c91dc93c662e78f178cda1a3a78ac6350b7e1502782c16d1d611e76782879c8eb71e143ad455187561542789c2c706593c462d68f0f8cd619f2786c5951e153a8e2308ea29e1718d42a04f0988ce12fa783c7411e0b1e7c3c74f038bbe0882780c5df1db91ab63b386ac85ff0e241da42f585ea186417f46d98d7a1e3436c40e988ce13b2073c0e901ce189a77fc2cb06753bf603d8efb84ae16a271dc61f0c4a12d2706cefb1c760efc71e4e019dfa38041188e0c9dfb08b41178e189df70f041e58e389df300d40a6806e876f15741eb83b69def012477b4e379c560f0c7194235846a08cc1384e359c6a38dc1e28e409def0e3c1d94e35879a0f2471a4ee58cf2093c2d44def84963b92115c225045637ba1dbc047076d3bd6023823700dd3bce07281089de308b418f4eef81ca05340844eed8cee026404d8eeb84961724774c3ef0b510ede1108025076d3b9e1e984529dcb177c14b4ee380920f5c0374ee181ca0bbc0844edf8132026c2e48270813300cc04c4edd8466011c0f882208d0b1a943c786849db70ccc30784e29db30f840374ed79dae1a143c786a50e1a1dd4196858f0c213b5e2c085850c220cb43bc87850e213b560b68ed386ce3b2a768c16702d6009a759c4670cee13cc1f983b497fb1e7c38644519d662ff2225c44b00ce1142767c43b1d9b0f9c2004ea59d4a13ca765c679049e0cfa75bc5b71d6d3b262e382749d8f0b2c17e4ec5867a0cfc30c859b0d153b0e33b83ef09e13b061ce80269d7f083c75ec3a70a8d3aee31885b506a619fa75cc7a10e1f1e4c3874eb7811e09aa75ac3dd0af93ace28a8ba69d63119c2794eaf858e0cca756c79f0f393aae31b868a9d5313c431283409d4f13c4752c46d08de009a751c4f709d5) (q (ReplayFast.packedGroup 6 0x384606b84549bfb0454003c007042929a61f78f6094c329a426484c714c129a653484c314e937d62e490168d871c7436146e182a613722fbc06d00ca114a2a4c0eb1eb514f62cc85a704e112a61918384883b171c1e5c6390d150f06205841d0b5109ee0788626809f037407f404d9c6209ec714804f1c5e1224026427b84f60eec1de83c51c5638b42fd907884f738cc026804f04f638ba1dfc4ad024d085e31d85f70a8d0806072810a809b013c717804d0776137a027c3c71c520f2c7168e3108260f3c71983c71c520f047158389077614ec6fa83cb1c5a013c1da853d0a92157406980d71bfa328c70281ef04c2085c1df81fe809b013471783c71c520f2c71683bb00c60f3c7198201009a38bc1e38e2907760f0417f8e2a8403080425446dd80ee026a2f8c08302e514f61da84a98ae6113a1dfc6e50db909ee1e490731c510136026806307760efc716827b1c520f2483e8e32882b018c226427b809a0efc716806307761134026827b077f0eec1df83c51c563ea4714404d80c60eec269804d089a38b41df83c51c5638a41c483a884f738b4100c4131c61013683f8e29093e05246ca814f1a8e03740aa8e11009a013c1dd827b1c5a0efc1e68e2b1c660bfc2ae853b1bfa37d418481ef05ba046410086e10d9909ee83f8e29029e351c0aa814900c60eec2038415082e114c65185fb1c6e12a4255838905fe17c42ec8563210614f413d8e04a10707d430c854100aa0174034824b04ae0844840c2cf004d14f67088d95183e189c29e863d04960a246fa8d0903b60b7413081bb134141fe03183bb07920f147198e2d20fb17ec22940a780e2029a83dc48d021541e62298065019a035c2be855d0aaa0a6a83bc45320eb018c26e45f18776307c229844d0b7616a42f885d9076a38da839c4891c6141c603a80c7015d41be303860d1d733c5c75c832c9e7b00e479e506d88ce12e2835c73b0cc541a6748852f1c45419e31f8f29093141962bf8f16a0c719bc3368bf6a0c31ac43bf505f8a56310282ec0b7016a381a82dc0c30172340a82cd05715a618cc5ea50578c5618b455d50559f3e1a02829c4690971414630f86250971413e01c8033085141361ab904b8b6a1a0a824c14f021d411e1698340a08b130c07d845908f9410e067809ea083051409446c78d7a1b1a81fc1fd1d6d40f60d68d08a0771bec171503981f60b8a81bc43b16d940d63148680a06718bc7c5503197a22ef42648be497a3131c2618bd0a05f16cc341502d81d60492815c1fd0726151a814c63f0c4d409e04780fb03294096031810aa04703ec4cc50218c5e1a0280fc6450ef140762c28332a037092c13a501984960a6280bc24b0b513ffe2d98ffea02b17841b98694a027083c17e4aa1954210ec5554f8785963e1c77f4f8d8c7a3e32808c6590c4d403e2e0900d8c7a14fa7e5c5e11f95402e2da8f0ea0130d947fa50078c523c3a802c1430245400e1658340a003083c2a04fff8b6a29327fec6590ac53fee1e686de8ca314d432887789ff30b2c19e4ff784b60cfa75fc63b1d7d3fd612a8efe9fe70d5431886809fe309241a68f4a9fdf1ac43c746db8db607927f6c6ab0d6d3fae036806909bd3fa63148eec9fcf169c13a4fe5858e0cba7f1c14902513f8606784289fbf3f7c5678347169d3f7e1aa834f152d3f76032806903d53f6e2b485409fb3117c24b4fd78736124a7eac06308a93f4e0ac832e9fa30b2c17c4fcf8cae1a527e6c14502453f2e1b686949f93083c2e18546937f26fc28b8af09f8f018c26f4fc586d23ef27e1c24f06753f0616586269f7f092419946df8dbe11127dec24f1dfd3eee03c80989f73080c138438d871a0ea27dbc3651f293ed600e82d49f671e847d8c6a11e1d3ebe23084928f3b1e7433f4fad8bbe15827d5c1f304213ea61c483b29f4f19fc7a4832e9f4b177432a83d507c61582054c25701520a627d1c62f1dd90eae1d586611f431cd43bf43a38b820e8c29f4f858b7e3e127cfc6a10f013e760758f9b828e048a7ccc2450af93e5e14c829b04a6088237bc6f70d5d3e5612a833a9f270e9c24c80e702113e463578f8f8dee0a9a7c6c20f05ed3e2e2da867e9f1318ec29f4f858c6a14fa799c5c11e653e0e03e8f429ef301f40574f6781d605c2157c2af055a01ba7b0c4f51e8311842754eed8b663c3a770c5c10c760e9c29f4edf81aa07aa159c2b7056601ba76dc62b1daf13243304eb3896e12d423581229d5f119c2754ea5898e19823cfc2430af91e4e26286608f1b3de4281478b85a63d023c2c66b1dad1e0e1f48eda8efb19dc752477b80663bb23bac0331dbd0eae32783aa8ee30124759476f8a6a3e12386c18b0e191d9e01e8f608ecb16f47b34759829a3b82198c671066103f601680fc8a9b14d42a641ff805e07fa100c02f04010e5e0188396872b00c41ca40918056024208cc03d0231045e01e8116823700f408d4115807a0452080c02d0201028e01d80a2814f00ec05340a58076029210bc03f042d086601f8218842b00fc10a4103805a040a1ccc031073103fe01680fe8eab19c475743ad80820eb22a7c5350a9d1bae3c986ea8da31e4c368472b8f261caa39cc7930e711ac63cf86b08e6b1e7c3ac46ff8f3e1bfa374c7670dd11ae63b386b88e4f1d9c39a471f8ece1c9a373c77d0dcd1b263be86c88dfb) (ReplayFast.packedGroup 6 0x19343d450dd8c7a437259cc50b167140160719004843308a410c4e2b87c638aa837c58720dd46b616391aca1a3173c8684f57808a3d5a8bcc4f922f1155e11c8556a34b05248d2516782a6449a833c3f122cd41760829066a0b709148a4455d84721572053c0b3014d02e605c905c9fff031482d476f8b5a3ffa325c64b0edd1d9e09787668eb300d43ac50fb816e0a9c87d86f28e4b01d439251af82960802718c6551c613f2631e8fc8a177171485d42ff87a20bfa3d4c35d0f523c4a8d6c24906ba0cb28c7c2cf231d46ae0c48d62a1bb083c7e4841f21b946a6155901aa34f104c29f4eb98afe161475c423b847608427b0c613046e156c7b051a5895e049a179c14d021e0bcc17851a381a6027a10bc3e1042e3e628d0c63b0a894036010812683ff403410841ef845207bc0ff428f84ae0a3c040519f8b7a18028cec0d122d5466e069841b0db946662ca85a104e13b661218ed8a32f021404185a8a32b065c0b8519381aa11528c8c7610441463e1668026a31b0334226518b889613ec34e51898b7616a27abc1451ead3f0633c8fc0a30f0f9c1fe5185899219943048478a3073c6c2f5518187a60ed28bfc51d22fb28044f5851b1411147628e8b9b0a422f7a28ec5250a3a2e9283ac495092618fc779429b80ce41d2149c29b0b420a4a8bdc5350b9a1a928bcc3ef0b8a13ac30b868aa1eb16fc87a51779dfe18e42cd868aa2eb092c15490ef04e945968b28424a2e703247bc5171856212728b7c6130c3e0be28b6c0cf22d701dc04c51698b5a424a8b3c095010f094404351658b92026421346cf8b2a1a520b1c1630d9e1aea07fc0dd01fd013e097804ea2c716e42a051558046455213dc0f304f53af62e08ebca2c300c41e286aca2bf0f54037515d9cc60c1472f515b8bc6112a35ec0d30d79456606680ae8ab315641da515182a6137a13cc3e322a109be137859b04f1455e1258774a2ab12b41d9515380c60c9a833c01b002a00340109066a2a3054c1de45578aae176c2be514f87c6137a8a6c1c320e1452e8389018a2930554193455d8aba08828a3c155228b0f8c26e5143a1da08428a0c41f013544fe067809aa27b0324057513b819e026289cc38907a20ea226bc3db09ad44de23084f0a21f1c2c36640ff825e03fc887513587aa0eca899c0eb024d44c603a80c7013540b60e6902ca25f08fc771512d81c6049a895c46109d944a6401880100dd449e1ef84dca24b01dc3ba512381ca41ea890c00d002a01ba88fc1f305a94476005801300dd0bc6073810a85d30bc41748626a2370f7c06a844ca0ef069483b5073826e41ca873c23321cd1c260168708a233071c838502d829240b247ac8ef11ea147c47f4725818e0262390c45f097d0ef601980cf00dd0e561ef8454870f0ef41c383ad072a1c8439251178c5219fa142c27d050a16a2886c22722191abe357870b063d41ee0a7907aa22b091411e854081ff1b1c07f511388a61134216c5bb08593ea61e88fa89db3035c76c4c6f80e6028a386c70d18de060463b5111825e443e06e8114a21b0c0c18f47098d5a1afc07f43218d5a197c3848320a217053c24684dea213050c071810a8d7b106c04d46a98d521af408151078026014c04d510582aa440e1ea84dea2031b2c08b50ff8296043a87ec0e5021912ce0a184b2a1f71ad405150778262045a1ccc3df20ed0146028871d0731105e1ec80d3082e115237bc7a10e1e0cba151c6f7054543e62469048a03b1e5c3c7874b17fa40742f350f781ae114a87ac6350d1543ce2e786431e2d400631e90009673144459c50f18d5e1c2c77850ef8b2a166c14c50ed8b8614fa1dfc149077d12ce0718108896312c42598626a1d708dc11050e981c6050c09350e783e20842872c0d10131438e1688259067543860a581089b93151c11f853e9aab372465681831aa9437e2e0839d0a8d43762e48276a1b7053c77950d981a2035c2144fe181aa3f8286bc0450086077286ac16d0f2205b486983428f2318943c850d38b4e096412d877ca1a3193478b50cf8cb240a2866c499083e125a814c45f2051432e78790c99f3e1982863d0af0bcd431632a83691c610eae2e885350ad60eaa861c14702511cd639a878ea1831e5c3a585e68f2313cc1fa8790a17f119c25a50bd8b8609d225ec4bd02da169c1a150bb89f63aaa85cc077067d42de27b8eaaa103093412890808f531c5c3d48f16a16b0fbc7584ebd8c763af2859c6f90f0142c678b858b065911ce37d873b0ef20b8c2398664a15f1cec3b650ad8cb21582855c39307f942a62e785af0886179a853c249065942962b4829f0bd1428e1388277056e026a75fc5c91d7d428630f82f6a13f16b4341509d841e170c138506ba0d61e8a84dc45f09b9426624882f4a12f09e413a820304a2009a84ac34f0d05424e31883490cfd42461d3849aa003170c8004f878cf23e1a847c62f1e1d42160739084a11b049c077c0ef01da189a845c253043e177c14a410181ba0402217c5950b3e10a2213c42f0b32109a844c423082216a2843c2d104b20d02360c31f0e161b02361c3bd070e03fc3618394a10b052c0855083851e37d283fc5c30a81152e0a38237064d0866185854b043141e62cd85a7085541ce06f817d01fd3d861f185470b7215f271bc63d0a8d38c62ee86949c5715f4714c06909b9))) (q (q (ReplayFast.packedGroup 6 0x1d6c39d854f0606198a966c06501563e5a965c1fd04d54ad6077812a9d07176c23392c907624ad428284eb01d2169c1fa81671d060a5295ac5db0cee0fbc7748eb10106094c95a52c98cb2119c25f84b50ac2047c8a752c782ae4b1675880e907de1412961c29304723e5a7d8cfb10f014b0676e8294a57f092c84e503384920d348198f4906594af687e810d05a60cf295dc3ef09f23aba909c3e724251e460ab80e8897b05b43c884bca573465c0bc47938c5611643c9526788b2499a89fc077227d1e1639d87230c5612043c28660a4cb1ac439b877f24c94ade0ab84f2a50f171494347338c8e1cca95ac167004d4ace8cb81708def05641af86f71e2d1cce3158459098a1ac439952b18352347a957c7a10e1e46ca956c2b105254aae2d08274a55316e429f5065a0ca3c3a953d1e1254b0e741c851bfa37a46fc27552a38b7a09d28a5c2a9229609d291bc535246d441625c9105097d43c611690f0a5430d3c340529f87de3aba94ec62b08b21314323929b98861de2819c34d206547261088fa123914a6604d826ea52f0f6430044f1813a429403d84f0a52b05b407452938cae189a91ec6770cae3abc07483f5247946e612491b89ad700e401a8d6a875347b41d4529182fa35ca947c037006a0bf2946c08f1989050e2f08fce81c7050c071528b8c3e1a528ebc24b0b7a0aac8eb528982da1d1a943c4f90d15490692084f09dd719dc2ed8eeaa50b1c443d190b0a0df163c8374f358bb63cd28dbc5db236d4a0e1ed84dea503185c25f527f8cea178479a527d8cea17847754d6186ea05b46b052778ae6180278fc6571e3d4906236846f248216a2827c061007200cc02d9113209d3f6e0fe86351fb547f622085d123f928be93b8a2ea45f465c917527b831e323a93cc4411d4149de93a89a2a0c317742b047938c8e41843c950178b8e405a93ac6571ea949ce31a92718b7e151a8f6c039006e151a1d4d1ed075149a61c99268a4df195c25a526d872a0f7c7e350ab8ad242aa7aac5e106ee1a52334c62b0e461cec33486650ad218247aa853ea4d7197c71352698e4611e280fc535203d499e26292658f26498e3c28478a4c31bf43cd525f809211a425880f4a4bb3bf404e525b9e4e189a329c2c70c5e194a793c2cd1e4d49668c78626a4af007c01283f30ef9194e22c865282c305840ac8990a4ab17042145253830632a2928c0fb10511e162b483930a7d194e32987848dd3011c0248566842b085437486caa49f492c3ca8680a02b195c80a524b8c92492a926c3e90801492e16184728a9f17342b586450a9d4926018802b0809491e016803108fd49162b586450cc5490e31e8544a483095c1298026a47f10f48c3523d84f605c291dc0ab01b1184639e8610a473119c31352378baa1a9291ac025073a1e0a3c9c62b0f250cc62718591066148ce03b8178a46338740c48d6e87f73a841fd8cd88f27191c3c9522f84f605e2851c20f2442007c851522d82be28228edc24b23b6475c915cf0104e148a62b49000a3770b348dd44738c5611ca913cd130376367a8ddc24d237547ce2e18fc923e64882912c037006609ba1d4ce3707521502911c01f004605c2910cfc920020ea61ee83a8a43f008c0bd50138c7a404a774c5bb1dd13d9632c8f64a43b023c2db8268a4370f9c20152198c7a0be290bcd75199a062471252159b7a06c46c752138b6e1d8a687cd9b0376343a908cd070376364a907c18f1c490fde1c583f6a41b34440dd8d9c9a0b06940d48cec99d733ac6c881bb1a0933ae0d281a919d5482e903818f241334ac0dd8cdca40f318c0dd8c86a40b05341005203849e400a900c997133615ac4c94f398ba23ce28ffc255067d434e869879106813b0631e8ec09ac30d0c2d085a70d2a187427944219ac237440c18cbc881f103c21085a8a3fb1d2c2f551fb88b647e2641c18b031a320a8fcc3e909c547de77e809aa3eb062c0c68c7484ef428c03b8276a3e70e2c2d451f181a2027a8f7c5950b3e1092760c5c10a7e3b042a051ed840e009a8f1d1e31c0542ae855853ea3d71e0c7d083a89e43007c79051e987160ea28f3c3711fe947966de81871939478e65b817f1b99478602483b1004d477e2cf84f2a3bb3de41494e83843e009a6b5ce851ad611dc74151db84ea44c414951d988b6138a8ebc275226240628eac0450086076a8e9d1390a7e47461eb91c6a047408c56851cda39a46428e7c2951e860a728e6d0e70ab615028e5ce3b1eb612fa786c6350b7e3e843cf823b1e1947262be8540a38f37242be853e8aaf439c2ab8f0c9f431e0c03683dd04221502215c6450b9a15ac2a78fa10cc5109e213842b00723c8a8e2c66f08b61dda8e1c5411d6a151a782d0d30f220d0a760c2071d811e0e2a38dc904211d1e12a8f048b270fa42c987630e2e1d1c3c150a580ee0272850c61321413ee61268fb8824b177c14a90a50ac5038e0718124a187430c094814305f113be1f784ee9e4f18941678f2709e5470627684ef08de46fe1fa8026a37b11b41f984eaa377080c0fd51b98cfe3d247a551b58b7a093c1385087a36a421a835d06b21e546de12585bd0b510ece1eb83b2a36b00740108172a173007412690a280f3027403c90b88f3b1e7478b51b3858a0d1485351b1863219243314f938c763e4a3c5c6250f150eae32783aa8f53) (ReplayFast.packedGroup 6 0x1bde31691b080330d7437b90f30f4a1d2c39785cf112a18dc85d80190f5225642d784430bce15a42df853f0726461c4b347a986ba1bdc87987a10e1e4b543d2874b0e5e225431b90bb003216fc87a91ed13521ea45258a9f10ca26ca3d4c5cf06ba0b1c2d784430bce15a429f8393080a0ff42c887a9030e0cd24d9cfc913660e7c248837f2102404a4d9d0f512ef083c84c8fc88b13092496a834b0b6e023c3d487130b121cbc3778403121f40ac75b48958a16225244bc31d06361b6a44ac35d12ee43cc3d0870f121e00644ba8895112e4b5453189b30c72107444f84fe936726a455a49778a16243c00c869b178d243e00c850b0dee243c4aac51512cd243e264862b0c920d7487987a30e76199418c86610ad21e84387850b25aa1454553900114a91bde34d86f6913f437410792f304a2437c1bf925e8def142c00c8515173d006600c845189ee3aac2cc8ea280331a6c37b845122f24c9400c851911e1006631a85bf23da0ca44d4889f121e428c91085a704a2093400c92230ef9243e28c89b288a345e41ae845121e61e943a5872f0b9e1bdc31a85bf121e25542d784430bce15a429f8393230e258a487c5bf0c6a4c6444fc35d21e61e8438792d50f4e1a8c3d2874b0e5e173c1638a490b5e110c2f385690ad614fc532839322720ff432c859114c228843d444518dee1a6c1ae868d113a227c4bb91790c6a243c26084c7177a26a455b924b08a2090c3478a670f421c3c96a49a98b7e0d7432482c7063218b41a392850df61cec1708fdb2361243e34d86f712ee45e44d4834b121d26a637b869b12ee26a455b835d22f218d444f889d0ce61a341b593191d12299c26a824925ae4abc3d449a986ba192416383190c5a0d1c332873b2509247622b84f2921f4c6453346f78d360d74324862b0992243c31a85bf250e4c0c87987a50f461e843d3872f0e761e14334870f0d46198407b8315063215a42b5853f0726247428a82f92002187c89c86f70a3223da37bc5cf06ba0b1c96a8a471352288437b491d86ba43cc3d386a30f421c3c3d2872f0b9e1924163923f20de3ae43d4832f0b2205f448e844307f94c0e28a9322a55f174c2284a218b5e110c7f285330b224c0a487c4c90c560d7432492af144218e494385bf0a2a4c6c87987a50f461e9c397873b0f0a19a4351866101ee0c542b4856b05f2400429f861f148e0e4c89c85af0886243c299818908094c6e34d8a210c724a1c28a92af263229627f2c4430a6606342004a21a55e1324315835d0c9218d42df9287144243cc3d287a30f4e1cbc39d87850cd21a8c33083190ad214fc1c98fe5247f41bc0c5891d123e16bc91f506f899214542998a9d88862a727f2c35d21e61e8438787a50e5e173c32482c71d723f943d4859120de247491f891ea0df060c20185151539288631a92870d362884837834725e941be28a8aaa944341bc98c8a20a55f1324315869b06ba192412492af0c724a1c2df85152636173c87987a90f460d2c39d87850cd2198407b83150ad215ac17c861f227225a298dc51504924c6c1a5896aa6371324315835d0d1a192416392850f521cec3c286690ba6198407b831508a215a417c861f22714bd628a896aa55f092412e869b06ba4bd42e792af0f52145499052f584ba4c6c97a53258a3227c2991c51913c94c8648f834b14354c7e083806ea63b4c6c510834712214c6e1a2834b12494c661b592d8a62f092c13853158a2a2972989c24b0bb60aac14a4ecd811e16dc76653118cb20bfa987c4b70972184c32c930d85fe12623cec6490c521e72796c66501ee3cb2985c44108963a72984d0f31e2e175c5d74f7b86ba192478b868f0bae3dec28c8bab1116221c15889e906d63a0a983c515155d4bd6837835d0c924bd43d0870f235a145450d52f5a1e63c5c2eb8aaaa5d718ac16392ea8f3b0b1c1ae8eb90cfe4bd43ce52019372149c561506b932e48048355305a4460ed28a9c06522a54c0e0c08334a60319641d784b48acb17642b245618aea19642ec83af0ac14bfe1b581d6a103420484e52fd944a0d1c48a525786ba4b548d989288023004400c922324ad497e8c78f8c8a7318f4760918f04f6039c92f42c98a720b2435852a788d23c8c9538026a5f3170479192f9004d4bee12790bca497119c33b86592022492c25a52f9873a1092933c62b24cd4bde2dc83a98c7a0ea23ceceb90f394bd63c7858b17fa3c4a94cc67725314b7e31592dea5e7083c7e4841f04dd42b62ef90aca5e3196489c52ef86964872976c59f1d614b9e75c92e6a5d70c64974c0fb068e0b8a973c79d0b161a12095c0ed02551a16342832ca3730d348dc52e58b3e0a5a7a6c5e11e994a2e2d086949e3f0cfc19e85a1251517c62d086791e3e195c13d85f0a3b316343a091d8a5c71d0c22d84e30b1a4712786c5df1e1a155c8e4806523b94b861bf9218a5bf0c641618355207105be169816f06794b760a881eaa07740ec3ca4f358cf23cd2932c4c50c56499295fc2a9257d4b6e3aa83e5256d44e629f91391f591e463c88754a5b3171c8ed52afa55e43ca96bc5df25334044964924b859a3c9c1d88ed0a023119c808506f86320d7416386430ce24a14837924a84873f249109001041e3ad400f806504864a6296ac34b2359476e15491daa5a709243d452d1804205c2967c56b0c92)) (q (ReplayFast.packedGroup 6 0x1d2c19a858b0bcd3ade29c8a4b0e26192400c92bb08e218e475b85af088625ec2df824308963ce41a5808f19923dee852809d07ea3ac279cd1ed08ce204c53f865924964a6489c914f0aaa047c25f4eb78a72292c3898019257611c42df844b16ca11041218a5106960dac7434243a146488412185a107624b22389ca4b0a72006432482c709923a8c5688639250e2dec75b8a1126322a0c124834b011e16fc389833302ae3ac45d8844b07ea10ec04e8cc89d6f00642648ea315a218e494386490b7e1c4c5f8834b257e2a0a389cb7b0e261c4437786690f0a3c5c18a80f715060bd4124834b207d29ae21d9186949718ac00c8649058e3adc264899911fe0d6c525899f0b5a2254819908f125629ac48b4a4b86b614e400c8649058e132423892bb12c216bc221897b132a18d42df92f10ad23b6c39d8a4a9e5b1d2c6f74f0ba15e37ba1d4d1f310260ea275bc5390c5600643248f0b09921f543e88999133e16b444a908f12561e5431e873b1db615ac75b89949e2f170c789c4710bad3c2e2388649257626644b085af088618d42df897b132a4bc42b48edb0f0e1d2c77dcdef12e13ade33b924b2022130479382cf059a19840b591e10ad242b24bdc5cd0ad625ea29cc53910cb195c7e543358e221d3c19a832d030214ca29cc01910ca264431586490a72132434d8bf925421e5c3ca878f0f321cbc39d8bfd0d463b6c3328569062a0ac42ed8eb70a6610e4300919f0b7629ec5ba8f3f17493ade1a78bf114120dac0ef83848a7314e434e4bf1858e0d6c7e94539803221945f984710a72299627f90f48a730064432899109923a8c56486490b8a18d43458bf10a7229943b64ea38c56192418c92eb216619925f8c6350b8a1a2c95f8a7b0b623a8c29cc6350b8a19cc46488c70ad215ac785853f17e2081c1ce840d0cb2177c8568efb0a713a8e5d28def8ba211042f34a9f8b9a179a432c62b003219241638865153e2ada563c67b0d39219656380190d362192563c471158e13fc626d0f50d392b1e34e864900320b1c2e28671156e26ce0af845b0f1a1d1427186350b1a26ca55cc50917612ade2848970956b15a49784a9f82be116c33892a10f2a1e3c8ec877894d740043ca8a678ad2299639d8eda94c30dbc7184a4b8eda1d3c38885e70a66162c0cf83348f1b16fc31a84c90c561c8c39d878c94430e4c2b48f849417282c2b58a0e9367132422d862b238a1e724bdd0c71db5225632483190692415433248658a122eda3e5d2e30f011e7635887810e6e1e369318eda8ec716bc79c46db8b323aaa2ebc24b2145174e2638bb88b1318ec87642f98c3e12e200cc0190f3a0be47bb44d9888217aa189c4430b5e17aa17cc64906ba00643ce82f926120c4c5348f7a862700643ce878d06ba0be43248f170bae29749848f7b12de2d8c2dc863b0b110be63d0870f0f461cec3c6879d0032192417c8edb1442118444a878d0f3a00644bd84d900321e84387878d0f3a1e943978671262a4b5492b895f062615cc4c985350ba6484c4b743138f3a00644af85b70b7218f415885db0ec50be63d0870f0cee15a426c85db05620be42dd8601071a0fbc33b878d0f3a00641ae82c7066a055c98a92d524ae1f2c3e6863d234e490217cc9b309b20ac42ed85690f421c3c3d187230f1a1e7400c835d0c920b1c19a8f130db6288431584c910ca4b5492b895f0c7a16e429f82f907260c4c23c48658992245497e81850b7218f43c246db858e0d743d0870f066a3c4c26c82b10bb615a43d2872f0f1a1e7400c86db25aa495c4af863d0b7216dc3b1c53f0c020e4c21c918712dd1b6e15885db122a05640c381810b7218ec4d6853f0c020dac1d291a3089a07a4651457f8b9e179a1c6c2471dd10be615885db0f421c3c3d1873b0e461e343ce801906ba192416386710c2e115c312846709aa0e3431584c90ef211f43328c4d01ee0c5418c836b05f248021c6ca610b724a5c1c64313858e0d743d0870f066a055c2b486490f461c0c18987a70d461cec3d2872f0f1a1e7400c86710c0a292c43287630afe492420083fd07260f2453084c90cca14cc18e831b0a3202ec36d4a6194d616e48d9853f0c7a2ae2525c4390b7218023b1c60b0f4a21943b185b7262926ce3c6879d003225ee124931490cb0f94279478d8f3a006495f89b30f1a142c563478d9366170c12582a904e207f413a879d00320d7432482c70632292c31686fb0e760b94170866501ee0d1c26084c9098e25ec4c3863b08be1e3443249b3a57e1e7400c93070b86092c154827103fa1e7400c835d0c920b1c18c862d14961bec39d82e10cca0d1c264897b0c7626ca525c7a3250a3c5c1a385d712dd26ce23084710c5a0c6412582a904e207f413a879d00320d7432482c70df61c0c39d886505c20b94189830f061a46c433284f5068e00b409a804f042608a426691db22621afc356836b1bde02c44d9906a90cb1bec39d8f2d05c91e763ce8865069e292c28a890894ab176493b4a4b8f3a0d241a792bf0a2a247a26cc01909b129262858954948f1e043bf86a11d5a419231fc5e30d390c4e01f803d06250e8631f8493092e0e8498f4a2194d64b544bd49b38496176c2de9071052e3b742b9863b0a7e467c1d2844c93534454193489587de13d42754865869a1e7200cc50b00311ea622190ab0bcd) (ReplayFast.packedGroup 6 0xe341a78c42871b03e449143358c5619c43bc879525423c3c2d6869912490b263158649058e057433d811708e2135426482c90b02317478785050f2a1c8c39d84791db60e4c2b4900e859318ac33887790f2a3c3c2d5871282bb002408b862b08e2057429a838d09aa132434b82c9066a38c45658ea313250e360ae85810a6a002408b84710c9213542648c5d0d2e1a64282838d1db61e1c3a5836d1c622fec6f78baa871b170431e86970a6a15a4800838d14fa264c1a58c42871b19548308fa90a7d057600481170c5611c432482c70ce21ddc3c084d509923b6c332831902ba0e34289869713720dbc7188acb0ad61a64567438d8d2e0b220aec0090d3219240048671058e18ac3bb811708e2135426487810cca3b6c2b486b10e6e057434b851308f20e4c31e86390a8a170407c8edd0a0a282c72e836f06063a7a0aec69702ba1a645f3415d8ce213240ae433586de0de461c8513063226e2164c649058e19c456183190cca1e043bb853518722f8c1bc8e3082bb18ac3bb87810cc215ac5f180f98caa3f2a004c1170c5611c400c845d0012115c22c8335131203e433d92a1069e1e3c5fe85db09aa13240ae85051d2d057633b83ef09e6055c1c6875481f3002422c86ed08b9002622e85e30c56006432482c70ce214f4264858d112a1c443ca878f0e461cec3bc865117fa0b24923847d08f21994330858f0a6e0e4c1e4831b0ad215c43af85b90a7e18f4495882b069e03e4199815d00111c4677692a112c11bb608b80190d362fba29ec45d022e18ac23880190c920b1c33885bb099214f42c6889509aa1bb4950834f253a1e52376c62b125618f493285350b02265484785730f2a49a429f458d8b1a14f400c85d78a1e2eda2c6c69b08b914f6264845d022e18ac23880190c920b1c338898909aa1a6c5f792a1069e4a6c3ca445d88ba116408b8019099226247518ac5066a14f423884d517d22dcc221858d08963a422c6c34b257e29e229ec69d0a7313e42e283ca88bb18ac00c8649058e19c429e87790a721e5422e453d8992045c23884d5003219242c0858d0b0e317434e86890d0e310c29e878d0e5a1db42eb87a912c20d2c5288f131d462a8a2ebc53d022e11c426a84c90d3a3174621868900322664751834b15a2175c541453d822e11c426a84c90d3a317462186870d1214f400c84f923da141c46489911d460d2c564889f14f514e629e84c90c56006432482c70ce21de43bb86b10f261bb43c087370ad2199423c831907261c4456a85390b821c4e31e86388e23192433882c70c6a16fc31c453d8992045c23884d5003219241638be913123a8c562869d0ce2132431e85bf0f1a0f2c396874f0a7a2f7c27c8b730b5e18e42c68fe5188518e6264862b0eee1e7229ec5bf0ce226ca29ccc01133e2e0456a85af1e2e18f454485450492023c1a592ca88bb3c3c95085ad13310cd622d845917bd045e4328116854b16fc8f64243811e297a08bc639066a090c29c862b08e2006416384c91d46045c3898ad510520d3c950878f17fa2fc44dd82b10bb60dac9628e83259a055c0b5877b0666091c1248295144e16e47c041178486132431c83350a7218ac23880190c920b1c33887110a0a14f41a792a10f2e1e543c7872f0e762ff43328bf1063a0c6c08b82a5075326bc4f58f3f13b50a9633b84711d5e03a40b58167237a16642d3859f02ae0ccc12483a8822f178c233849f08e209742de82b91f7248947348c47054a1de437a845d0d92045c6d98045258a03ac8df453d8a72090c19a84710c721c44282801917022edc29e8a8904920d2c79f872917fa1e4229ec2b9041e14f47574711848618e419a85390c5611c400c8649058e0fbc2dd8711069e4a843ca878f0e762ff476d8bf10ad23bac38a8eb102ae05ac0b3863d066647b412488131d811c564d78249258e1d52388c2430b760fe42648639066a178c29c80190c920b1c47088e311be239453f8a8904920d2c31e8a67142a05640f08f4b0e221c5439d86690d461b4c76d831d063614cc0c98517017e3fea533c3ef1d62055c0b5816706663b04533871094ff090c7758538949708241384713803220b444a88e48c7318e400c88ff0a2e25c231cc335048614e431580190c92132431c899f112a24aa31cc4710faa267c962816b02ce18e428291bd25ed18e62dc87d50c7a47b431583ef1d823abc2b48edb0f021a84805889f122d0cd634d82438d3a1c4c525853908e2006432484c91d464aec12183350b5e110c4bd86350b7e29fc4dd8acd03c2196489c85330c722ac253fc5bf0c6a110c2d7844b257e29fc1a5808f1d223adc04f8b7980ce3f1a53fc9af14fe297c0f08659227214cc31cc5691e5a1d4219ac2430a72292c389801909923a8c95d89db154607845b284410a661d343878f1717e20d2c52842438a72292c38986490032132475192bb08e2090c55185af088625ec56686350b7e196489c856915623c2c76d4243866a0d6429c8a4b0e26192400c84c9257611c431c8b790b5e110c4bd85bf04863ce41a5808f1d6e4294392904303b13ade664926d19952de631c85390e26192400c92bb0cee11c4437886b263229442d88b6525ae11044bd8b78866b14e45258713058e192400c84c91d464aec2388eb7154616bc221897b159a18d42df8659227215a476d87870e76)))) (q (q (ReplayFast.packedGroup 6 0x1c743598397000a0242931c16505a61d1a824c5e5079a3e42637c1b318dd0bc6824863d05e1498672e899aa4bf14244a14a718a0a29c4280525b829607aa8cec2a92339085610a8114a4b3091479e5257926a00644a34ef9848a3be23dbc7b90f9200643db525180e243ea384c12f0e11286e5488aaf069a286a927c15303d5492606781ea8bff17fc7085241829e449a91fc48d0a0103f606f80fca473035c2ff845281fb04dc07e5235839a0d0a916c043008e0a7278dc5e91e3642b2837d06f105105860b0922d11fd1a16124868496af204456a8a9b069e24aa408c81106aa0d1c5ab4811933e0d244a8411790222d5c08b8ad4a4632b9c5b38b7f00122c82909cf631512245c1a78a449ec73d8c5ab835712a13d8e1a6834b133d20467b18353069a2a6a34fc69f1021483e162834905c148065bc91fb87be114a8f9d2510fa1408e8118bd2a3db267456980fb17a93e1e31e928f1f0d477e4ca899d0ad626620f2c0bb026e06240f2417787be05da8ecc6cb0235472e2648664a38b40ec33f51c18b6618a42b590c11dd946ce0ba817108c200748df47358c521cd28d8c65708ce41828c9c5dd0caa1ba28aad1bd1da24702897c35521590b9e1aa8ff324c20b9a819c037225d0efe1ea9155077d2846165928890fb40cc43e8a10a0c3011402484be9e0f0b0c18c847294232844783851513c93c1e28c8a119422145c5d848d38c3e472a43ecf072066065c43e836711a521f6783816d20c2435c86a851510f941861b38f07a0663c1c5a84273855209ca819d03306de41841b49033a066464a8d4cec522a1469e2958e2ca327050c8c985170a1e27ea8c9c9e50a262e52819cd61165635842879275167935860b68d610c3e189481948d396a2284446a88d321a9457e024915ea09f169c2cd904ea2e7032488ad1530709281e88a8a070a322fda88ac50b0a1a284a5ffc4f90d392eb69438619067528365068bff0a2a2eb25f2ceb10b3e3f3a506cbad17ca145c5064be5975a49d42878be4a1bf0bfc25b50dd83123312868c5c7216d193e07d8d808aa3193c2a850c78c7a19dc1fa9258a16719dc31345838c7a19dc233865724b510163c7868287ff10142c183fea1630d7486850ad8b5a19fa2b3c64d21610ece2b38563071e0eca7a7c24b1e9d17561f68a0a8aa317542a850ab87e60e42851c63301f60b9a823c10d21fa411a7a7c5e11e9d404e90182cb20263e3475f9204a13319dc91c4f499e9219fa847c4c909862fb2840c1d700fa076a837c63d006e00d417d42f38c7a0bdc17982fc9e933d24199506b8a5e3a6a832c5070a1e2e8a830c9cb0a2e2caa82ac009137d40fe5828009168140ce8ef8694a02f0d3c3424f2d9e5a1e5a752c6471d4940462de91a8a01f05641994ffb8a1214344f54fe580122c3a7edc00915ed2ae655c8bf29fa714245c74fc78a122bda290cbb10a4228427d1cb1100122d427c0c9891e97143c4b84f39838645ca78bc51717493c4e9188cc69e1700645754f078a2a2caa775c5110a2a277a774caed00322c9a0f1c1e303213ade1f78ed11d613a8e5a4801916192be600c8af89d3f2c8c00c8ae89d0b00645774e8380322b92519c34b1465397600c893c9bfb40244e34c5d8a2a2e5a623c5150a32279a61cc51512d92fee28a8af2969b2fdc2848bb496770aa41374b2986ba2c2a567d00913992b2e28b8bb494ff176c2c64a7d8b5a423a538c3ef09e5299e8fd8f071f4529561b4928b1dfd282e2dd8f349393176c15886008e6b19142d6856b2195153e2d6854f0e6a3c3a4d9c5e10d29238e1b08ad891bf25240048936919301f47b3489f80fa05c244acec523251e763ce89c90a2e2ca2415c2b925451aae35586b70ef11ea634d844a8f3b1e7459d850f16511e7693a8b4d0a2a2ca23c9c63b0a811dde16186330eed1e4600e802102f11dee36486e71bf91de603880a28ebf052c77947498a122ac23a2d19702e51ca62958e7a8e2b1644200471382be493429781928db31b64081470981ba1c22388c62f25410e5e1e483968ddb0624907458f8b8248d22c6c6771dd115c62dc8a548a7b19dc80845378ce6405a22ec2a9262d0e361a3834b144d0cd632a906085931d143a487790e2e163c199415d8b6a46e208bc345151100261c682c902ba116400481170c56192419a8699157e16b478787950e763b6c2b580f915790e36164815d0c1618ac33883190692493a19ac2c90cf6057422b8009022e11c434c84d509920e3422e850507de0b240ae845908ae002408b862b0c920b1c19484f302ae0cd4950834f0f2a1e3c39d8bfd1db60cbc3aa856906b2092471885370ad640045384537a4fa29ca19ac62b130616b478787950c7a170439d83351db615ac4c0445d88e21a6427584ed07de112c750852f1c860df41c091af1c623a7c74282f506063b7472e438d8992045c23884d5059219ec0ae845908b614044bf834f1d2d0b2616484c9022e057422c80090d2e2b0c75189868593057422c811708b6002434b8bdd08e2115c26a84c90d320b2428283ef130e2f9c33a8649058e0ca427981570c7a170419a8be30ad63b6c2f0927d0f0216a453b870f048e0d2c19943358cea177432a8e31232e09ec1b78170859313ac5f383ef1732112c93c415d8012045c31584710c920b1c0ae82c909aa132444a83350a6a) (q (ReplayFast.packedGroup 6 0x3d6431b878f17fa0fec0058019102a0b141998157006e00e42a285430c2e1664279800c801f00a431b878f1d5a1e5439d87030a4e002c03083fb0c5200d401b8039001e15142a186130c2e18642ca859b0b721704092805d102a205c412881906ca0d0c879815706c2299c3ec9289103d017631b87990da61e5439d82a5001601841fd86290c860d4c02e8665063220bc41883650686055c81387b480bb0184152835300be017401483270c6e1e5c397879500160fec31486430cda00e41508841106220cc78e87b485431bec18c82c308e60b8c23b8c32824b190c41c889b1036158c18c82c30426199418884c10222129425c8892801f00a431b87950e76002c03083fb0c52190c01a85690cc2003c26288390dee206a007c6370f2a1cec03083fb0c52002c32185690cc2130433187970e96149c15285b500ba003c1508319105e20fc41d825506ca177c2b986591082173c2f48125053e157414c8e3b096e48d475942a18c6e1e5439d806107f618a400586430ad2198426080290f1e3ab43cb874b0a4e0a942da800f102a208c40b881d0bbe15cc12a83650cb220942e785e921e6049414f83610aba0a643ec8e3b096e07343a340298c6e1e5439d87970e96018415285b500160fec3148643006a00dc01c82d70c7a402471b85450b7217042b486630cc200a442c884d0b9e179c21e884e80530504014801910721eac42084cb0b9e17a415090f08c6f018415285b5200e0fea293c061054a16d41fd86291f66018415285b507f618a4787800b00c20fec1528643006a19b43ca86370016145429346378a6a00dc01c85690ad6150c2a285b90c7a210444e882506a63c1a293c7950e761e5c3ae800b00c20fec34786290c86198c325830310650a9601a82a50a4e202a152c06107f60a948048527100a1ec47f987950df64b7c40342a587f6002c29386371011018615288d7100221a401a88a30016197442e867904aa01842ed858d0dc5018602f806100161acc2e085df0b520fbc371465d86521972400c2a5006a228c46b83f900ba017c32e9009064e200401a805d00c2137c2828d6a8fcf0a6478182928fa3126423085028d3f0c6416182e08c6f006440343fb80161454441403580161a3415287d10d39003641e851f1065002e1fd800b001a1a7c435869d00ba00d401c80610c6e13ec3f3469f854a1a7c1fd800b11b6238431488551dda1e5439d88290c922122414c8290c7a00d401c86610cc6130418a84990c4a41ba34fc3fb0016236c470862910aa3bb43ca873b0d3d215601b80390ad2468234fc3fb0016236c37b8848801b0fec00585db001a21ac34f888d0a12231a3f3c4952136126a006c3fb0016003434d88e08fa300dc01c863b0e3b16e42a3469f89ea413c2c6400d87f6002c34f88db1fd21e5c397888d1e7e1f42005c00b08be003438e88730a0e21da38ec00b0c3a00347aa871c8067131c3238664801718ec006800b00ba00d401c80610932137493a871d0fcd003601a803908c2016c02e806110ca1372005c00b001a065c01987bf9e5e05c2019c36d00ba00d401c806102861374019846100b718ec24c4033806a017403084dd00b6065c0f580330f7e078428688c31152131c422cd4d194e060c6e247bf8a1a1efa421c1b119cd209e6f882df1c1d1fee312849a8fe3184c30e849a8fc3189424c47dd9b8240f46ca471d8a12145c3f844db9a9e494c6e343fb89b60fec38e47bd98ee35140bf8d3887f7136c1fd81570f7a228442a887110720b1c1b686970d3238c4451889d113618a443085d1088215ac80e90ac8f7b136c1fd800d001646543f087dd09b61ef428788328fc31f7426d80090f7a143c42747dd89b61fea3dec7bd00121f723dec85724ea1f821fdc4db0f7a0fec3fdc85b1086220c34c8a0d00ba016c030844109be114c1b6882706b61fec93a850f1169209e01a80391d323a6c23b8d7887f71a641fd47dd8fba49d441d43fb89b61ef41fd8859001221021fdc4db0f7a0fec3ca8a7d0d2e1976422800910b90fee02e806109be1ef4264862b0e461cec413856907f6199439d87ed06da1974718883e8cbb00dc01c80090632490c40b43fb8ad21324315805b006600dc01c80610cba1924323883b054a150c2cc85c108a6461475884fd07f620c2413cedb0c823f2a3f6c6450ad63b6a3dec05d00c2228442a86970d32137c451889d0f7a1e543c78bfd10aa228c41c82c710c218a402e800d0a4e202c1248ff1065a1fb496792751136049c4498655098e209c1828db090c300cc01b834d1676202a3dec5ad212a1ef2413c2c70c921784381873b248a198c332889b0ad2131c2b18893042649d4186835b0fd9136e79784da90032114413831911ad136e46d88a500ba00d402f80611092402419388290632200445e84db098a47cc6b448019092236c452900910520c6402f805d064e0d9412a880110c200d401987d123e631d419f8d63038206346a148019092236c452900910520c6402f805d064e0d9401a800d024620048f98d65037a34b2430c05d00c23edc30f862509be12e238ec849114a236c00488608d0b16d434246e3910e147c46246b3806e00e42e0857d0a85149e1549224854b18d41524397808e010c2d3859f053907be0f782bf8fde148c3f541ef8a4e14a443a4091817a09840f786e3057e) (ReplayFast.packedGroup 6 0x19bc39cc24f1f863b2431282d310a60254844841f004e14fc1c8855523a119be45390e321ea16fc31a82d70ce61e0c7d0858f081a095419d833f0b520b4c2ab802700fa0a4a31cc0790c6a16fc34b86388b0301e42df86350d2e160431ccbcd13222c3c319c4c901f60b922c0c38306fe0a7c34b86350d3616fc2c08fd28b0f063c64f458189923f1c22d866f05ae0b0c18c864905ca18e433490230b02161c60d876d0a5e17aa2f6c5af088617b203cd0f509ee1a5c31984f90ef61a6c34488a516ce2f4c221897d14da023c1a8836500f21bfe2258cc88c6713e43bd86970dfe03ec39c86350b7e2dfc2648ae705cb18cc16183190c920b9239cc77b09ee1bfc39c80fb09f20b5c34b85bf0d3628342218255208e20b41a88a87114b0d948ed482d889635c239cc6ff0e7218647db473989921dec07d8633105a0b0c18c86490b7e0b9633287810e721be4152902b05c920b634d869716221dec31980fb099216fc3bf874f088614cc0ef81e1105a0d9c8ea885e905b1a5c4e1477f8e461e14304847c8dff13e43bd869712c218d42df869b1332267422184c9105a05b447f893f061f18cc16183190c9219a4332874f0efe14cc37f81ab034a0c3a416c6970faa21ca3bdc4510d2e20b43bd9009157520b634d87ad865221f23bdc6970ef64024569477b8d2e1dec3d685af0886201c49589950c6a284416588ff0a7a144c4c447ad8f5a3b5445247ad8ef61a5c22184c9201220b451388a90a6607843d689ba91531d443978f3f1561229687a86870d121dec22886970d360fe413b8abb15a22b4c82c8a8f1376110c2d784c9100e19240f08533159a1d3c391873b24ce198455a8ac48ef71a5c8bc9009154517162e285c70ef6468c3448e928ef71a2466646b780d63f522c2c23f048a0bea120c5af08862a7a10ac241047a09ba051c3490b09000e1179048800308943bd86b701460004001821489af053c24784d691330f4c8c648798c1e0cba2adc55b1db9219e047872f0dde243c1ff4821a1fe410c63f480f83d2079c037480d87da0e423fac10900420842341c09d013e006c81246118b8219e42d48ee504b6163c01342e78c620b9a2eac7470c661842201c02b005e00c42d986830f2e1cbc37784030b2209ac2ea880e8c23116430845d5805600c42ea426d80ea031c13680988f8701dc0b8444f87b2113a3d6c36710bd05de45281770d2e233a2eac44307fd05de015802d10f2175440685b50f860d5c3d6867f0f321b4c0bb88c10a36147c0ca88ab11a2056c93a87f482ef175440685b50f860d5c01587ad0cfe1e5c3cc86d30f2a1c8c3978879005a05dc0ca886702ae0fbc7548899123a491a3d6c629119909de2e1824f2406083c80982768bab1f0c2ea879d005e00b495f88210c620b1417345d585521eb4017802d20120d947ca8f37104211dc87182c105a601f479c8631004e0e1418a82e50df61e5477688670baa232c40c87c2914b234428a887882ef00ac018921a822b06bc0998305022a443c778400b801605da2c1c00b0b05228e00590c69143002c8af489d80163c1244dc00b2365224e0059154911b002c75b43a180160e82443c00b254d220e005924a90ef002c97c48738016434a438c00b1da121ae00591be897b002c25e486980164782430c00b1d81217e00590d490bb002c793485b80163d5a42cc00b231d215e0058ed890ab002c8294469801611a2157c00b055d0ace00582b290a7002c7a842bd80160af23c5c00b0f15213e0058ea6909b002c791484980163ca23bec00b0ef9211e0058ef49083002c77140278016009a037c00b00dd20fe33c867702e920f600585bd212d20ee131825f18c920e6131825f195d20ce51c8a5d069e2422418c27504a2093c0b8482f8cea4a4a414c29b0729209630e86210c2e4ad208ac1330229032e06591729047195c52a40a582a6029240fc2cb1f0d207631288d285e31884178481b8c62483a1d9c59f07652066318912e8a9f18a42a748018c66200207ec17d01f90dd61ba8d60902f0db47a7477981661de23dac36d0f69205631e8fd0901718f47e042fd8c7a0bf215cc2b923692026125914a900f19144bd48058c264732401c63d2185174e26485d290030b1497447d98c6640e23dac24b1e9900160dd812f01ba129c00291008f630d5c1a9892a8b0b1a8438782c52126161419647ab869e2fc23a3c63320891c7e0cd8cf48e13196437446a78d4e1b8e401851711211ae642f884700322362359c0190fbd1a9e28a85190fd5197600c88528c97184c25d42fb8c7a0bea31bc6370992130c4fe463793da131c4f9407f9ed202bc229844d00fe176c8c443ad8a2a142450440a59d8a1372002c6b90e3e029400283ac8bff00ac05986a68bd3123c0a792828b2719e416590ce8a4f019c032857c899718a43178bc8898b0f7c2ff4481805a00ac63842f1829e1214178447ba21e046a23bc2a920320a4c780919888e7007c011817885ef18f417b43fb80fa29a40bc42e38c7a0b3c17e42a58902181423d42a186f23f0a092c305222101867968f0e80bf169c214405d81f613246c040398cde164a01bc2df05ba32fa01ac4e902f100a623084f2801f18f4763400d807a1c22005c6370f2a1cec030800b07f618a43218035001e006441c800d0ad23b5a006c2a5001e0924014806104ba))) (q (q (ReplayFast.packedGroup 6 0x2674004897d0c4a2b1c4cf8ab7105a42dc27b859909d50236046897b06ba1f541ac826904ce245a134c2cd059e188c2de91b7109a476a133c97b06ba2674004897d0d36267c31481df05960b041248f630b6a19fc7a487970f32055c39786a304ce0b2c461826906370e4c535897084d31f5416588c304d210ec4b842698a66130442e8503119d099e1658ea9156e20b2046c97b06ba1f541ac82cd059e18943118619133a1924004897d011a213485d89e1133e245c31485b5069a19fc3ca873b0d3a0ac42ed85bb070a16a418a82eb04ae199401384c107361262046c97b06ba0d64046891723b616f42e3869c811b0b2c461897b06ba2674004897d0c922384338819704ba09242db89ed133e1a6c39e866723e2099c195844b06fe1a6c4cc8649059611e42db87cf0fa623840cb808d04d20c6a23cc29f099a15bc2f6876d0ed61cec3a1866121ea181427b91f910590c6e23c8e171a1a329418d831d0d5511e644b8d1d19821de413286b51c961b5c17681e51acd09a614f8999050225c42e8876307ce1da43528c35060630aa046c08d1982329418180b5196a0a0463542678d361cf44cc899d001225f43e787d30faa189430f862304ce15a42b791df13e6177c2b182e908f20a0471089f7016a3482133c29f0b6e09242f6876b0dd609a4133808d03fa0dfc17a8107055e0eec22589f79c42225c73d46678d3626741ac87d50c4a187c3118619070a12a418a82eb05d20c944f989f70eda1cec33384c1093216fc78a91c3073e3cf42ef80a910b127de34d8efb133127ce2b48f1493db0b2c461897b06ba267432483590c4a187c31186190cf618a47f487950e7627b41c2831505d21a74331856922c527b6158869c93c3189430f862304961724154827105d20e124bdc93f123b145449848e191c224744bd835f13670d6c49f497b91fe0d7447549218d3223e248ec359121f187c4d948e18596187c476892d06c223767e5895091b705e485580268f731ee41a687cc91b30bac77748d78b5e1d2c39783fd1442179a46ac84d1dc9234e12585c30b51159e5fe8ead058e0d742b345378bbe14da468c45f09a21262005c043001500160598004919f18643128492919b01241eb8ef891970f8483e40dd81ba41da463c9bf06322832462c50f124107de0fb8220918724bc4b0835d128104460888f6f0332068467f48c1827204f469548bd82c2274245ac8b50a16144453748b594f6141c53c48aba10205e2454c047047201ba451c74b04811f2e13d86271f6a05e2319c8390f9511fe23f8ca31c36063c6a3447f8c66062c23f483b888610ec4b5482d932225241ae89369027110c2208b168f9739341308cc88f130984665475b907634541308c6880730d2c01c451d8eb6146428e475ba2fa144428589f68e93166c2ca922c8cdf1b4c337473f8a2e144c5cd47398e6e27ac2878a008e6f146477547139ebe2e4237ec5150a1614644f046b1a23a44840bc466f811e16dc3894039849216dc01c463985163da42d44633a1ba35b2315c467105d15361f988a28943191c3ad873b203e1534250866085cb0d445224079a01201e434b82e50e922b222c0c2d302ca0cf2290c43b17610c3e31591ca85cb01e434b86350b7e0b941b3830f21761604290850d0c722fda290c9f5142618cc47f430f85ca0d9c03c86970a420c3c2c0cb0f0a1a270a290c69700f20b941b38a06861f1a5c03c869b05ca0d9c1bc837d0a420c6487a830f1ff6264450481e12316385a187c5bf0c6a3fec5e68a0909920c3a290c5210aa7110c2208b648a4314845f94487849e3b22172c5bf05ca42ec8ed84868a8333040c68e1688f3384402c8478890f0b5c172858106fe16fc85d90e30c6a1a6c34b8fa11c22121c02387d51026212c39c8736890f438c2df863505ae3e8417285810d3608ec2a0879f0f060e7c87a848700f21a5c33985530c4e0b4c013825b067e465c0b48555103a45fa2a9d0e30b7e18d416b8fa105ca160434d823b0a821e7c3c1839f00f21a5c339861f0aa6196419e9197004e05948bf458184aa16fc17290bb21c618d434d82d70d2e19cc19d833f05a6160476487831f420e7c33786fd0e721ac4013473d9332110c4b0473990de110c46a46fda1c616fc31a82d70dfa009c02380550faa204c42589a90e6f0d4418346fd8c6a0b5c87185bf1f4219cc358c07d232e155c149466f8d6e11544d480d50709160636e913f222911e635b88571c220e947c243079cf63a1c1818e5885cb438c31a85bf05ae01e434b9059257a0b945fb906317aa26748f6845b08f20dfc58982a9060d11fe6a3818d18f10c1e16182d70f062a1c1c9835108fe35b46028d630e6e0c1c35844798d2e01e41728bf717aa116c16b91ed133a18d483188dd257a43d427f905921c616fc2c084791625160687186350d3643d42df86730e7111e616182d70f062a1c1c9841f06a211fc6b68c051aba31dc39b873f0d62098437e830705c10b9616b869720b2438c31a85bf0c7219bc22d84c90b021e0c1c984790e7a1e24172893f0ef70c64324866485cb132417245818cde13242c0863921ea01e427f869705ae416431a85bf049e3b2c7e18ec902ae0b0420f853f0ad21dec172893e8ef719243e586f685cb03ec28482e515ed19be871858121ea01e427f86350d3616fc34b8673114e) (ReplayFast.packedGroup 6 0x2e47ff8d1a8d8719cc34e46c19a0606ec6c740b5817602d463346bf8b5a18a478d41a19a9634c40d08ce08d7704cc46046ad8b4e0e42190c1370641020612b8081052d04566b381151a61185605b8d0c8bfb15f48c9806e87a301241e8806e8abb322c1318dae88ab07dc76e82fc870f011c1c34445816e02f4631438790b2009c0f882fc864304ec0978d9a857b04c409f8d3283cb06840d38db8822f04dc36c81e4822b34ec06e8d7882070f3c19040ff81a61152070c38506da1a7206ec0e10229036e09c86c10205013e3398677022e013c61288dd185214042818471091a12241fc8c0318420f1406d8c0b01ba03fc2868509057903fe06e8117009e309461488dd0cee19cc280848d1806036c605848918420f1428183f908e203fc28c8515057b1d9c1c386cb18461c9c02483d51eba19d433984d30d3a178c15e8445018a306207fc6770cea19e4339899116962fe41a78c1c81b7036c06ec49f1eb9036e08b804f184a30a446e86770ce614042448c210a060fe423880dd0a12036a06ec117009e309446e86770cea03745ef84ad184610c45d240dd822e013c6128c2911ba19dc33985010912308428183f908e2145406dc387184612b47ae404f8cee19d43398935026e14b4297861518ae1404281847109120fe4628804f182a05f406f90730d861aec62a86c50162037460684ad12fe142c4c440b18a22141c4c8404f8a5e18542968c570cee19cc280848918a2140c2d1859708520fe423889350cf205d403b819702f2008406d80eb181a238461b85fd009e062c620404f807a04dc01686c3009e03fc62a86bf01620c243568c2d0792157462d48e18cea16742cb867306fe055434e860118820f8c0c588e0926b19dc339852d0a5e185462b923f180d238626e84df093e11c43bac7670d8e013a30ac52f18b117f633a8673045a08c46178c5b0bfa1a7208bcf5d022e185424f88e10cee19cc624905f188a12b461f84310a0614041fc847109120e1c61e41178cea19cc34e86231276188430d9061126a0e0c3ba8381243219d42d2859d0b2e19e4339860112f60ef411f8271022e19dc33c896292f7188c90c86770cea16942cb86790ce609d408b89638a1614544a3cee9174124ee30a8383200a1dd449a86210c3641841c086750c4616742cb867303d212cc03782f7047e24ea3bac6750b3a165c33987751277180434e47758c42186c1f183d70969185630a861b0c4212fc25c83d5126a19dc33a85a50b4616742cb8673070624ec280850311421224214869d0c0215dc81983b5003e1dd230ac61b0c4212fc25c83d5126a127c470838306fa0e0430a8947091e137a4a3cc0f1876313c6188c53007a04cc11681bd060a03148b091d88c2b188430d84b9070612fc1ea89350cea1854339869d09be126c2b8c57105fd24ee33b85a30b2e19cc280850309123f8249ac6210c3605140a984b8921f143478b48e18cee19d433c8673121e142428a8b4b17f223844c8490f8cee19e4487850b15da2c9c1ae837d1895243e33a8679166219cc5db897111c30d3c62048dd8a56309a467cca7030e3712461c63d05da189a114c229046237e2113cdff044e3862452d261129d09fe45083e31f5902c6058809b06120c1405a80c30182106c13f8e5b1cd60a04692427f8162026c20d8309016a030c06088c3114a346c13f8d18918730bc13f8c2c914b02c404d8411083602642e4830901860304142828d1ca104960978305024a443c18f470d9fee009a2c7c6350b7e47447c2455785a62072243c19d031a1c321fbca0d0717110c2208b60855b0fdc34d85bf0cf20d9412a91ff21c60ab4452816d23b60e2a156cfb705a60d9487191ff04aa43d431a869b0b7e19e4243858f0f063e8420685a90bbe155c15691c8890f3edc169862506ca438c8ff90f50c6a1a6c2df82a908ee121c021807d083e10440138f850a6e09a495248a587ee29921c5c6350b7e1e0c7d091eb07163c342d443f7a1ea18d434d85bf09ee42ec44b8365114a3edc8ff83f70f0647241699191073e0ab602b8065055a009c0b491dc87ef095487a84f7112e42ec31a85bf0cf20d9445291ff0bbe1e0c2d4919707ed225e8718367210d210e2858078905b110456e47d38d2e25544c847bd830a061c638419d9ed61ef20cdcd891b82068467e4199833206cc0ce81af19cd06663ee819b033233ba3e7c19f0e871d0c0da88428e8733e40dd8d82800b10dc00246d780322662352c00912c5199e302869b0dae199c49c80191419199e10786d70c0a023416682c10b9e1d0c3d287a10e5e1d2c38787cf120609242d8832d0b7e083487a86670d4a24ba3e7c6050dae00643a187a10e1e1e943a5872f0b9e083c16689130b6246b42df820d0f9e2574352c443215217ac2b482630d4a07fa3e7c6050dae006429c898d0a1225b23a1c6d70c0a023487990b112751cf6285897e8daf1b5c34b893e8daf1b5c34b899c8daf16fc30280090d2e25f485b86ab956e2642352c39307fd199e27c850b126d158e4a786970ac5181616586050ac519961cd80268c0b0b2c487894306de145c476408d811a0b2c30289470c3e144446e46058596023447092750ac72544266c5151285023630f88e11eaa023223cc9310a1e24d2134c3d705fe471a133c84d085101862d68060811b02344bd835d0596)) (q (ReplayFast.packedGroup 6 0x38c26e80591f96187c34886930332226c0288ad303da1f746e181b71c59066619d859b21c60cf4435874480a3300c0288ccd02fe3772028c1811809001607c83b90bc620a408b80a5014e0b5c238829b1c5607dc10c848303ca05541bf84dd07761a5c1bc85031fc6014456981ed000a3de4006cf7f09e5001605a800d000a06640d08137045e068a028c19d01b63de411483c31832121c02841e583ca029a114c6d90bca08a210cc1f70bc6029c3fd921906f21a520fbc0a707b613740aa81e5a432187c7e5419b9dba07dc17d411794c2045c2f18138822f045c1b7814f09ba016414d8c0b114245140538105091e12140cd9009225a42040eb81e502f1066e08b836f029e451424783830bc63e242a3859b1599045e0cb80a70bc6066c34b836f1c6247541dc8e2b022e120c244850303cb18f40f28544822f178c053819b10520b5c23886ed15a6045c046921902aa13741ed869483cb3e24103859909e60e4443841179af238b408b8cd08337054c370838106fa45141ed92190c3e1b3c7c440a7814e123c070814f18161fd48a291a0814f038405385e31dc20a6c8fd8e2b074e19542e08ebd0852439c1d941399c563b8206dcc1b0271029e1b68c0b229238c41dc85e31c561fc414d882901c21a3434b83851f963cbc30e80db0336029c56981ed186a3de41e18ceb03ca06845d282db0ad6248a0f6c8f30a1e23ba053c13109821bb40ce84891ef225ec1e189ed183215046868e35194a390421b8231014d036e7188c0b08e205245338127226600840ce822115a6036c18388c51435066e8ea83b903ae076c840828108f204c40cb84c10dda11fc244850302ce236c0f6897b01760d8c38d87070dce086460c8541181a066c18f42199d2a3a3c6d782191cb125ee2f183f7088611045ae873516c51fc60a9837d0706451434b86e107b6302c05287f10906140c4bd8f390c2925ee27985991f111fc63f88f5483cb25ec0f24c35870a02e47a18281003a02ec11d8307123130ce0be818919291996426866514dd1c3687185810e1930be71f8e93031a335a616c0dd1cd130ae0c28dc6984f216490c4c25a1d2075a611cedd03ee0bda16fcaa305be0b6c7224c21a1c6009a000c309000130760a7820090630f6c8f4472782223632070c0e109a917760d287268b873dc469e817f1901038607085e309121774070829b0b8620c460e86dc9063038424485e3106217762ee8e2b0b1120c607088310b86307620886751be920c62e180e10536026c03d848309e630822e1c0e1091619d460e8655184609ec718836f06f6170c4184c23983a38c4070829b0912178c61185c906f62c9c8fd84289847038460e8e3109061a5c281837b164e13ca610c6970a051ef66a58487831e32920cec487033a1ef493d8d36983b0aa460a4c1b9906333c0c48d769833062c0c68c7c982b09bc76e8816981b0d1c1aa8ada981701b47144c0783a63f8a602c18d1931300e7128ca9030e371a5f8cc8d031234d25d2c99b129a0d2449340c39abe06146e740058186357c68d8cb91ce200146d34b91994a061c6e140e181f20aa42f190f51c5616241ed86e109ba0554070447995a602ec23c4b67a2ca026a59dcd7102fa3762593c5991fcd2b9e2ca92aa8ddb2b9c3768d4e95cf485c0c6818b19011bb63768ca88273389c6a8818f195504c6098813895a7178c41d844112a50ee61ea83b895a3060c6524acd9c6217849604ac7a266076a55bc2930532011c2d3825304ae29ba55ac63b20fd2a8e7238e5f05ba357209ec13d1b4d2a7e8ae8da4953b36a473c830b1ca50f0e6b88e8f1d2a36bc6908cc907860012537c02710920e42533c149228a137403683db201a299631d914293ef14bc354c6a91a7e350c16c8d44860f0c1c4fb8d7105ba393252ac149226510de68684371c710c1e4fb82db05b2355a06dc3071cf635c47268e950462036a510c5ad21822802503ce1705ba37da500c631215927de7258d6705be39ea49dc3e31e751a5631d8e310fe2126c34a845f0b2a38ac29f48279f0a0f8c4134031805a00c40158c7a816b02d449d4139827234ac0998d4293db010401e8dba93c3110454e497b835606946dc40b5818202d249dc0b5018a02f465246c1803e487a2a3ce310c7646842a38e2b0b2a3f3a114c2290d8124d611e832683cb344c6cf81b91c6506660f28d28817702ec7408db50612396a05dc0bb1b560c0c6d140bb860a0c2c72a40b981760662006c0b91a96381c720822f00191fee30c87fa91c308b41128df891bb3d5483847dd833e1f72460c1a919c9209e2be823f24e11f760d28d8a8c2b38c42f08f9683331f740cc8cf90372360a028c0511a9502e630a80b88e4f067c6c24131826e04c2114c1a90451036e16e80da8c2b031430a43cd80fa4562061c0c3078a0f3473740519a8217946a8402f805e0f2402840a78bfe1ad4053400d9c6a00346cc41a7807a069a354c82705b60b746f94229834a33a2113c59b04a6092c0ff41a78076339a0d1c00d034600ec67841a3805a1aa2081c231020504e609c8137025e36420cdc229044d030e73b83c91cd902ee0cc819b034e068c67240b5816a02ec0618cb8816b327405f8e06816702d468180b319391b66221844113a504f673083051cd504c609e81311a590dde1bb81da8d97010c063806e8173) (ReplayFast.packedGroup 6 0xe4c8764b77979e29a45bb4c7f9d0a2ea257ccaf9177d1d8e5b7801915bd10f61ae864d0879159e00c8af0887b0b1c1a784058ace1012045c5ad07ce10f43b18f1d0802022c15144059d721012399c0fb0e6531f61aa834f152121e61aa834f15290cc60af887906610c069228301094131ee08280f498e7118c7eb4371a4c60dc450590e3072e213242fc7130c5f0d9c317478986ce31ca35fc3f507e60e5c013462f82da435c42f42c98ce20b22276c56b0d7d11662598498884b19ac31784591fde1c42207ca7109d9026604f80990f12422420785bb00f6109263cc629219240d263bc4090be531d67c786cc8ea70d9c3a94c739f7a0ab2638c3671ff131b600e8f0305311e6e30f908c8e2f1c5c3cd909e958f2b1c0ec409b94d21b7404d807b0051000605b800081533c0c0544c6b84360a4a633cdd71ada060c66246db89ee1b6a632ccbf1ac6060c6e94c5f82c6127262dc6770b32167c1f791f698b336fc0d88d9298af03f46e081bd1b05315668381b51b7d286e5c184c9172d115611b8455064d243e15e83211a9900b6016802b18ed08465c584c7170506be11e8210806f31dc01b8cac835b06bc6938db7035a377a0d7ca1b19fe06bc67a46d98db2243a360c8150d82309a2bdc57b0af201ba0d9c3d923d101ce03981b321f5314e2cc859f0c0131467d48ef70859312e1ee88a8988b04d409d81411a59310620d804f211130fe573919e82c7166c2d0860081fb06c40db8d948083010401d8d0a81bf037c0b180fc9853093c415494f90ba486210ac385042a0c9a48ac631058a3d223c4c0d3122a468a132c2651c9e1e2473349159f760f02219c43318511b6e36d9136868b253c4948345122924464a58997069a244261bc06b186d20ee569883a86c30d841af892c952f4c7451f8351152d2f4e5e98a0c987b495c4c24c3780c6114a61ac347165d30ce4088a9b069e2b52615cfdf124a265c1a4894a84cb30ac65d82651c9130ae131825f1961307e5a18bc3160e00245f641038282040a60dc25506ca45c2609c51512c90a5e1ec83d30721087e10f829696fb0d5c50c491b869a0d4c48d4b1f963e3a0c5be495b929e256c4cd4c118d6e3bca427c16d109d30361308df29813423c5e18bd5898e130c5ea4c0584a629fa601cedd05252fe674b8e250a623a4a224c4490a5a14bc75044499c8614ac71f44478892111c037441580d6105239cc24d004d17e639f873885e70394959420384060bca097c6b5025d0ad60828107004e0ad47dc45f38be617e25e9cfa317a52fd64f58f3f135d2fc650989d1138600244fa497d92fa26725d2c53b05f51b5e36b8a0c95a3165c217922e92732fc46ce46d792961b5c49c4485890a2632533cd7b1bbe060c669495b9cba267a41dc83b12b514862908b7a92fb299c4be4aa38b821e0a533c951001224fa03fc0cd00fd17e62fc85a8943706cc0dc8d8c93db16d44f64a0587c60f7c30049ed84923d2215dcbf51d462fe215ac2b5057601ba4bdc97b0a1a145c5cf497b940a14244f24913803a4b423ecc2c30fb1243e4eb843b13c910d65a2835d161110c621a84311a1523d626884d322391c6e38d920c918b16b48c1909e918306d468445978b2e168c214489b90d21c823dbc97112da250c00c89308e871edc3a181a51181220e962850090d73ac428148498e4a45ac0ee482989124a0a3fdc09b00f63ac238fc71f182206dc60f47f191ea1f76286851913210eb61d686fd13d51f3e68292108f6f055c3e7473f8a321cfa01ac085006917fe2d68dee825f00ec2ff4101825e04022c1c14b24910af609b82bc85e318741784273a362160a062c24b04e5000e06280028e8b18c48e2473d8b9a4702393c63d11051c7e0cf81ab1825121e604848718511c6e0d281a919e91c1e0cf81a919fd1b9e37e890e8d9f454c8b5469583b6475407580268d23244c4828019120506660cc843507e1199e06a84528bcb184c94045dda20612fa2e1c4af03b516562ca89710a16259a2cac5090a2a264224dc049004e21241c4849a8a8f18ec84845418f6e1f5226dc5950b360a52243c17d182d02c624380b11311121e058873c890b24dc00c89488907120c2428d4f030234f2242c483031630aa241cd751c4a05f46ee447985ea199c90c444584be098c64d44339892060460b41f9a23e0b540fc8270884716047fc810887e3338c636818319fd0f0e7658fbb067d0ee61dc819f034a36321dccdc7036236721d9cc8f0362321a1ccc2b321c90c7e28180290a09045e08b922681831cd44f140b3818202ca16fc2df2416484216fcd05031a062c0d48c5e85b70b6c69d8c331b850b6e16d8c3302fe31f216dcad11a950b662ee921483ef07dc551423190b20bf2114c2d1004d04e609c8e2c843337ac68084331bc907de16f8d5b05b2354a060c0c1088907b60c78c9483cb060c0c28ccc8347172413a41a18b86136a088c72702221c7c7b741999afe335c0c18de8827333440c48d7881c304e40708c73031a357209cce03193a063c6a041178352069467b40e3a37a3c82000c133000103860c4818b196d017e2cd805e814f0a64877805e800b135400280e10536027c04c80a7084619d42f08efc814f178c00280e10536027c1cc809907e23cca002c0f90bc604e408b80a5014e19d42f18829000a1214246814f020a))))) (q (q (q (ReplayFast.packedGroup 6 0x30643de40019cf636bc73280011a41161e2c38d429167015c02a8326915b17dc19348a39a5e0624644485f86a20b961a382e50a1628f20bfc17f199520866508c0d1c0520061a383511001206e154872490330d441a3917510032a5c2208a388ef737646b8818319911d4e0f98aa28cdb35c43368e208e531ca43a9422b84562e440c0818d192908ae6648dd902fe3882017ce03045638746f9802f1c4d1d4e59d8e208e8f0a4c3a3824b245640623a3c293019e44ec7dd8c6c8e6735cc0c48cca8003000472c47298e5206040c58d3a8e53370c0c28d4a8cdb06246644651a4ea0172327d0a5056e1b72304c077067605e2303c4b321f212e2301ccdf02fa33ea2ebc52d0a5638822ead0e30f2115be63e8aae8adb35cc16e8e4e89f312fc7f588a0899f27845504497830635d2206c497081a1262261cd5d196e060c6e644a19c4214ac71142ab8e5239f20bbc5db23ad043e2ed824b055609d202ec4a100b904362848bda818b14245ec408b97b614245cb405d8116017434b871280bb022c34b805d02ee2fb402e817718b901760bb808b0ada01745598aa50a2a01e4546405d81161a5c2b684d502ee022c2618b83172a03145928a1b068e043c748844316b213e4086805c821f30dc225810f09f20172261c56d09aa05dc04584c30ade110427c810d00ba2ef2261c56d09aa05dc04584cf09f20434261805d16662be45e144cf8ada112c26785151811133e0bb84d51d220d1c1a884cf1daa14545a144cf899e28ec0b68de68adf110481b456d88a2022a2a9c2490ce248da29fc08f19a9133e0c381850302208471e44c382da1d4a0bbc50f02ed128634d808a88fb0f6429f4211898e1dea0bbc08b0d2e05dc108845794d21c4a108c08b02ee1a6c38990d109ee1184278851104210ff66438b168423112c5b28bb114be154c0478cd682ef05dc1fe82110e250ff65588aad0c062a42108c08b07fa13e4086821109aa193c22b410da1fa04342378ec288af14445c743fd87fa022a108c4c304210ff61fe851116c90ff634d844b09aa0ff45d88bd1141a2e24595866d068e310c39943fd888614445988bd5068e3a420bbc08b0a2201e2062c2ad011703140458177154a2b0c5308abd158232740308699157d01862b5806082ef022c0bb850f155d05de287808b018a05dc34c8aaa82ef29845548abb1559022e06283fd08fa022c0bb850917b905de1b786991c622f9c5f18beb0ad60dd45828a250dee29a43c388a316e1022e06283fd08fa14241b7808b02ee1a645ec41778d322c047f987950e761bec3cb872f141a0dd459e83550c621dec18c86f72062206c2b48a6903fa2db455a843b0b662454539408b86aa17442208a2101162f6c2b58e3117ad022e1aa85d108822884718808b0ad62c0c1ba83550ba21104510856b167e0b142b688c5045e15a440c87990da61e5437d87970e5e16b4318866b0ca2115c7aa861302ee29a45b7891514d62f3c53a4177858a22cc45b8bbf081e03ec40090a302ae06540f1831704c20a8a045cbe115fe0d542e88441144215bc1ba879d115a05dc462822f10321e5439d87970e961cbc318877b0012133c5dd808b14d22daa23ecb9906de11f434c8b9488fb2e5c1aa90350f2a1cec7188b930ad61bdc57543fd8a1e03141fe847d0a0e2e8a23ec36f06ea1a647188b2f175e2eac5d98671058a14d432285cd0ad618b42ea84a1171a1db4534824116c50ff606286311fe61e5439d860707fa1a645da43fd9fe61e5439187470e7600141fe85d70a0611f21fecff30f2a1c8c3a3836f1c620ff45348b8b04221cd45c343fd86de38c47f987950e461d1c39d863107fa131c3bd873515dd0ff62d685e31fe61e5c3a5872f06aa22145c58b6107ee2ea459689150482296c2b48589156a08141c9839f07fa21c45be46079fe61e5439d863106ea141c5d084c70ef62bb22ebc507170a2e8432384c70c0e138e2b48ee088fb141c2f1844b16b62e8422184c71d410316062847d154a1454562447d818a143c2888ab0818b175c0628b990a2a2fba062c5d710be031428a84e3164903167f9878f17fa0d545a18b9b058a14245ef80c50d3a16ec23e8ea902ae0ccc1238a7e88fb2fb47f987950e761bec39183550c6230245e180fb214611f415281fd0c120e4c30385690a8503167f98b9b16862fb43ca86fb0f2e1cbc5b9843b07ce16cc79f840114f2022434e85bd018a07f440d8319160d175e28885d70a222bda5daca0d098e1dec5784af78a1e18c47f987950e762ed4263877b15ed2456124808f122a10040ab8b7d87ca00a255dc4c70e692a4e316877a951b2a4c0048a8c95330d3c5be42e5871a0b92547cabb00122a3a306cad50c1a2a6256ac351068e0d5452147b195aa1ec41aa8a2684eb17246208274992347940c0818d1921328e65f91ab1c1d327e0eb84b30339327631486311581326e3148f10949f412c81a902f149d2b5656a835115110fa61ab8355143d0b262ef8298856f0adc88a403987d200e41a582c8991f0d2c9694c8b80122bc2515ca4f003228aa5e0cfe517ed2a2e5e4801915f5180e00c8a8a8593180c1644a2597d640fc5e0421f84a6087a306c34706962892305c61d0931181e314866089c73c2c5cb42c98c16181c30682c909c5321e5b0801915b91cce162873299072ed47ed8b8e979f) (q (ReplayFast.packedGroup 6 0x1ccc296802e808303442c7403b808202cc2408e0d01861b7a01bc03700ba00ec757859901d2194408a81c103ce1a74755868b03da440c2f24115806e017401d8eaf0b3203a448a811521b61bb47558b7918b5060e28a8af0822b4a7c2258448807708ec19d803b06f60e0c64f403b830600dc02e833b1d6242d432881e700761a7427b8831229e3e1201dc03700ba0cec758823b03062c9c1be83810c5e167c2d390b50896194434e84f721fe04ec54b83d105320a540e390e7007604520c1c33b0476060c87c819c8307017401b833b216a112c11d818304550cee19d803703ce245427b8497229e20a47c24497867600dc02e89152576070425b868709ee119c25c86590d12474a0fbcda503ee35740928e5e867708ec01b891509ee43f402e92bb092e0cec26288b71fd60dec1bf86870d1213a429792d90cee0a1426785c30d523eac84c4497867600dc48a84f7086304bc250433b806e017448a823b09ee43f495d844b067508ee01b805d0476033c2188c5b1d6110c611d80370ca22ffc89f441798fa30d42b7439987320e1211dc03700ba194434e92bb226208ec1e1c36b03b108ee01b86510d3a017495d836b0c9d04260e281c1021212e20f6c6130c2e12e20a0cccd092e3772084c62508d6182207fceef094100de01b86511899035e1b3838502aa034649a84c2818710c421b40378ca2017401b80d10d3a1a1c07f81ed0212035c0a090bb1822030a0a0c0d12402034402e810901ae050402e80d10ca21a7401b810906f613fc20991d5023e215c7c241ed80ba067425990f903aa231425b410981a219448c5803701a20dac02e838522a6042477384b7025f3fac8a44109870a017408f88ac81ff106c07f86bd082e13fc35b801b02122342068c03700ba0f0c1bd91d50a6e034426984d1055d03460688537006e0f0c1bd81ed21f211fc45b8651025e110416e850b128d07b648a803701a214dc87c88b707860dec1bf868900ba225c0f68789047627dc26741ed8b02475433981ed109a20a408f828503b514de01b80d107860dec64f8537067612cc07288aa8a6f00dc06883c306f6327c8ea805d112e05a4234833b0c0e187c7ca43c381a200dc1e1819d045643e40c1c1830a5e14ac46743c381a224543438689006e14dc77788b7143605544d4433b943622da068c03700ba0cec1bd80d11036163a068c0d1233a0f0a19dc915006e0174156833b0a6e0de40aa858f226242ec7f583268a6f00dc250c36b07090cee1b5805d006e245415683850b1e1c94063807522624504208853709420cea190c52b1c1104d6190890f026a34aa250c725023e0734250458f83b6076409092328adb0d9c8ea81db21021c947e188970c3e2152261d153078645ac127912489430de48a9832703b208f403a9156889f40647808292830b0614711442f8c1a2b5454c43958cb20ed20bfce2302fe376a0fcc8a31b2500de01b865106fa1a74344868703f213fc20f8395038e10ba21ac3070a5615b4155442f88ee44ec00e8782872b0174328837d0d3a1a24343803703f213fc0f488490822107c29b88270677163c25b42e58a2a142c77442dd97a6110416acc83166107e685d91db208500de328869d055a00da0f6c05f08520cec429861f0c4a4182043c659113500de01b81c10ebe194434e868703d2017404380c302820f7c8a841419dce12da097c43517a5030e22f90bb072a113c24c4087806e070c1be9175006e070c328869d06fa0e0c0f481e70526439c04384ff014e312c78a408780ba19441be869d0d0e00dc0e1838305261e44344867308be20143e5403b860e0d441a38443146d00de79b82d509fe0b940e3837d0706079c01b915110520f7c053403780ba0b9432882d509fe071c259869d0d0e1a241be83830702030c2048413010e0a4c873803710be00ec1a581ec8077286450e8a230012285a01bc03118ca319c2618d55045a00dc250875b04ca098401d80b70282324c6638c6f078e3fb201bc22d0ada00dc16e8141017a34e46b78cdf18de0f1c0974087a1ae04843398ec920ce09340fc808708d212c440640c385ca19440e384b306fa0e0c1c0813b22ea0a4c54b90e7018620644f040a7885e029a16ac2e5038e0df486b805d0242194434e86870ce60e0c22f877b234a134424483bf0c4e203c16a833f0d5a1c3216acc6b05a91dee328869d055a07a4328869d21760b94259868700ba117c24c844f038e0df41c1838125b20a4c873813b07a2030e0618307107212821e8c801099d0b96328869d055a079c0f4838106fa1dec87f84ff0ca21a74343838305ca45448a783a285cb017425b8ee702760f4454b82e51002278622089e087a33b24137805f04160f423bdca1f0912194434e86890d0e0df486b805d09a2372440742e58ef60454172877b06a2045250fc6510d3a1a1c50f849100ba117c25c8659096e19442c7869c886b142c21a4a1f80ba117c25c8659261a12da399c7331c4507b60f68a9a9437060c297852b194e063c6a64531807a00ec67644a1944e142c50f41ed8a162a520c1c4a10a6241a2043c1dd0242021c013413b8ef614ac6ed8ccb030635ca09bc1371a8a04ec711413f807e00ec68b4137827e04dc6b94185a522376a08ac77b018604540c281ec93c32ac42858aa6922b194434e48c5819a3b9a45bc66d0f7b) (ReplayFast.packedGroup 6 0x29e328803700e6000403185e3032e03440e180a701af39fc7348d23199a08b492840d180ba000403886ec80e70174031807301fe0d9c084838501a2035c08f856c82130d9c0f381e9038245b47e1824f0c3e189427c810881ff01cc031803700ba1e44919812108d603fc1bc91050cb243ac097407380c601740008073026a0d9c03b838111661b3c06b864f0f163f0a09ac07102ca0d9c22f8077112e0e140e0916d1f86186430f849b097d01ce02e80370002018c0389233024201cc26980ff064e0de411b812e81ff0dac0318037070a07a40e180d280e707b47ec4071896643f486d845f096e07b425c93110925018e79b80ff00c60df41c08001006e178c0cb8115026a12cc0e38a6708420fc4116807321f601c464c41358002018c1c080ff022a0df401b85e300ba127c0cb9011085e39a46d98ccd1d1608b41828133017a31d408d41159cfe37540c38cc2814f30cc28580a681ff018c1be81e9006e03fc0e380d281ff018c1be90d703d2079c01b81dd109244c42de85db025e092c2bd8235088e467a031c00100c6120a069cf531f76127205bc37d00a1029e43c82ba8083328c8fa804080f7119c25b84b90cb21dc2020c5871c1d00be22f84ba800300dc02e869b0002079c0f48135005e140c2828467008217bc2fa82391152312c4208a05217e12dc30984588083017401b869b005e140c2338505026a00041be81e903ce01043af81c30382059c0b5849d02c607d4043811480833ac42d38c53223611341e984b7038e1272017c13500f600041be81e903ce00dc01781c7008217ec62580a680830174000802f038204fa017c0370002079c0f481350b76017401785ef047222a44208a05096d00be0008037026a0e040f3807b030a070c3af81570b76011c1be81df0d36178c02e849f032e010421c84130812111c018822304661d9479a842f01a614c407f86d50eae14cc0178c451f2202f405b8c6881ff06440c980bd054e1bd437986c90d6a1d9c3bc8cec808316ec30080410bb203fa0c2c05d006e1a6c4418135000207a40f38185047222a442084d1096d061602e813f806e1a6c7708882826b01ec000837d03ce00dc34d805d026a17bc2fd85f5026e0a4c14a81c70386169c07f8eb10852140a09bc6590ac21ba42bb880e826b00041be81e7006e1a6c02e8f650526136c0e381c301fe3e244414115a23603fc0f6849881ff20a486f407b80020df40f4803700f6070c7a9916a80f700040f480370d36017403d87fb0a0501ee01b805d0d3601ec07f85f500020df408a81c7025e08e43a34115883e017401b869b00f603fc441845f00020df40f481e7022a04bc02382391152210413c864b11a104be14993130e49045602e80370d3601ec07f800103d2079c87080150af501ee35e841b00f621aa07fc05d006e1a6c6298eb1022a140a069c1f71cc500be1e783c71d1900060008063005d02462eb906880c712cc97f402f80020674069800100ba3ac41fa83f3216a00dc01785f50d36220c22f806301224bfc883848b0242469401390b303e642e2069c001033a00dc017800100ba1a6c28180d3110603641f184d3012e22a41b5931281b31c941e140d3806e00bc2fd800100c60b6c297852b1089018e017800100c63b4c01b85fb01fd018e01b85fb0d361c940ec8367085e0362017c001033a000401b869b00ba034c03180370b7a1a6c017850281a7119c7588a710136034c62940ff8d36194409a80d98bae0612031c001033a000402e8063012342d47bd4063806e1a6c28185bb005f106c4e4400181fe018c09b8037035e17ec34d80910a0a018c017805d0c5e178c217812f0912134c2688f1320b603840cb83851946073c0e8822d01b222a400083c5027d04be01b869b0c5e10bc09741af806e1a6c0488505035e08542448588842b00dc11d81af0d3602442828063005e13a402e84670cee17cc1268245050e085425b428780920e24438424580ba12640f68215823e073c10a423b835e00dc0318c3e835f024401784e9047606ba0c4ccb31ab206246fd423b806e017423386770be60dac129838523aa21c48a98297089906be03180370d3600bc317842f02c60dac2ed8295070a08dc8a4812e827f02d401680e1070a328c0e781d10d7614c47c8412f8bae1cca048c063006e02442fd85bb005e13a4214805d14d20dac91d8c05070a475492c8871025e047c1c484b68123018c0488137a02200da048c0370b7600bc03180db0122104c4e4409180ba00dc34d862f01c210bc53483f902d6059c2338f1306d60e148ea812f0e66301429681af11b621a4875809080c700bc274805d0cee00dc03191b71ef5018e0178a69086200bc8cd816b0c5e00dc34d813f0bde163408781970e4a45ac217806700a6018c8a98399039e0a1c09b413f822a00da09bd0690a560002017c0370d360174280845f005e12cc87c8ef31dde01ac1c2836708e612dc1ca84b8805f0dac01741359866145420b402f805e0e1482d80370d3614047708502812337ec6f98091194104562dd89c8808316ec629842880770af409a402f80ba00dc34d850108be4c3c01b869b0a060fe428084710bc6194402e811f039a073c1c283270a96088c122823d1eca010410a80c3026e1ccc017852d08260bfc01d8e2081871ec47bb850b07d100be0598137027e))) (q (q (ReplayFast.packedGroup 6 0xafe34c86e28173069468440478d4a1a64357829d00aa014c021804500ae016402380b906b21d0c89487df0ffa1a3c31480190f4219f43f186a10b6a3fcc3eb92030fb502e63528043008a02e43ef805500ae014c02c8699225201243fe80190fc60afc2ab86b50686169c01486fc808f1a940218045008e02e42b987f6808f1abc352869900aa014c02480470086011402b805906b21d0c0bf91290fee1ff42b285d90e1218a42b487ef148e3a92352c045008607522a0c19709c2150435246b580aa0124022805909be12da357c69b0d320a7435788e50d6a00045088f768d6b23943ff852911151abe34d86990d7223921b9c64325cd04661b981188ae7012402385730ac90e5e02a805300ae01641b5912882330e5c3a4927e800f1b14372800702311ab635688af00c221d2356c4c70a1e1cd443d46a9808e010c956417b808a010c3f58743002a004c194817b23621a9628988748a83145c3f991b10a1e1fba14ec29d0f9a1a9434b85408d4b1a943d78f3702da1f0414e88430f9910de21d84368d4b0a743e686a900f10a7635287af053a1f54354c5290f751a9614e87d50a161f04317854089db0df486b429d853a1a643e3429d8f92464c3e285cd0cf6011c021836d102e1784149829d0f660a7c12a87b909d913662e884d8845303c411481708d2b192463c46919156075a190c52f06411a2e31e88590c4d0cb6124834d0e2e0cb2342c60520511a062e091c68cdf40047e48f8d06463ad2328d0931f3e2a4a327c5e106da2022325c927000226dc28b8aac8c7306dc0d88dac8c2714345a5460d8192496a305c07d0f9d18267e690410cae03ba2c3c587095e3f8a303c68d0c7d180e8028123059e4862205c40b236e2312300c2d7000117965738b2711a503ae07581c11f990e3e00f838f16cd163e8988df50e490f66348891680ff0f6403f43ad8dce0eb22c6c35d15c510be2068df4868b10bc1a2458781de3d6a080c1010ecd15fe0228f7c8ae31734276456f88ce1534758456d92ae15bc5b8857f0002161c5088b19069e15b45b9836f0ae21a64718868116da2dbc5b587970b5a173439a856b0e9614ac2f3458792ae15bc5b8858d16320d3c5b485870afe142c5b9836f0d3238c45b78b6d16d62b7c81a856b0b9a1cd4163852b203916364ab857f0b134024000458792ae15fc000815702be31c458c457f93aa145c5ac45718ade2dc43148b6e8adf1a5c5b9856d92ae146428589d516d2000450887631631152e46b8750880f39ec6ec8e6501ba36ba0c2c185080d106e1628631069240ec8b4439984a21ce21a2c41b0689058631490ca82b705844a8815b169503f61cc80fc878f0f1c1af88e3139914de8db8f691ea514c6874921889f32a2c59a445988b22502278ca2b146d133e49886a51285131622f926e8987002451a44bb852218e2210c42108fd126e2b38b2a892f16b42bf44938b6a16cc52842a3854625e2245c9171d7624aa240c9bd058626c223dc63d040e1c7222cc92f00322572218caeb172e2e4c31492ce8073057c01c4185869e0d5c520416582ca06144d6416580020592211c01f004a0fcc3be4421837a07e211cc23908fd10261ab8408883f16d42d989068837246c48283491201030e87180c288130d3c4d2440796a60d2c542416995c2006458d406386ce31c40b48062860318a478887950e7619ac2e6856b0602153a0adc15b11790fa61c391ba854724cc00c8944854302bc3a1423d9a1e06a40d28cf2826f06a409b409d819602ba032c09f23e2019404e400f8596003c90c823d06f20a8477f90e30b3607fa117c22f05450f8e0de81ab1b310f4662c819f034a361a07ec0fd18ae06946c443cf9c624c145f24239835606fc11c40a99f321e7c1c2409da262027404f8293003a02a211cc2391a0d0f1e4e6835d13810e660d58c56872b0e540db81ab037e33e21cac395118237021cac19f035233f20bec9b312a1037e0be80de85e70d2c179412b8256200a19dc6190ea503f60cf80fc84ff01ac13f421f8bbe087a0d9c40703650c9e34a81d886130d9c21142f38e6219ba13fc06d04fd002e0aa800a85b70f8c88542bd838e4012143c34d0d0909e6288851510e9093607587c2848b0bbc1c2423b93ce07dc4de423999ba063c631423786960d5c4e7423580de158411042158bb63e5a080c6c702010186314806083ef271c00c89ea83eb18f43cd41f38b4216942cd82f283db123426a41cf88f63bc20d7c3c50d5d06161a889b8830332448f1417f82fe19243268a1282ff270432189c282cb0d541ab89a0827f01ac0368326826f180c6834135918e26d208fcb1f1701042607287c281ff05fc467818d0302325a068c6130c15030e3868169004d029e22f8721114212e2039cbc11695017602e8a9d1b5a0c2472b405b874e016a038c5150a162e8201bc5d9026e3ff2000c001056200da031cc2102f1017654e830506063682000c0370d36000402e80631d5e4a5407480370bc6065c038807301a2029c0e18b27085e035a053c00100e2017401b806301d21bb4039d29f096643f477990db082a12dc0f685711f5d01c602e800100c603a47578c5b253e44fc23384f106d60ada031c063000200dc2f1865100ba065c038807301a2029c07f81c31852030c06b40ff80020174031807100e61bb2068c3810dd9) (ReplayFast.packedGroup 6 0x1ada2e9cdad0376347a1dac3b5036a06c467743b599fa06ec6c4427187024862104c45f097212fc26883b4810f021c12585c9034609c404b820900a903e607c86410c7d12563e8849481f321942f180f90a1e174a327ce310a2e0dbc11446418d2e184607c85bf0a2a01e44be90b70b29176661c899c81f317643db80f912de17c680482ac8bb303e434b896e81f325b42f8873d12d2176407c89708bb31a342ca85190bb208a22fec6750c7a09cc0e086088be30fe456945d98c5e1eda2bfcc3d131215fc34c89828aff17644c28c3d131215fc2bd89648aff261c2d6836f12ca1104284897f1c6215fc4c0856d100e29a44b9446f88de009a2ecc6970bb1030e2c080c28bb330f44c445d38af6260c22089850aff0dbc34b8e31130e1cf44c0457b8a2e08a21cdc39b073115ce2848a5e8acb11941698626899701e4265850b0ac915be000898a8acb14548f3800112cd132e34b83ac8837106c34b88651682143c597441b8d32132c2b2844310ca0db459f873d083515962658865167913e643e8b448997132c2878b2c89971a641b686470b66131c2878161165615ac20dce310f390eae13d87c286b71d2c39785af080217ac044829f20350c4657d84f9179a15945e5841b06222cd434c8bc909962f1c2d683ab13de0d6c8dc8a630c9e17241b68bc726162e122b2c69709f22f3220dc31108361a5c28043aba4ea0eaa27cc4f906230c442b7856513dd0c461889015179915be2c4897486230c444ba43ab94c22f1434b85d30d322f2c3148bb9178e0eac5c245658a262ee220dc4f917990c462c4851913dd0c3e46f898c843b17642bb821d1ff90a9607d82a485c30d94154847720e21792114c8ef0452145447f42298d2e23f434c88f911f616b43148f0f05c21a5c47e87950e063cbc476834d0452239a170cfcb05c2239c34b88fd0cae195447d88f311ee18a47c587950e763a942b5892085c30c447e288e90d2e23f4318869911f223ec4758a010c920b0c18c87950df61cec17086f7061e07f42b48ab511e10c4634b88fd11da1a6447c88fb0b5a18a433f87950e0608a647d869911f21a5c47e8817042623ac11492bf11d108a60048649058e16b418c865108360c442638774801f003c1144557801e1a2a2a7c00f0add0e6600783988847003c21140c3801e030a2a6c00f129d018e0078062846b003c11a4541801e203a29fc00f0af5149600786c089db003c42742b5801e0ad2223c00f088d109e0078426897b003c6134231801e08c2234c00f14dd114e0078664886f003c46a4431801e236a212c00f24b10fde00786108783003c41e43bd801e15321d0c00f11390e5e00788928687003c446432d801e0e82190c00f110d0ace0078726855f003c43b429d801e21ca13cc00f10e1099e00784bc8483003c4304219801e21720f7c00f10b1075600783bc82f7003c42b4173801e207a08cc00f08d102ee00782ae810f003c159406f801e214a02cc00f1099015e007877c804f003c0134055801e01ba029cc4107821122024c52f1ce5011e296906a808b003c248810504cd010e31e86750cae18ac8148500802f1a5c530836f0bc600047aa900924ea187c30e8641000a005c5778b9317521e7426380090a0e2e1c5ce8a690cde112c5ae806514ae110c29f4017a012005c57a8bb317322cbc02192bf14b9010e0048b8d0ad6010c3b4824116c629a4832404384920d2c2d8867117fa45ec283875507ca4adc5d140178a6a402431e85e30b5a005c5798b97165a0b1c1a79095084a1e5c3c78b8b17fa141c5d08a6907ee2d843378a5b04923d1c43340178b5a18a42a787351e1e084c2638795102e10c45928aeb14a60b1c19640158642381a007c00f0d2e010a007c015001e005c02288bb0a1e222a022d193001e1ab445c800f23261ab428788848087003c13c88bf0a1e224200bc0470d39005600780471162143c4404013888202ea007c00f03de05cc023829d00aa014c02480150026010c022805700b2005c8c991b10bfa021c0bc81d50ff21ff43fb87f30fc615ac0af821902f5021e08c801782e60154029805700b2005c3fe9129010e1f8c1b28173002e1ff402a805700a6016489480870fc6012400a881d1f29021e0b986b2802f011c34e800f002a004c021804523aa0d9c00b817903a9005e22886b4801f011c007801723621a7200bc00f053a015402981eb000218f4023805700b2005c0e286b11dfe17c434e401780aa014c27681ea801f15fc02a805303d6011c00a8013002e011402b805909be1144043857d09da015414e805303d6000400a805700b20714358917720f620a400742bfa182445a0f7c04700a601642294173809201140f784b7032e0154029804303d61d0c7b68541032e05ca0f7c19700aa010c022805903de1d0c7b684dd2362065c35341ef80a601540f5417383de224429288be808f011c1be86a8808f004c00a8047057e05cc029805500ae0d0a15fc397057e011c28a87eb110a20dc0b6865c872f146415fc699053a015402b805300b20e5c89481e1057e21bc02480431122113421b4397a3aa1a640cb8396868701642ab42bf808e0154029805700b20afc1a185578d620d9c8ea43438d320fbc15f889106861a6475788bf053a1abc023816d10c60d3c8ea8f4106b2229c329884a868713d435a850f117d)) (q (ReplayFast.packedGroup 6 0x1a741c0838303ce07a485086591dba07c4056812f20223c9426d8253039212dc08a841d229e3fac0ff41c99dba136c097901103ba3fe481982ff13920f4c44c91131106122c0e486ac843701d42ca41f18b4e3c920e3c69d07020df41c181c71d624b142a6854f0b4e04148508f2503e2087a0e3c69d038e15041c181c306fa15820e3c06d0702119c0e38a6902d6070c1be86770706086c1de84b9097e155c27584fd0762300c17a421b8702070c1be8383039f428432c8c02839306bc02e41c7a35e3fac17c9218838308cc11a4121860a04cc0e7411988be3af4770855b0a6101b60e381c907060a4c0e481c703820e0c0f381e921de01b402a8847043608cc08c812124ea087c2ca80010c7a1d82164c57314f5087e35f8eb0823307240e38477038247fc0f390e903ea180408c86990d2e137433383450869046600085f480db07240e38383038247fc0f3806d0c2a0e0410f80010bea01b430a81191f2e4bb42ca41198592169408c421f80da18540fa85610d3a19cc6118119a1de177c10f8659075e020413f811909691586036856104291ade211802907ea009a038c07116991ab64b18fc7161d14c61198edd0a8209fc98041f583ea14c2242c50b090917d62bf85111e9512c6297852b1a99123e2f785f50b51083610683a500a90a9e192832300a902f605e82a684b70e7c0ff418b8d5a062c0c7920684b3169c12d825908d11076082848f08d1049e013812709621072101c2030dad1ad606791f686c303e44b0417d86c205f2008c80b0022155a300c0010d3d0a6690c881501e216e433e406980d201ac2fd857d1c621a72147c5e3186d040608086010ee9020612b8081051e0a62121c24316c90ed61da81bd037e06dc67246b399fe06ec6c646b1a0e20a4a357c24b21790b9e07d82e6889f4bec067824f089e4494357444f849e113c357c37d067d113e97d914d06fa113a356d2090352069466d40d581aa493a354d26b1c451a9e2dd842889fb448c24681ed1d6213f2039c07306211a9624681ed258a48fa348c69907591a2e58e8b2d1d9a2902342c3970d21011e02391a71c5d02ee05d8384818b03145cf85071729031628780c4810f021c62745b58d1637b227dc6a7067729a419d84e38fa6263a19dc955132219d44c6890d0c52138c4bf845f0cae13ec3c78bfd0b6a0cec22f880b20522524160808d214d16d61a683531292202c34f44fb9d763e2c34f834d0d09138e27d898b131a18a448685b112ce138c85786a889f71a642ca448b89ea1a9424589910d3213d4245890d09f6263c4c6862920161e5c3a585b51316259c271c4e31bdd1aa62718ea489171aa480486a50d5a1a7c27d848b133a1e5439d8ee10ad21bdc49f46ad8a12141c4b2845f067718ec1d38ebd067620ba354c4f50b2a1aa4283857e8d53143493a82288d4f142448446a589ea2922202c35d058e1934202469f923e1a7c28a892a8d3f1a5c34c89290c96249448f851700c208a453089228d1f257c07c8996881711b41c8438f871e102a06ec0dd122119f641f92b287e301d41f843a58c760e920b2c00102c918e6316869e8c1319d43044565975a132a277c55b1ec111ae33c856488670734464415582aa20a20fac62303e909fe033827e856b16f415a419980ea06621fbc05907ed107608c8390881724b449e834d12050f7e4968919069224f21d2c3a50a7e4aa21c7c38f069e28ca1c7ca2906ae2b6a0d7c1af030a006428a8b2f06ae28e2184c5150f6d0b4e184816d09950916075824481333eec04c42bd8c321f82122c33d05a63f3211bc63d0cee42142a6420381f211620e9c08f1925072e11b89ac835f3d8c522834f151104a631c8dd7037a361a08dc1bd037e33b206ec0dd069e0d2c54040dd947e0d5c5a740bf824604a423580ed105d021e60b80dd186101d60e580bf023600040e98245057a1c9489885c9065a075c0f3841d00ea031c0d780870e26080c08c8141096e453c1ef838993921a72196ce31102e3b7422e42bd89de44c2122c7252262172488c84830552091422e42038e4a44c42e48075018e102c15e82030cb20bfc154824b08ba47bc960420383de155c814820302310af61c4838e83a7072c00080bf0e4a046c76591310b92031c33a8677182e313c2198c490656071c0f381d304472d2c0f2c5091661074e33b86210c36169459c84bf097222841c18a4a839741c405f40dd981e037461d41af9f720a048dd414180da1344196411b817e41c40e581d325fd04562f484b6817f014434781150282072c15e8ddf1b1a02fc182867c817f1a9434780010282052c0648115057a072c33e8d8d007a0b5c64c802b0266046c25384a51bc637b40f288a109ae37a41118de1017e06ba08dcd8d1bbe065c08d46a58d1e00040a08115057a36340e58ddf032e127c33e830502370b5c099811b0d9a1c2c778910d1ba20a046e5468f82821834028467d870237520f2c3d3118a314444c411580a20df4028838102821a3c02882bd05ae0e0c08a81e50cfa061c6168e8a8d1f01440a080010c191a2e66c81871d2d079664681871b650506345814103ca061c640468b9a7a326407b8089031e050233ecc8d197a326466980dd198519c64d880fb13b919be02c92548ccb055426e465d8cea1b0a245c48b133d194e25790288bef178c2fb46418bc6) (ReplayFast.packedGroup 6 0x1a1c34480ad0886046412e83f90ce604e407d84ff006e410c04f90a524ba019c39484910bbe471a01bc12f015a110c08c808f0d2e01e46648caf06960d445a58a9b0a0e14345a189d106d600dc1c282ef116d03ee3438689025e02b42218119011e16dc12e869707f201e403284f702ee3324657834b166e03ec264880719aa1e7426a853d0cb20bb413f9151116d04e634480ad08860464047825d0d2e0fe403c8065053e0e0c1bf91f1116e08ac6608cc922460d2c66a84c90cbe2cdc85b8138825f02b42218119011e097434b83f900f201940978159038213dc0bb81c7199232e41a58383166e22dc11584c9183a33520e3c0ad07f2112a0e0c1c10896335a0e0d1a323e239d20acc12f03fa02b4221811904be05620bbd043214a468c341872882b302b408c808f04ba1a5c1fc80790b8a42dc0ac8bf103c205dc82191a31c4105de31988951941056612e81c0825f07f405684430232023c2db825d0d2e0fe403c867313e604e412f85bf24e60e4c1ff87310ee6179c2e5925d027a00041e5812f09fd04f60ad8175192504e6221808f0b6e17b43b5872b0dd649342008b4b0b224bba097c0ad00f219cc2df90f51c6e0e4c24883ff05c60bd439883810ee606742f385cb2571046608c92bf0d2e01e40328a45025e130c536412f8d2e114453d86970ae50466056813908861a5c03c8065000204644d7812f0a1a114453d411980021a5c03c811917e2019403c80ad0d2e171c08c80fb151e02b40f085c708861a5c032813d0a66145c2648b8e827b0d1c16287510e9a1c3c807858b0b220d6a07dd0570002110c59b8a9b13a2132407d81e10a6618d43bf874e8233171c0008697015a01e485b815b02ea046430989d08233000422183f90232282456481e1068e36fc44a8dd88233000422183f90a1a26ec1a3811882731a5c541869700f2171c5e990b7157104be0008a4514da289c4d7838d099203ec0f08159032214cc368874c822b13dc5e940ad8d2e01e408a9231022a16fc85b80ac8233112c6ec4115a176045403c8b21023245e45a5411980f2079208ad179022a01e428482d4822b2f0418840658d2e176434b807100ca05dc09e8119025e192c34d8a0d0d2e04544ec8139135627040bf8f190f421c3c96a8ace827305fc78c87a50e9648a4854411582ee4c641b5812f0c96284403281770d36283409e85cf022a110c09c8ad90c9a3c643d2872f0d1504e634d8a0d027a173c0bb812f0c96284408a844300ca071c51890b10f4a1d2c189829f03923a7427b851114ea3dec0398139045648141c241c982ee1ea20e3c08f069633148d18e86822b2c745718c8f09e1019608a812f0c9604f40bb81c91422071c1ac8115025e192c34d8a0d027a05dc0e48a1125b201943398443039e1144039844b185e22dc11586892212481427481db050a0e120e7c511167e0d7458141c9a0120f1a08ac13d0a1604f45948114838f163458e4177825e192c29c84cb12c604f634b812f0c9604f429c8b4c827b1a5c03c8b550232284c097864b0d3628345bf8443027a055c0af8bf70db605dc543834b011e07061b580650dfd05de2119220827b04f434b8b7f00f22d5408c8a1306d64b6454380650696074a09ec69b141a1a5c5bf844300f22d5409e835925b24294543834b011e1bfa09ec69716fe01e45aa811914260dac96c90a5150e0d2c94641198d2e0462097c2d700021a5c08c8c471425046628c8aca822b132c5a340a792b203e44c54073a4ea00dc000838106fa01b40f381e900e6029c34e83710b761edc08a83450a2a24fc4be811900b90456989845d040a0702053c37d006e000493a8073014e45e485d87b712fa0a8c284830e80e749d401b860100020e041be806d070601cc04387b70d3605dc4ad834507b2107c75d87970f2a1cbc37d851512c2267449f8a9f0c72098476740a784ce132a039c00104ce165201bd27503ce077c01b869b014e071c0398539039204540978bfb027a14541fe413d8c7a16bc221851515d22b5c40381cf18fd04be0e48b1324620b7416a8afd07ce1744264854b0a65045601b869b014e071c0e480730a72112c16b838106fa127c036838303ce07a40cb81f1088204f428a811512fa48c442481ff025e2914047855d19a20484660412f801204bc53641ff83fe2d5208ac03700e614e408a41ff933a065c5438849025f0d2c047812e83e31a6c0e381c90a72112c3db82d507fa110c0f88b2d06ba3a7474386890696476c52d41f1888616bc31e80191646201c3ce81cf8b7e0acc8a792f0839328345e98515093501ce0538037038e258c16a850900e5071e50884ca814f00dc22884cb006e029c85d811586fa4b62053c0372176029c22881e9013e045405682c905ae0e041be849f00da0e0c0cb808f025e0d2c111412f998a322465f8121196d045601b845112c502b65b2850916e9029e01b90bb0d360e040f3847905a6021e36b820306c100de1c0806d03ce00dc04391af2432187c31285dd0971021e1be803703860e041c181cf038e00dc22f880b08e601b40f381e9014e1a7410e8208806f071c34e838106fa01b41c181e703d2021c17a92190c3e189425f8531006e07c40e4408786fa01b40ee81c7015a021c22f8105097241ec10d40878c7a0b5c1c0837d070614040439084815b0df403681dd038e)))) (q (q (q (ReplayFast.packedGroup 6 0x205a1efc62d0b5a0f7c7d8924487bf0b5c16dc31907bd0b4e16982290a520afa169c2db0ac60d9c20282d304ce138c28f82be880b148c15f42db80320b6a1a3c08b0a1e005a19fc50f01150b9631e858681172614024c409068e01242048375011501262048b3f05ca0dac1a78001160610147aa8e31172e012430e8be1067e1e5c3c7874b17fa1a6450685ad0bfe15a48008a7504924b6c2a9440585ca10145f6440993fa145c5cb434785ca2fb42c48b3f069e1014581433f85ca0d3c388904d205e2efc53a8ebf0ad90bc634c80c19c623f3c03280c1068e143c17f406580ca2832060c0c113f227ec03089de8183131c28780c113c906360c68a0c84b7141c5844205811e08120f6cf730cc9073e28982288377189c8768fab0a89052e1678c7a816302c45908515162d02c605889c50a2e2c5a058d2750ada143c58b40638536018a040c259067d018e03180b1000a1a6404089828163459c03182f10706052c0f69145010e314c27580b0806f448c01b40818a1e25aa031c38306fa493c26a848d039e135c000806309aa0bc424684eb07e644d4082859f156d018e26a848d00c6070c03a4063a2ce01b40ee8001020a052c17885d501020e04405844f1dfe018c850859b1816451412d4081800201b40ee810502f2013c87780810e2502e60dd80b88487145c28c8242839710240e543d787ae1562207c41b1635100615690cd03e10ffe33b846f0aad0fa600e802107d100de01b86a480d300dc0344389806e0e220b2c03702c90ff601b921287f300dc24a438f806e0e3a1efc03707bd0fae01b868e835f00dc0d741cb806e072a021c03700850c7e01b831e87cf00dc4ad4185806e06121a2c03706890f7601b8b56823f00dc08f42bb806e0aea1e5c03711490f1e01b8416876700dc44143b1806e28921d7c0370f610eae01b840e873300dc61540dd806e03721c8c03710650e3601b8a7086e300dc4084361806e4b121aec03711110d6e01b8b0c86a300dc5824347806e27fa189c037165d0c3e01b8b9885ff00dc4f442f9806e266a179c03715090b9601b8bea85bb00dc5a042db806e24f2169c037130d0b2601b8992857f00dc4b742ad806e1402151c037169109fe01b8bdc84f700dc50a426b806e267a12fc03715e9097601b8b14847b00dc507423b806e2f9a11ac037175d08ae01b8bb6844700dc600421f806e2a2210ec0371745086e01b8504841300dc5b14205806e2b92101c03714ed07fe01b8a42833f00dc5c640398766067c01c41f789060eac37641b99b5e3a1c0dc8d2081db19dc13d860b02e1032e0fb80fd032e03b40658143025507de0fb81ab036e36fa0fbce1b033e375a076c71f072a065c83880371e6e0d1415485e481970e540cb907101fa40140ce80cb1e8647fc00d817d02463d6c0359239008d032e1ca819720e203f4802819d0e3e0e147cd801b01da02bc19e80cb019a05f431e8587008d02a61f080a883e300dc28141e5806e18fa081cceb020608f20e9c9bb06a626ba0e7cf3900e9044603a81108393072451a85151459072651681c9032e143c51741c9945a145c4d1410d92a603e44b54049821a2e842838b96802b005429680488103178404040e781ce447c313410d8a1e04320e3c4e507790706665852d194106c65cb8b83164a0024575418d82be26fa0bbc6a91c1d015e010801b04f6015a0afc9cb001227c20accb4500120c4209ec67b0c7d04e61aa822880cb01945098fcb0cae27f428789e680cb0194303412f8706113a08ccc8b165500360648f39001904560de893881f705ac2ab40df8c7a48f204fc5ad057d02660d881b519e9021e01b869c80cf16ec03383d70bde0f74247839108520e6404c4079806e140c2458500806f021c01b800100f100de01b85f10d1a027c28a823a813f146401b4087a012021c2288079010e037c03280370d3614e404f887d0a2a03ec3ce856b0fda1e1c3a590a907f903ee01b8515010e14e41fe8065006e021c29c80790d36037c43e85110a2a2b5c28c863d0d1a110c22581f7164a0acc2df90f525e201cc29e8b7905b622dc36e821881bf019401b869b0a72027c26484e10032146428a80fb15ba00dc2e780650032190c2d78443100e43d406f8f1906b20454396874f0eda14cc854831303be15a414f8f151f0a40041c2839302ee0bbc0aa83ff031a1cca08ac5bf00ca00dc31e86430e7619a43c28edb062a03dc2b492190c3e44e457740df8b7e110c01b85cf00ca18f416b86430f4a1e8c3d087a70e5e235c3c687850e1e1a8c2c883eb0c1e11d429980df066606341ff40fb80ca159c01b409f8a2a3a7a043c06505ca00da03cc079006e027c22c80870559027e04f825506ca1592056c4fb1215027e01b90bb05460194285917911bd021e01b9009010e14e42424087806e1a3434d808680f31a6c01b868d0c224bd201bc0370d2e1a6c4cc8697006e18440564039834a321201bc69b015a1a5c03c8673023216dc047803716a20d2c124809f0d1203ec08a8bf3027a0bcc0af803900021bc464985cb04d64ae40fe80e505c5045601b809f00f21a5c08a40fb80f21a5c5a880ad04ba0fe4339925d0b9600e408a8bf2813f046403c8697006e2d441a5825d015a0fe404f91a30a423a4a04fc11900f21a5c01b8b51069602b40478ccc806f43d405683f90896) (ReplayFast.packedGroup 6 0x170432c90cf118629a4167854700b60c8402c807911ea3f840498087033a29840ba40e381c608f428b823481c7038c93a82230a2a08d2071c2350a1e08ea069c87d12f5033e0698e1b037e341a053c4b11afa14b46a5406580ca49d405340c785ee09942968181088a2082053c06503b23c7c053817711ba187c06381d71c620ad490c82fd028e0dfc22a8acd102e3eea053cc2500cb1a6406582f11e3e0194065859f031a00a44bd406581961a3413b80cf014e0c5406580af1c62019434682770b5a1e5c3a58def0f2a1cec31480330ad627e45f285091405033e34680cb04ee16b41c2829f015e13643b586a1014f06543468f1104ed007e1bd80d701c60dd48718581003e07c403c85e1086d007e1bd80e30b02030c87182b1014e016400f80cf0c4a3e5200fc37b01c6438c2c080a70186007c15740a781c6035c1ba82b1014e0432071c0d724ea02b2053c509014d035e158808681a706ac95840cf852e43da04cc073015901467628fdd0132051442d81eb03aa03241be8051221209441148199015d02661be805101320b4c7a281ad0a1a219403a851312fd0266028809901c603a43f8409980a201d41c083832352021c2f18099019e034a04cc075013216d406b863720a20cf423b81ca81c702b41d0851c80a30e341d9805081030df409440518c3a3f2c2fc4049a0e20f440ce90050c1a0124028808101fa038c07f81651ff2072a071c0fd23fe0aa40e5408186f6012402880ff026202040714131868a0da401f40ffa0e22c9c5738df5063d038e024860d20e2014480280e303e20c7c59384e5077a072c34982430071038e306907100a2012401b80ff200a038c0e581e10072061c2958dc3083212ea071d071164e2b9c6fa4081a0e20a7416582ad03e20d04248859b0976017a028c60d00a23e0c03e80e502e20e147fa8eee80d332942958ca680a301f40728171066e3eda024c60d20e20144071807d01ca003c7db8170805b41c43768087009200b427483ac809341c4376807d010e0ac40248b2709d2149401f4049a0e2021c0248815185200fa024c07d244612f48db803f875e14640b2402d85620e140e89071005a038403e828d06ca0a2c0c48f67091e17cc01f813101b6000c33640418d3205bc838814900821ccc0488081118a387c1b684a3070a01a4024414980fa03943df40118a4a45bc008408182f6010429687328083010434c814909aa02040fc417ba2460f34048416f8d32073400081d11c620e14140829f05523d5402e861f039248642749123050a024420c844a829300141b6847f060a26fa040c063077e40b4244848d180e0524392819d015a01e40b7808082ef06740564149a05a301c76581491fc607d415a406982ee01a40bd42278886110410441c98392089c12d827b06a2097c28d835a84f716c43148f8b0ae21e5c8fe8aee84b7096c580422796161424579421788ce19dc2a485c30292137c7b980fa80c70e04031819b015a20541c181530dc2135460580a5224e45141b383d507b61a7c061858121c6007c2318f7314ca114c629883b060d066e052819b0dc213540f48153074a021a0cdc0a50002018c1c1838102a60dbc2f086e1181645141ed8fa503360a5411382f4840b08140e4418186f2382c177863d029a06048918201092200542a282170bf638c404341819c0638140c08dbd1ff20cac164427785a609ea130c5a725c908be1a689ec83c7143c05741958c520192057c195015e178c17c82ff03c608bc4f38a6913a61b6439e90c513c508be17f813d015d078e16983ac832b0bfc4ee80af05a627ac28889df0b9e29f43cc86d30f2a1bec39187970e9616b43f487e5137a0afc4d88481075a0d84114815706aa19c43ec90a3032206540f183170a5e14b424b85eb054a0f24130822e815f02bc34889e4815f0c4413b89dd08be279c4f282f905fe0b6c4d882291fe60d54534879513a61bec39d85b3137a120418c863915261d140fe852d0a560d9460d83a1001a01f405783cd22a6281a16dc2f9065237f213bc2f9065237f44f384c904ee26c454989bc84ef0bfc16d82f90f021a848108277027226c2188c9e50d321cdc4f542db85b60bfa17cc9c705fe26f416989eb087a08a216dc62913cd0b4e1b685e105e109de17f900b04ee269a15fc22905fe26f421e8dfc846f05140fa41c7846e44ac0e38028856b0004056c0ad0afd09461288cff036e349a128c1bf036a377a04cc0990d6508c63838dc7036a3442107d0011f92083c84e8579073e094415a8230839f0b4c17c40ad839e02b4288899c839f02b41648f4b00322472056c1cf0d320afc287896b06de16b44b686290c8e131c056867f0f2a1cec330856b1c6225a215fc50f057d0b264a689430af613344a88699099a25442b1894b14c20186030879c815b0b2434f863d06e202b43028943129218ac1e540ad85b60d3405682db06e20cec93e83108797143c2bf433b85b60dc419d82c91d7e1a7a1b8c509099e0b2434f925f069a0b6c75f84fa815b072400480ac8623237c18842db81f20b6c058834d120e178c086862905921a7c78887970e9648a42ff42db8bc60faa164c2c90692250c164834905b61e741e5851506e10f2e327894285930b241e5836d06e10b2616d82c91c620f9a16dc2d705b60b5c1ef82d306e20d14316842b0426)) (q (ReplayFast.packedGroup 6 0xd24286898d0272264209ec3e70133026406040a38132030404c869f003e022409e8519046a2674318867705920b14044817d127e028c0ae864906321c043c08917061a198c09a82130ad20fd41309159033104f606083e682730d7c1b94099815a026409c886504d504e600f80f98a32022204cc69f003e02241648519013204641a485ad0c6202b416280f902ae05f47d340f981d20d8407c84f512c1046643280ac813302b400f80890a3214344328990803f0464000801f01310466000860105920d24056927507cd026600080ad24ea00041f380010f6e145449f8119000218043db851501320dac1c2899d059204fc8a9897d013629a4357844d0926175c328411980021652078c43b087e21b47c840af803207fa044c2d30496270c05789bb04a202240e989af1d761e5437d80f1015e092c04489c304520464128824b137626bc75d87950df609441258ebd13ea4b7c509411984520944057824b137602244d78ebb0f2e1cbc1d440898496270c05789bb02320b0c1288631049608a47f987970e5e04e44e882a908ba09bc8cc85ab01c6172404490712032276c1ac84430e2a405a09cc1e502c90466057824b13860eb40fe89bb0586094431881191e1e1e5437d824b138602bc4dd8251142604e431c411984a216cc4ed8a6904520b9c4fa40f183fa18e450940af84960b4c057900913a102be128824b05a604f4509862906522fc40bf89c3058e08d4114834f206a1e3c3a08bfd04b202bc504815b06620ccc1178359048e26bc08c91db20e2068a057c2510452092c509834f206a1e3c5fe87970e5e18a4194867701e20e241118157015d088e128832f045e0d6411189ae81e3039c12882290496284c81a87950e761e5c39786290ad231e433184c1062a02bc33e80f1020a2e9482e40af84a2092c75489db015e16cc5fa8ecf0112051a12cc2511426270c314832917e20b1c2cc80e3135e08bc0ab802902b504f6169813d04a309dc125c515015d083e26d86b12035021e2f18086805f083c017424998be00ba054c5e30151019e033802e8487123c017423f8d4e00ba106c20d005d08f614c802e842b0854017423b9e4a00ba11ac2b1005d088e29b802e842311ec01741f598ee00ba087c10f005d078e951802e83ab178c46241cb8bc6199a0e4c9c9005d06f629f802e8333314c017416382c600ba0cacc05005d063653f802e830f10b40174183893a00ba0c0c5f3005d05ee415802e82ef1c740174173888e00ba0b7ca05005d05a62f191c282cb0ae4017415f941600ba0acc3c1005d052e8b1802e828f404401741419e6a00ba09ad1b7005d04c63b2802e82333d4c017410d8aee00ba080c575005d03fe2fd802e81eb17bc01740e78bb600ba071c5bd005d03762dd802e818b16e401740c18d3200ba043cf2f010d02e633c82e0812706f405c40578cee015a037c465029501ae0cb810080670fcc205402f805e021c93a8032805f00bc270897a806700bc27080c4805f03fc0738a69005e046406080ad01c6043450686291e1e1e3c5fe80ff00de1eac43e402f805e0304049402f821a030408c802f00d61e5c39780330ada03d45ca836f1d9e0224069c2a904962b341374033810e038c506862900d61e5439d8033062a01bc108802f0c023d541b682a904962b34850406b8232038c0868a0d0c5203047f4867f01a602c2017c08701c604640738a0d0c5203041b78e31015a0374000802f0c7a1e5c3ca872f0eba1cec207806b02622e5479f8a728263038c20180e7141a18a4017878f17fa1e5439d87970dde03fc0378ea50066143c18e887f14b2092490e8f470006219a035c06f058e038c07f8a0d0c520304035856d16be29345bb8033050e0c0c2a841198f5a03fa086c0ff0f5a043407185b30232275c3b785ab141a05a45bd836f23b5046607185b3021a0304289856c821b039c53480ff81822f642878b9e81eb2834060806f167a00645f440e780d603045de850f1711034e1a780ac81832194043406f80de26fc93a8183162100be071867f005e1dba049c1e313f501be0378b0080d7024c03580c1160101ae0698093010e01ac5068471001221f45ec8159104615ba069c06b010e0dbc7188a0d0992038c335845b0a122e9c29a864501a62aac57887770f022a4a069c08700d6138406286570a120dbc5068173023103060359275010d024e506806f0012127c43e80c480df143c578406b810e2834037806b0a1a415427c406f8652034a035ca0d137e11c407184c902be0da406085a11dfe26d409a8a9304521e041aa86f90fb100be0178a690189016675e8207074e170431d8ad10cde165c167846501de03d2017cebd1dc208fc1d385c10c76016401782cb040e164c2be893b04d20f8482e825908a619bc03b8340805f016422f8ebd1dc208fc1d3863b00de1264017861f0cb215f403587f51de6093c1a0402f874e117c31d806f093212cc33c8ee11f2611ac313802f00d60b44340855507ed01be33c845f1d7a3b8411f83a70b8218ec26884d31276015432c862700de3eac86c809725f501660438ee11d7a18ec1d38059012624ec2608399141a15a40718a610d2a26fa049c45f0932021c33a865701cd016602c845f1d7a3b8411f83a70c7615f429388d102820bb4021808680b3197475e82071d7e117c770823f074e) (ReplayFast.packedGroup 6 0x62c07640698cae0fbc0608f2f003e18f402b80471d6229a48369109002e029c04487c303c201a40c78090815b03040618f2f14d211040d880ad017d030e0608443105a0304221844104120e2c64d878f17fa3cbc40980470f56005c04440ad802e011a051c37d013b3cbc06b90090072065c051807d0139028e0518039032e0e147ce8092814b024c04440a39e6e023412a90e301450206044807700fa02047ee87e681473f7479c87e6811b402400080468103065c0238093200a08e2023c04701460202023c08d014a304c02340a58a22011a046c08d0a16011a046c08d015a0d9c133893720121a7c05280b9131a243475d83530f2a1bec39d86390dee07f42b480c50f26150c0a081b3039102b6023868d0611023607c8047814a03043558f810186267431486770196007c164893f058e02b491483d902ba08bc14380d50112055c1ac808d0ca6011a056c99d0196007c49f8649015a030c27a89611fd21e5439d85b30c52058433184c1062a03544bb83d881ab032c164801f127e0b1c4ce80ad018613d44b08fe90f1e16cc314815d045e02240ab82b31d6226541f2855312e1032e4ce80ad018613d44b08fe90f2a1cec065893f0dee402434f40cb815a267406184f512c23fa43cb872f0b6615a405280c506363e22061c0ad04360fbc052815f12f902b60568971014a2674314929f01d225842d98eed08761e5c39791870726145c044816d072e084400f40ad815a262427680bf8a260222052c1e501473cbc08c4081839e09aa03fc33903e501ee6da81a51c5901e603c9275014501e6283830e8013067c004825e80df3cbc035806f174249d419f406fa4ea141c045406b82ea00a2024cd911c2a129c0244055821a040402a405ba40e06940d48c6080b318740e3801e80a3187c850920505f901266a1806b1b21011e03980808073065c014c029008e0ab40f8807b00de012400f803900a2401431e92b508be016a023c047007201648028089034241c411840478092007c31e8051007201ec077806f00b240140148089008e112411880790fba0304320812280f33da483880ad003e18f4077900500fe061c0ea8e3b1f364862023c0ad003e18f40f882ad00f2117c24c90290b9210042068413011a0294023828315cd01ee0378049003e18f402c8039200a00a4044861f0c3a01ec1188401017e02b403c882f03ca051a05fc61d00de012400f863d00b200e480280290802067203dc03900f601bc024805900a240140149071033a187430f801f0c7a02b4417828b052202fc2248f6903ca060205fc1f1055a10bc03c407b80b2032c044406f8092007c31e803900a2161a024cf2f0091016601c805906fa091202cc0290072051400f83ad0c7a02fa028c675009300a41d6403980723cdc00f80510052012476f80d5020e054490c8f31057a104c0f840498072014479b801f005202241be8381076a03243069071249e486430f8f3100b207c201cc0511e6e007c03780290112020403d837b009202243a1907105b2020401c85c9164e2b9c25d80a48093012404487430052186c3108675009e075425f851c809300a406083ac807302243a1907100720f44024826309f50296214839b0b5101ee0f883b880a300a40448051055a0ee2014c07b053a00a203dc07b09e6119c412402980f600a402880890e8613cc2338677009202b203dc07b0cee022414e80a5015a030c02487428187029414e812b003d029621183f5053a007c0f7863d014a04a42cf85a70cee0d8413990cf2132079411a819907ae12dc802812f0b0a008408e82210186473a03dc0a507ea108c33b8fdd07060144762913d053a007c0f7813900f6433c09780210442098209cc3f5227a4104044837d076902961fa813d0272022414d80a5054104e609c836101d2122409e83f5084601bc139802703ca084209ec677053a0b9400f41299ed204a2097c42307ea009c8028f9b025e04e614e801e825f0fd40f7820705f504a61f7841501123b7c1ca874301870de414e8603003d024e094809319de06a46ca40b981723cbc804824f0cf20d9c0978ed3018616047e190e3056e186430f862503ca05940bd820b0dba0e740dd80f5086d03f607286ec81770dac05d40df800a49d406f406586de019206fc0051e5e03f406f801e81fb02247978675003e05d417283b8813f17342b5809e813307c427390b2810303f40eb8088803f02641be815b0132020400f80891e7204e408dc11b0ba504e604080eb013304e400f80810132022409e80cf8112033c44f843320e20394210417d82fa1f3a09cc13906da079209cc01f010220fc09c8f67049a0214041818102f60d140bec549012104e600f8081013204e406083dd0a2a0f1a09cc83f01121f3c44f837901820394016413782ea20fc30b861d09ce07da094c093035606fc67340818102007c044815b07a212cc0948099027241c409b412981320204094819c800f001c3794129803e0204259815b07a20222040c15b003e022404081b5037e0df46eb408182b6007c0448129028a0202094c15b025233ec064801f03d504a60ad8099003e02240db837d0252347c259911918cd056e04c83c7003e04fe28b8088827b145c1e341398132007c04483d118aa12cc838819c814714340444099803e0224164869f058a028c04c813d0c62))) (q (q (ReplayFast.packedGroup 6 0x772006c02900ea0f0a004c009200a0224088837d0059002603a8009016e0762004c07300ea43a405b81dc800b00141be8012800b0794002806f001a004c0048346801b001400981e500de002405f808a80133cbc00f865708ce17f483684bf00e646a426883ce800b0794797801f0c7a004c004800500e60224762860900190016009800907060e040f28f2f003e0b5c3468005046e00d400b84c71cfa36c47448e67060a04cc77887050e320d8a00bc01303ca00241c08f2f003e08dc01a808907060b5c01780390082110400b4041880e3a1a01cc2370872072c1e983e10bee0cd401c8c2300b900e61a8809f15fd00be00981e500120e04797801f046e00d4002838305ae3ce401780390bee185201cc2ab1d0e39940908dae806b3cbc0cb8ec5001b072c01c8f3902ea010c0dc400980820794797804b001204fc28792750762079493a8e31002607a41c1850904fe026c60a400983ca3cbc01a83130012118400987b5002e0032025c04103ca3cbc1a7804b15ae01340148e3124ea1e741808b24809b004c0f28f390f69012e02581e48083079479780d50082012e718804a80830794797801300a203548b680eb071e015c0ff804108820e0c797805b00e6013202dcf2f01123b140e5805b02260b7432b83cf1e11016e2ae8da680af0794797834b01aa143c0a1820280a307947978013005238c403980d5009601341a5850f0405013628782dc80970794797834f00c1010628482a2801f0224051801f00fa0324306800f25ba486201fc509045500d603c821c8027021c02581e50026007c7e5836d0cae00d40448f2b012500d67e586570c3e0db41bb8ac721d20c9490c402f83ca010c220801702e9004e02b803f03ca01342198675003e3f2c1b6861f0cae1954002802f002e014402d9219070a01040728013006a456c20c828480b700fc0f2804d00ae3f2c1b686570caa0014017801700a21104055801f0c7a0c8c1bf82a709b6016c3ac806322b6232c1d140638f7a024202dc01f0c7a05a2028c61f003e0a0476e82fd00a2031c07283fb22b602442878a3b069e080a017c1e51f96195430f836d086601f400f808900d6488c489814900864b8401780cd0c7a12f405490eb054e136c23e4057807e0794026807d0cea007c02b806b2446244c0a482a909ce0ffc25e80cb0caa43ac107405786de034a026c6750e4a44c440b8411210500fe025804d007e015c0e887252262172419681e480af015c06f81e480af0134025844903ca0dbc0a181db051e44ca01fc04b0dda03940f28f2f01be015c02d83fb007d016e02b804d03ca037c1b786ed000218f402581db1c62112401f90e918e64604262405783ca037c797915b185e2fe4113834f102501360258089009a1bb4072900503ca3cbc44f871a809b012c838808903ca3cbc126871a809700a403281e48093118c23682ac808b09742888350807f46bc100828f089100f61c681050d6d004e1c7801301a900de0228426806300941f4402d80ea06b2015c01f05ae02240f2823503c20e14014807f107e488c489810901ca227c802802700b6069c059871b010a00ac83d8243005900be1f1807a805b040c08b4003800600b40398062800700b400a86770c5e000c01b802f0436007c04d821925fe194c14d402f808e0674001c02d002a010c10d84e909ce448c2388489005e0a6c04d81e514aa18bc00f804702ce05ac11a80310c5e065c021836b007e00f429780e1009608d4001822d009a012447083b71c0101368a380da807b00c4297804d007900fe0738235025a13747b9816f070e136a01ec439046a02d401e803e809b0b5c1dd804d078a19946cb8d49024a384a01fc2351f220382017c02d002a086c02181e5005d00f6297803d015a363c28a80f0806712bc256803300ad00be31784d309a210e405d8235003e1344153802f214a48ea017c02f003d00b600a821b01da119c0448677091a00a401683810706028c00f801106fa01a2016c043005203b424684e9008e119c044867708721524016851903ca0de404e80cf026a0ff2016c0470cee035c016801f018602e401f40ed8112010c39f40e9808e00a42a6800081ab011c1c8835706960c4a02bc67709ce03ea00ac043002a10e402b80d481af0224023801100ee01f416f40d587de0224053801f0052139c33b81e501ba0634073838903e6095c33e8f670196024c838823f0a760b8a065c3790021030e0be8088814f0d9404e401580ae011c27a83ef008619dc21c8001002a0d8406b81e5014e03d41b581950686030c96181db042e0aca061c58f073a08fa053c04303ca037421c81c8802b015c0218439014e030c06b8014818710e40218057053e011c00083ef06d60e140f2832501ba043c56381c901561c94212823e815b21441ae888f087a20d2053c4f509a9015e02184f500ae029c0238001142202b42878515183d02b616a85110361016602c83aa814f0df427a8029235e02240519223003e0e0c0348081870212f2034c0291226020c040405780e60224051801f09ea015c01491af01d64144138405780e6054c27a8ec509bd010e21c80c11e5e030c056865714d24a7c233801f0086110402b85fd097e41441ea915080af195c1f780c11e5e007c31e8057008e3ac45348069183a005c00f863d008e022444f87c30a92) (ReplayFast.packedGroup 5 0x632007c37d000244fc00f8005046a004c911883f0022006c0ac800f011203ac01a811a80270004002801300e6030400c8457235d00660098005003e00040e281c303ce07a411a838105ea0a4c002823302e600f2009c005046a000489f80190026078a00cc00500e60304016838f07fa061400c803b06ae144451d403b8a220b72016c001000a07140608073227e03ac1c0803b149e00b465f8cc519120c14022402d823e00b404782f28077007c1c0800103be055c3c7879917fa1b4c0c8819301ee4864160803b011e3efc058403b800a0304039803b116900f600280e7049201549614035800a030401a403b8002001406286770076039c8cb403b803e18f400080050076008c91191bd03d2079c0de82410296083410d403b8cee007c31e8001000a004413c81e903ce081c0de814a8023000400f817101e603941c08010800f00140608009011a1c9400280c1046a11fc070802f007600140fc873303120c2c11281c1094a001c05e4031800209540f9807d01ca05e41298397004e012400280c10156007c13e828b0b4e166c1c29205054e12442348297119a0e22017c1af071d00ae0008005224630740a79241228a06647a04009801a00240178379005500be00680010012039444f9005014900260068009005e007c000883f026e0de406b4009800200340ba8089005e20fc0499071001213a40028135019e14641fe402f800200347ce801f000a039c11e400d814e0222004c1151ee900060068001000a00bc071803f0012039c09a8f3702f6007c35a809507da0202006c679003e188c000800904e1000601880010b3a00f4017803f04ea0032018c0010b46002418f848680530014071836b23b50006002802f01c600fc02080430b5200a40008009001a07c421183f502f600c4074913106f20c9a021c59f063e0032020c00501ce0024241802f007e00f484481a2807b001411a402f807e010480180050182002401e802900e6066c017806d06fa0e040ee921901d2028431183f103e207d401a813a805f00a4017803d807a00a2020c001005100fe01f8009000a00a40608073070203a4389403f8052004c01ec00901b20672009c5a50b4e001409a40098052004c1c0803d0002004c175814d00120014191837903ae4424874854f205207c40b9804e807b000400982ef001218f4002861d071a00e624881768027004c002807301821c4c009837d00e6001400480c1000231c411a8059038e118401e908b0cb500be0f4806d005d00d61fe851501a900be1be8848805b047c102808f015e087a00bc2bb12c600fa009c005046a1282004c00d0012160c036837d00ea)) (q (ReplayFast.packedGroup 4 0x1411a800f070a00043ac8021064a042c31e8038800f094c0008083000a08d400780c10026007c0048385064a12a431e8015004611cc8de821b000e076c56380170032122415982148033000410d863d00660fe200bc0010106169c2d288d90922049a003c00f00620004219800f0026001411a80c10012020c00a847308da169c00f8385002e04c414480ab000e3dcc15340178002003c0098005046a03040048083002a11cc236801f237a008c2d385a5070a0ba400b815503da12ac21840178002004c23991bd04360e7c0684015800209e401381f101f9004e002800f003e08d400080dd00260e142548325018205cc004804f002a175423980170b42020c95c832701ca0b8c136805f20f2006445b84891435005e000801508e6004c2ea8005001e007c11a84a9070a0c940b9804f0182002406e801700ee0c9c36580e702de014a00bc005001e007c11a801309520e141928173000200542ea80c101ba078c00c801701ca00da00bc8b70d5a01c400b852b035e192463c85690711006600082ad240a1bb200ac005031a001411a800f00260e14000801f14d248141f780c10012059c254832502e6013c0b1914f08920244273801500ce22dc1538097005d004e002800f002303041b58008801f00140008013107e05d400780110106) (ReplayFast.packedGroup 3 0x8e00042c4800c8003003c00280010026000c85280c100520022001c005001e00440098005001e08d400080c10012001c005800301ca005434281cd030500560028235001e0e14000801f0026001c00188d901ca0c94085800b0182002431e81f109ce124404c816b086208ec2af90ea8007001400086ed03e213a433b8181116e000c50d400b800a08d4003801f004a0074010800b070e08ea005c0010f2219dc00f82cd004200740128007001e001411a80c100120e1419284a90c7a042c3ac846103f6155c00a800b0bd2052c07f84488017001423084eb000241d401585c309de002c0cc4015803e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26464 : (runProg 6 (evenMask 217) (s26464,get4 s26464 0) p26464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h87 h91 h94 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26464 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u50 50),Z5028,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1948 u46 46),Z5871,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2908,Z7423,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),(R Z4540 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1161 87),Z5188,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2162 u46 46),(R Z6744 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7699,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R Z4752 u78 78),Z464,Z464⟩,⟨Z1343,(R Z5477 u91 91),Z1343,Z1343⟩,⟨(R (R Z2397 u78 78) u112 112),Z6930,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,Z3574⟩,⟨⟨Z655,(R Z4871 u78 78),Z655,Z655⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5707,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2722 53),(R Z7163 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4293,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),Z5084,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,Z6320,Z1969,Z1969⟩,⟨(R u121 Z2940 121),(R Z7447 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R Z4578 u124 124),Z281,Z281⟩,⟨Z1198,Z5359,Z1198,Z1198⟩,⟨Z2191,(R Z6783 u94 94),Z2191,Z2191⟩,⟨Z3331,(R Z7833 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z532,(R Z4790 u78 78),Z532,Z532⟩,⟨(R Z1420 u32 32),Z5531,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2416 47),(R Z6995 u94 94),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3633⟩,⟨⟨Z710,Z4905,Z710,Z710⟩,⟨Z1749,(R (R Z5729 u103 103) u124 124),Z1749,Z1749⟩,⟨(R u117 Z2745 117),(R Z7217 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4354 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5112 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 Z2038 48),(R Z6548 u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z7477,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),Z4629,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z5387 u124 124),Z1235,Z1235⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,Z3418⟩,⟨⟨(R u4 Z566 4),(R Z4814 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5557,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7070,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3733⟩,⟨⟨Z732,(R (R Z4963 u91 91) u124 124),Z732,Z732⟩,⟨(R u4 Z1827 4),Z5759,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7298,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4418,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,Z5148,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6714,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3073 u64 64),Z7637,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R Z5450 u91 91),Z1310,Z1310⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3495⟩,⟨⟨Z615,(R Z4848 u78 78),Z615,Z615⟩,⟨Z1572,(R (R Z5660 u103 103) u124 124),Z1572,Z1572⟩,⟨(R Z2660 u113 113),(R Z7114 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3801⟩,⟨⟨(R u48 Z762 48),(R Z5004 u103 103),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u68 Z1863 68),(R Z5808 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7373 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z5035,Z901,Z901⟩,⟨Z1952,(R Z6156 u46 46),Z1952,Z1952⟩,⟨(R u57 Z2921 57),Z7429,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4547 u103 103),Z228,Z228⟩,⟨(R u87 Z1167 87),Z5192,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2173,(R Z6754 u94 94),Z2173,Z2173⟩,⟨(R u128 Z3198 128),(R Z7736 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4757 u78 78) u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1349,(R Z5484 u91 91),Z1349,Z1349⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6937,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3585⟩,⟨⟨Z663,(R Z4875 u78 78),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5713 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z7179,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3863⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨(R u4 Z980 4),(R Z5088 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R Z6336 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z7453,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u87 Z310 87),Z4590,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5368 u103 103),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2217,(R Z6789 u46 46),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R Z544 u91 91),(R Z4797 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1447,(R Z5537 u103 103),Z1447,Z1447⟩,⟨(R u47 Z2421 47),Z7025,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3671⟩,⟨⟨(R u47 Z714 47),Z4916,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1760,(R (R Z5744 u103 103) u124 124),Z1760,Z1760⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7238 u94 94),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4366 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z5128,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2072,(R (R Z6556 u46 46) u94 94),Z2072,Z2072⟩,⟨(R u57 Z3003 57),Z7507,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4648,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5396,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2254 48),(R Z6842 u94 94),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3425⟩,⟨⟨(R u68 Z581 68),(R Z4818 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z5564,Z1507,Z1507⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,Z3741⟩,⟨⟨Z737,Z4974,Z737,Z737⟩,⟨(R u4 Z1834 4),(R Z5765 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z7310 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4506,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R Z5154 u124 124),Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R Z6721 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3078 u64 64),(R (R Z7648 u46 46) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4735 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5454 u91 91) u103 103),Z1316,Z1316⟩,⟨Z2330,Z6905,Z2330,Z2330⟩,Z3503⟩,⟨⟨Z639,(R (R Z4854 u78 78) u103 103),Z639,Z639⟩,⟨(R u96 Z1583 96),Z5672,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2666,Z7123,Z2666,Z2666⟩,Z3826⟩,⟨⟨(R u96 Z792 96),(R Z5010 u103 103),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u53 Z1879 53),Z5813,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2881 u64 64),(R Z7384 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z5053,Z911,Z911⟩,⟨Z1959,Z6236,Z1959,Z1959⟩,⟨(R u57 Z2929 57),Z7435,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z251,(R Z4552 u103 103),Z251,Z251⟩,⟨(R u87 Z1175 87),(R Z5329 u103 103),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2180,Z6767,Z2180,Z2180⟩,⟨(R u128 Z3242 128),(R Z7754 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z493,(R Z4764 u78 78),Z493,Z493⟩,⟨Z1365,(R Z5505 u91 91),Z1365,Z1365⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z6942 u46 46),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3593⟩,⟨⟨(R Z675 u46 46),(R Z4882 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1706 u113 113),(R Z5717 u103 103),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2735 53),Z7191,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5099 u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1982 47),(R Z6480 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2953 57),(R Z7457 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z334,Z4608,Z334,Z334⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5372 u103 103),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,Z3359⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5541 u103 103),Z1471,Z1471⟩,⟨(R u48 Z2472 48),Z7047,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3677⟩,⟨⟨(R u47 Z718 47),(R Z4941 u103 103),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1805,(R Z5749 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2757 53),(R Z7252 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4379 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5137,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6608,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3014 57),Z7572,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4705,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z5414,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,Z6850,Z2270,Z2270⟩,Z3452⟩,⟨⟨(R u68 Z589 68),(R Z4825 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1517,Z5583,Z1517,Z1517⟩,⟨Z2639,Z7080,Z2639,Z2639⟩,Z3761⟩,⟨⟨Z745,Z4978,Z745,Z745⟩,⟨(R u68 Z1848 68),(R Z5783 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R Z7339 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4514 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),Z5160,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7667,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R (R Z5460 u91 91) u103 103),Z1329,Z1329⟩,⟨Z2346,Z6911,Z2346,Z2346⟩,Z3533⟩,⟨⟨(R Z646 u78 78),(R (R Z4858 u78 78) u103 103),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u87 Z1593 87),Z5678,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R Z2689 u50 50),(R Z7131 u94 94),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),Z5017,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),Z5831,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2891,Z7400,Z2891,Z2891⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z5074,Z941,Z941⟩,⟨Z1964,Z6304,Z1964,Z1964⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4569,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u87 Z1179 87),Z5338,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2186,(R Z6775 u46 46),Z2186,Z2186⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7770,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z517,(R (R Z4784 u78 78) u91 91),Z517,Z517⟩,⟨Z1398,Z5523,Z1398,Z1398⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6965,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3606⟩,⟨⟨Z706,(R Z4900 u78 78),Z706,Z706⟩,⟨(R Z1738 u50 50),(R Z5723 u103 103),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u117 Z2740 117),Z7196,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4330 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5104 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6513,Z2030,Z2030⟩,⟨(R u121 Z2979 121),Z7468,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4612 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),Z5380,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2238 u111 111),Z6823,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3386⟩,⟨⟨(R u4 Z560 4),(R (R Z4809 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z5551,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7058 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3708⟩,⟨⟨Z722,Z4950,Z722,Z722⟩,⟨(R Z1816 u103 103),Z5753,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7263,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4406,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z5144 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2086 57),(R Z6660 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),(R Z7591 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z384,(R Z4724 u124 124),Z384,Z384⟩,⟨Z1299,(R (R Z5428 u91 91) u124 124),Z1299,Z1299⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6874 u46 46),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3470⟩,⟨⟨Z602,(R Z4841 u78 78),Z602,Z602⟩,⟨Z1553,(R Z5654 u103 103),Z1553,Z1553⟩,⟨Z2647,(R Z7097 u94 94),Z2647,Z2647⟩,Z3784⟩,⟨⟨(R Z755 u111 111),(R Z4999 u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1857 68),Z5792,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R Z7356 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4533 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),Z5164,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u46 46),Z6739,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7688 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z447,(R Z4747 u78 78),Z447,Z447⟩,⟨(R Z1337 u94 94),(R Z5464 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2382,Z6917,Z2382,Z2382⟩,Z3564⟩,⟨⟨(R Z650 u78 78),(R (R Z4865 u78 78) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5701,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u114 Z2704 114),Z7139,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),Z5024,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u128 Z2899 128),Z7412,(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4120,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,Z5031,Z895,Z895⟩,⟨(R Z1949 u46 46),Z6112,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7424 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4542 u103 103) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1164 87),Z5189,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2163,Z6746,Z2163,Z2163⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7708 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4753 u78 78) u91 91),Z466,Z466⟩,⟨Z1346,(R (R Z5478 u91 91) u124 124),Z1346,Z1346⟩,⟨(R (R Z2398 u78 78) u112 112),Z6934,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3575⟩,⟨⟨Z657,(R Z4872 u78 78),Z657,Z657⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5708 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2724 53),Z7173,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z5085 u124 124),Z970,Z970⟩,⟨Z1970,Z6324,Z1970,Z1970⟩,⟨(R u121 Z2941 121),(R Z7448 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z302 u23 23),Z4582,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5362,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u47 Z2194 47),Z6784,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3337⟩,⟨⟨(R Z540 u91 91),(R Z4794 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1431 96),(R Z5532 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2418 47),(R (R Z6997 u46 46) u94 94),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3641⟩,⟨⟨Z711,(R Z4906 u91 91),Z711,Z711⟩,⟨(R u114 Z1750 114),(R Z5730 u103 103),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2749 117),Z7221,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4358 u91 91) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5113,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u48 Z2044 48),(R Z6549 u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3000 57),(R Z7479 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4638 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),Z5388,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2243 48),(R Z6835 u46 46),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3420⟩,⟨⟨(R u68 Z574 68),(R (R Z4815 u78 78) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7071,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3735⟩,⟨⟨Z733,(R Z4965 u91 91),Z733,Z733⟩,⟨(R u4 Z1828 4),Z5760,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7301,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4420,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,Z5149,Z1090,Z1090⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3074 u64 64),(R Z7643 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4731,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R (R Z5451 u91 91) u124 124),Z1311,Z1311⟩,⟨(R Z2320 u46 46),(R Z6897 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3496⟩,⟨⟨Z621,(R (R Z4849 u78 78) u103 103),Z621,Z621⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5661 u103 103),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R Z2661 u113 113),(R Z7118 u94 94),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3806⟩,⟨⟨(R u48 Z773 48),(R Z5007 u103 103),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u68 Z1864 68),Z5809,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2859,(R Z7379 u46 46),Z2859,Z2859⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4150,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z903 114),Z5049,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1954,Z6176,Z1954,Z1954⟩,⟨(R u57 Z2926 57),(R Z7430 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z243,(R Z4548 u103 103),Z243,Z243⟩,⟨(R u87 Z1169 87),(R (R Z5316 u91 91) u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2174,Z6758,Z2174,Z2174⟩,⟨(R Z3209 u94 94),(R (R Z7737 u46 46) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4758 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1358,(R (R Z5485 u91 91) u124 124),Z1358,Z1358⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6939,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3586⟩,⟨⟨Z664,(R Z4879 u78 78),Z664,Z664⟩,⟨(R u65 Z1692 65),(R (R Z5714 u103 103) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),Z7182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4311,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5090 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6425,Z1974,Z1974⟩,⟨(R u57 Z2949 57),Z7454,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u87 Z315 87),Z4601,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u87 Z1212 87),(R Z5369 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2223,Z6791,Z2223,Z2223⟩,Z3353⟩,⟨⟨(R Z545 u91 91),(R Z4798 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1450,(R Z5538 u103 103),Z1450,Z1450⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7038,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3672⟩,⟨⟨(R u47 Z715 47),(R Z4918 u124 124),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1782,(R Z5745 u103 103),Z1782,Z1782⟩,⟨Z2753,Z7242,Z2753,Z2753⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4368 u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5130,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6580,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),Z7516,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4693,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,(R Z6843 u94 94),Z2256,Z2256⟩,Z3427⟩,⟨⟨(R u68 Z583 68),(R Z4822 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1508,Z5565,Z1508,Z1508⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,Z3756⟩,⟨⟨Z739,Z4975,Z739,Z739⟩,⟨(R u4 Z1836 4),Z5766,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z7328 u46 46),Z2806,Z2806⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4510,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z5155,Z1101,Z1101⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7654,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4736 u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R (R Z5455 u91 91) u103 103),Z1317,Z1317⟩,⟨(R Z2342 u111 111),Z6906,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3528⟩,⟨⟨Z640,(R (R Z4855 u78 78) u103 103),Z640,Z640⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5675,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2671,(R Z7124 u46 46),Z2671,Z2671⟩,Z3827⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5011 u103 103),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1881 53),(R Z5814 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2883 u64 64),Z7386,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z5055 u124 124),Z917,Z917⟩,⟨Z1961,Z6260,Z1961,Z1961⟩,⟨(R u121 Z2930 121),Z7436,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z258,Z4554,Z258,Z258⟩,⟨(R u87 Z1176 87),Z5331,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2183,(R Z6769 u94 94),Z2183,Z2183⟩,⟨(R u128 Z3244 128),(R (R Z7755 u46 46) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z512,(R (R Z4765 u78 78) u124 124),Z512,Z512⟩,⟨Z1367,(R (R Z5507 u91 91) u124 124),Z1367,Z1367⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6944,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3594⟩,⟨⟨(R Z676 u46 46),(R Z4896 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,(R Z5720 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R Z7192 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4326 u91 91) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z5100 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z6501,Z1984,Z1984⟩,⟨(R u57 Z2956 57),Z7459,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4609 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5373,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2235,(R Z6808 u94 94),Z2235,Z2235⟩,Z3375⟩,⟨⟨(R u4 Z554 4),(R (R Z4803 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z5542,Z1472,Z1472⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7048,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3691⟩,⟨⟨Z719,Z4942,Z719,Z719⟩,⟨(R Z1813 u103 103),(R (R Z5750 u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),(R (R Z7253 u46 46) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4380 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5139 u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6616 u46 46),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3015 57),(R Z7578 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4718,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R Z5416 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z6852 u46 46),Z2272,Z2272⟩,Z3456⟩,⟨⟨(R u68 Z590 68),(R (R Z4838 u78 78) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R Z5584 u124 124),Z1518,Z1518⟩,⟨Z2644,Z7083,Z2644,Z2644⟩,Z3762⟩,⟨⟨Z748,(R Z4991 u103 103),Z748,Z748⟩,⟨(R u68 Z1851 68),Z5785,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z7343 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4518 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,Z5161,Z1125,Z1125⟩,⟨Z2140,Z6736,Z2140,Z2140⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7673,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4742 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1330,Z1330⟩,⟨(R Z2347 u111 111),Z6912,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3545⟩,⟨⟨(R Z647 u78 78),(R Z4859 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u87 Z1594 87),Z5679,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u114 Z2693 114),(R Z7132 u94 94),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3831⟩,⟨⟨(R u65 Z845 65),(R Z5018 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z5834,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2893 128),(R Z7401 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4274,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z944 87),(R Z5077 u103 103),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1965,Z6305,Z1965,Z1965⟩,⟨(R u121 Z2935 121),(R Z7444 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4570,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u87 Z1180 87),Z5339,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2187,Z6779,Z2187,Z2187⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7782,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z518,(R Z4785 u78 78),Z518,Z518⟩,⟨Z1403,Z5528,Z1403,Z1403⟩,⟨(R u47 Z2412 47),Z6976,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3609⟩,⟨⟨Z707,(R (R Z4901 u78 78) u124 124),Z707,Z707⟩,⟨Z1743,(R Z5724 u103 103),Z1743,Z1743⟩,⟨(R u117 Z2741 117),Z7197,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4334 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5106,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2032 48),(R Z6520 u46 46),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7469,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4616,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1224,Z5381,Z1224,Z1224⟩,⟨Z2239,Z6824,Z2239,Z2239⟩,Z3412⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),Z5554,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u114 Z2602 114),Z7062,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3710⟩,⟨⟨(R u47 Z723 47),Z4951,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1818,Z5756,Z1818,Z1818⟩,⟨(R u117 Z2782 117),Z7272,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4410 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5145 u103 103) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2089 57),Z6668,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7599,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z387,(R Z4726 u124 124),Z387,Z387⟩,⟨Z1300,(R Z5429 u91 91),Z1300,Z1300⟩,⟨(R Z2292 u124 124),Z6884,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3472⟩,⟨⟨Z603,(R Z4845 u78 78),Z603,Z603⟩,⟨Z1565,(R Z5655 u103 103),Z1565,Z1565⟩,⟨Z2648,Z7107,Z2648,Z2648⟩,Z3787⟩,⟨⟨(R Z756 u111 111),Z5001,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1859 68),(R Z5793 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7357 u94 94),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4536 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1156 87),Z5171,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2158 u46 46),Z6740,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3158,(R Z7691 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z459,(R (R Z4748 u78 78) u124 124),Z459,Z459⟩,⟨Z1338,(R Z5465 u91 91),Z1338,Z1338⟩,⟨Z2391,(R Z6922 u94 94),Z2391,Z2391⟩,Z3566⟩,⟨⟨Z651,(R Z4866 u78 78),Z651,Z651⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5704,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 Z2705 114),(R Z7141 u46 46),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3840⟩,⟨⟨(R Z859 u113 113),Z5025,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨(R u128 Z2902 128),(R Z7413 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R Z4110 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4126,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z897 114),Z5032,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1950 u46 46),(R Z6129 u94 94),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2917 57),Z7425,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4544 u103 103) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1165 87),(R Z5190 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2166,Z6748,Z2166,Z2166⟩,⟨(R Z3183 u46 46),(R Z7723 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z476,(R Z4754 u78 78),Z476,Z476⟩,⟨Z1347,(R Z5479 u91 91),Z1347,Z1347⟩,⟨(R (R Z2400 u78 78) u112 112),Z6935,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3581⟩,⟨⟨Z658,(R (R Z4873 u78 78) u124 124),Z658,Z658⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5709 u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2725 53),Z7176,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5086,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z6328,Z1971,Z1971⟩,⟨(R u121 Z2944 121),(R (R Z7449 u46 46) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z303,Z4586,Z303,Z303⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5364 u103 103),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u47 Z2196 47),Z6787,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3341⟩,⟨⟨Z541,(R Z4795 u78 78),Z541,Z541⟩,⟨(R u96 Z1432 96),(R Z5533 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2419 47),Z7003,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3644⟩,⟨⟨(R u47 Z712 47),Z4907,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u114 Z1752 114),(R Z5731 u103 103),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u117 Z2750 117),(R Z7228 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4362 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5114,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2053,(R Z6552 u94 94),Z2053,Z2053⟩,⟨(R u57 Z3001 57),Z7501,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4642,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5389,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6839 u94 94),Z2245,Z2245⟩,Z3422⟩,⟨⟨(R u68 Z577 68),(R Z4816 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z5562,Z1505,Z1505⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7072 u94 94),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3737⟩,⟨⟨Z734,Z4967,Z734,Z734⟩,⟨(R u4 Z1831 4),Z5763,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),Z7302,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4484,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,Z5152,Z1093,Z1093⟩,⟨(R u121 Z2119 121),Z6717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3075 u64 64),(R Z7646 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4732,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1312,(R Z5452 u91 91),Z1312,Z1312⟩,⟨Z2326,Z6901,Z2326,Z2326⟩,Z3498⟩,⟨⟨Z637,(R (R Z4850 u78 78) u103 103),Z637,Z637⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5662 u103 103),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R Z2662 u113 113),Z7119,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3809⟩,⟨⟨(R Z779 u32 32),(R Z5008 u103 103),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R Z5811 u124 124),Z1871,Z1871⟩,⟨Z2878,Z7381,Z2878,Z2878⟩,(R Z4077 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4169,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z905 114),(R Z5051 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1955,Z6212,Z1955,Z1955⟩,⟨(R u57 Z2927 57),Z7432,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z244,(R Z4550 u103 103),Z244,Z244⟩,⟨(R u87 Z1172 87),(R Z5318 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2175,(R Z6760 u46 46),Z2175,Z2175⟩,⟨Z3211,(R Z7746 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z491 u78 78),(R Z4760 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1363,(R Z5486 u91 91),Z1363,Z1363⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6940,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3589⟩,⟨⟨Z666,(R (R Z4880 u78 78) u124 124),Z666,Z666⟩,⟨(R u65 Z1694 65),(R Z5715 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R Z7184 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4312,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5091 u91 91) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,⟨(R u57 Z2950 57),Z7455,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u87 Z321 87),Z4603,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5370 u103 103) u124 124),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2224,(R Z6796 u94 94),Z2224,Z2224⟩,Z3355⟩,⟨⟨Z546,(R (R Z4799 u78 78) u91 91),Z546,Z546⟩,⟨Z1469,(R (R Z5539 u103 103) u124 124),Z1469,Z1469⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7042,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3674⟩,⟨⟨Z716,Z4919,Z716,Z716⟩,⟨Z1787,(R (R Z5747 u103 103) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R Z7248 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4374,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5134,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6581,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),(R Z7525 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4697 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2259 48),(R (R Z6844 u46 46) u94 94),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3428⟩,⟨⟨(R u68 Z586 68),(R (R Z4823 u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z5580,Z1509,Z1509⟩,⟨Z2634,Z7077,Z2634,Z2634⟩,Z3759⟩,⟨⟨Z742,(R Z4976 u124 124),Z742,Z742⟩,⟨(R u4 Z1837 4),Z5767,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R Z7333 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4511,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,Z5156,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6727 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7661,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4737 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R (R Z5456 u91 91) u103 103),Z1322,Z1322⟩,⟨(R Z2344 u111 111),(R Z6907 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3530⟩,⟨⟨Z641,(R (R (R Z4856 u78 78) u103 103) u124 124),Z641,Z641⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5676,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2672,(R Z7128 u94 94),Z2672,Z2672⟩,Z3828⟩,⟨⟨Z811,Z5012,Z811,Z811⟩,⟨(R u117 Z1903 117),(R Z5815 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2885 u64 64),(R Z7388 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u23 23),Z5056,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1962,Z6272,Z1962,Z1962⟩,⟨(R u121 Z2931 121),Z7437,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z264,Z4558,Z264,Z264⟩,⟨(R u87 Z1177 87),Z5332,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2184,Z6773,Z2184,Z2184⟩,⟨(R Z3263 u111 111),(R Z7757 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z514,(R Z4766 u78 78),Z514,Z514⟩,⟨Z1394,(R Z5508 u91 91),Z1394,Z1394⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6949 u94 94),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3595⟩,⟨⟨(R Z677 u46 46),(R Z4897 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1734,(R Z5721 u103 103),Z1734,Z1734⟩,⟨(R u117 Z2737 117),Z7193,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4327 u91 91) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5101 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1986 47),Z6509,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7462,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4610 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,Z5374,Z1221,Z1221⟩,⟨(R Z2236 u111 111),Z6812,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3382⟩,⟨⟨(R u4 Z555 4),(R (R Z4804 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5543,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3692⟩,⟨⟨(R u47 Z720 47),Z4948,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z1814 u103 103),(R (R Z5751 u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2762 53),Z7259,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4382,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5140 u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2082 u112 112),Z6632,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3036 121),Z7582,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4720,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),Z5417,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6869,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3458⟩,⟨⟨(R u68 Z592 68),(R Z4839 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,(R Z5585 u124 124),Z1519,Z1519⟩,⟨Z2645,(R Z7085 u94 94),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R Z753 u111 111),Z4993,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1853 68),(R Z5787 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R Z7349 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4520 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),(R Z5162 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z6737,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z436,(R Z4743 u78 78),Z436,Z436⟩,⟨(R Z1335 u94 94),(R (R Z5462 u91 91) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2379,(R Z6913 u46 46),Z2379,Z2379⟩,Z3547⟩,⟨⟨(R Z648 u78 78),(R Z4860 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1595,Z5686,Z1595,Z1595⟩,⟨Z2698,(R (R Z7133 u46 46) u94 94),Z2698,Z2698⟩,Z3833⟩,⟨⟨(R u65 Z849 65),Z5020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1917 117),(R Z5835 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 Z2896 128),Z7402,(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z950 87),Z5078,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1966,(R Z6312 u94 94),Z1966,Z1966⟩,⟨(R u121 Z2937 121),(R Z7445 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4574,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5352 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2188,Z6781,Z2188,Z2188⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z7783 u46 46),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z523,(R Z4787 u78 78),Z523,Z523⟩,⟨Z1404,(R Z5529 u124 124),Z1404,Z1404⟩,⟨(R u47 Z2414 47),Z6986,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3613⟩,⟨⟨Z708,(R (R Z4902 u78 78) u124 124),Z708,Z708⟩,⟨(R u114 Z1744 114),(R Z5727 u103 103),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u117 Z2743 117),(R Z7198 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4338 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5107,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,(R Z6540 u94 94),Z2033,Z2033⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7474,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4618,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z5385,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2240 u111 111),(R Z6825 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3413⟩,⟨⟨(R u4 Z563 4),(R (R Z4811 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z5555,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u114 Z2606 114),(R Z7064 u46 46),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3713⟩,⟨⟨(R u47 Z724 47),(R (R Z4955 u91 91) u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u4 Z1822 4),Z5757,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),Z7295,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4414,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z5146 u103 103),Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z6673 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3061,(R Z7623 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z389 1),(R Z4728 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R Z5443 u91 91) u103 103),Z1302,Z1302⟩,⟨(R (R Z2293 u112 112) u124 124),Z6886,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3488⟩,⟨⟨Z607,(R (R Z4846 u78 78) u124 124),Z607,Z607⟩,⟨Z1566,(R Z5658 u103 103),Z1566,Z1566⟩,⟨Z2649,(R Z7108 u94 94),Z2649,Z2649⟩,Z3789⟩,⟨⟨(R Z757 u111 111),(R Z5002 u103 103),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1860 68),Z5794,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R (R Z7358 u46 46) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4538 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1158 87),Z5185,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2159 u46 46),Z6742,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7692 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z461,(R Z4749 u78 78),Z461,Z461⟩,⟨(R Z1339 u94 94),(R Z5472 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2395 u112 112),Z6923,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3570⟩,⟨⟨Z653,(R Z4867 u78 78),Z653,Z653⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5705 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2717 u124 124),Z7158,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3854⟩,⟨⟨Z864,(R Z5026 u124 124),Z864,Z864⟩,⟨(R Z1945 u46 46),Z5865,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2903 128),Z7414,(R u128 Z2903 128),(R u128 Z2903 128)⟩,(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z899 114),(R Z5033 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u57 Z2920 57),Z7428,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4546 u103 103),Z225,Z225⟩,⟨(R u87 Z1166 87),(R Z5191 u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2167,Z6749,Z2167,Z2167⟩,⟨(R u128 Z3196 128),(R Z7735 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z482,(R Z4756 u78 78),Z482,Z482⟩,⟨Z1348,(R Z5480 u91 91),Z1348,Z1348⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z6936 u94 94),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3583⟩,⟨⟨Z660,(R Z4874 u78 78),Z660,Z660⟩,⟨(R u1 Z1663 1),(R Z5712 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),(R Z7178 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5087,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,Z6332,Z1972,Z1972⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7451 u94 94),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R Z304 u23 23),Z4588,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5365 u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u47 Z2207 47),Z6788,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3351⟩,⟨⟨(R Z543 u91 91),(R (R Z4796 u78 78) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5534 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u47 Z2420 47),(R Z7005 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3647⟩,⟨⟨Z713,(R Z4910 u103 103),Z713,Z713⟩,⟨(R u114 Z1755 114),(R Z5743 u103 103),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u117 Z2751 117),Z7232,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4364 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z5127 u103 103),Z1023,Z1023⟩,⟨Z2068,(R (R Z6553 u46 46) u94 94),Z2068,Z2068⟩,⟨(R u57 Z3002 57),(R Z7502 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4646,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2248 48),(R Z6840 u94 94),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3424⟩,⟨⟨(R u68 Z580 68),(R Z4817 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,(R Z5563 u124 124),Z1506,Z1506⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7073,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3738⟩,⟨⟨Z736,(R Z4968 u103 103),Z736,Z736⟩,⟨(R u4 Z1833 4),Z5764,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z7303 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4493,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,Z5153,Z1098,Z1098⟩,⟨(R u121 Z2121 121),Z6719,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3077 u64 64),(R Z7647 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4733 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,(R Z5453 u91 91),Z1313,Z1313⟩,⟨Z2328,Z6902,Z2328,Z2328⟩,Z3501⟩,⟨⟨Z638,(R (R Z4851 u78 78) u103 103),Z638,Z638⟩,⟨(R u96 Z1582 96),Z5671,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2665 u113 113),Z7122,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3823⟩,⟨⟨(R u96 Z790 96),(R (R Z5009 u103 103) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u53 Z1874 53),Z5812,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2880 u64 64),Z7383,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4078 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4173,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z908 114),Z5052,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1957,(R Z6220 u46 46),Z1957,Z1957⟩,⟨(R u57 Z2928 57),(R Z7434 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z248,(R Z4551 u103 103),Z248,Z248⟩,⟨(R u87 Z1174 87),(R Z5326 u91 91),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2177,Z6764,Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R Z7748 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4763 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1364,(R Z5487 u91 91),Z1364,Z1364⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6941,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3591⟩,⟨⟨Z669,(R Z4881 u78 78),Z669,Z669⟩,⟨(R u65 Z1698 65),(R Z5716 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),Z7190,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z5093 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6472,Z1976,Z1976⟩,⟨(R u57 Z2952 57),Z7456,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4604,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5371 u103 103),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2225,Z6800,Z2225,Z2225⟩,Z3357⟩,⟨⟨(R u4 Z548 4),(R (R Z4801 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5540 u103 103),Z1470,Z1470⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z7043 u94 94),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3675⟩,⟨⟨Z717,Z4920,Z717,Z717⟩,⟨Z1799,(R Z5748 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2756 53),(R Z7251 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4378 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5135 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2079 u103 103),(R Z6588 u46 46),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3013 57),(R Z7526 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4701,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2261 48),(R Z6846 u94 94),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3441⟩,⟨⟨(R u68 Z587 68),(R Z4824 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1510,Z5582,Z1510,Z1510⟩,⟨Z2635,(R Z7078 u46 46),Z2635,Z2635⟩,Z3760⟩,⟨⟨Z743,Z4977,Z743,Z743⟩,⟨(R u4 Z1838 4),Z5779,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z7337,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4512,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),Z5157,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z6732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7665,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4740 u78 78) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5459 u91 91) u103 103),Z1328,Z1328⟩,⟨(R Z2345 u111 111),Z6908,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3531⟩,⟨⟨Z644,(R (R Z4857 u78 78) u103 103),Z644,Z644⟩,⟨(R u96 Z1589 96),(R Z5677 u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2683,(R Z7129 u94 94),Z2683,Z2683⟩,Z3829⟩,⟨⟨(R u1 Z814 1),Z5013,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),Z5816,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2890 128),Z7398,(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u23 23),(R Z5073 u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1963,(R Z6280 u46 46),Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z7438,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z270,Z4560,Z270,Z270⟩,⟨(R u87 Z1178 87),Z5336,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2185,Z6774,Z2185,Z2185⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7759 u46 46) u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z515,(R Z4767 u78 78),Z515,Z515⟩,⟨Z1397,(R Z5521 u103 103),Z1397,Z1397⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6961 u94 94),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3596⟩,⟨⟨Z705,(R Z4899 u78 78),Z705,Z705⟩,⟨(R Z1735 u50 50),(R (R Z5722 u103 103) u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2739 117),Z7194,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4328 u91 91) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z5103,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1995 47),Z6512,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2978 121),Z7466,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4611 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z5378,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2237 u111 111),(R Z6819 u94 94),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3385⟩,⟨⟨(R u4 Z557 4),(R (R Z4805 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,Z5550,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7053,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3707⟩,⟨⟨(R u47 Z721 47),(R Z4949 u124 124),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1815,(R Z5752 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2763 53),(R Z7261 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4386,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5143 u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2083,Z6656,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R Z7588 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4722 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5420 u91 91) u103 103),Z1288,Z1288⟩,⟨(R Z2290 u112 112),(R Z6870 u46 46),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3469⟩,⟨⟨Z599,(R Z4840 u78 78),Z599,Z599⟩,⟨Z1520,Z5586,Z1520,Z1520⟩,⟨Z2646,Z7089,Z2646,Z2646⟩,Z3764⟩,⟨⟨(R Z754 u111 111),Z4998,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1854 68),Z5791,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z7353 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4522 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),Z5163,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z6738 u94 94),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7676,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z440,(R Z4746 u78 78),Z440,Z440⟩,⟨(R Z1336 u94 94),(R (R Z5463 u91 91) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2380,Z6915,Z2380,Z2380⟩,Z3550⟩,⟨⟨(R Z649 u78 78),(R Z4864 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u87 Z1599 87),Z5698,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2699,(R Z7135 u94 94),Z2699,Z2699⟩,Z3835⟩,⟨⟨(R u65 Z851 65),Z5021,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u103 103),(R Z5836 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2897,Z7405,Z2897,Z2897⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4282,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z956 87),Z5080,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1968,Z6316,Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z7446 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4576,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5355,Z1182,Z1182⟩,⟨Z2189,Z6782,Z2189,Z2189⟩,⟨Z3317,(R Z7787 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z526,(R (R Z4788 u78 78) u103 103),Z526,Z526⟩,⟨(R Z1415 u32 32),Z5530,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2415 47),(R Z6992 u94 94),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3620⟩,⟨⟨(R u47 Z709 47),(R Z4903 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u114 Z1746 114),(R Z5728 u103 103),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u117 Z2744 117),Z7200,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4350 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5111,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2035 48),(R Z6544 u94 94),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2982 121),(R Z7475 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4620,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),Z5386,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2241 u111 111),(R Z6829 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3417⟩,⟨⟨(R u4 Z564 4),(R (R Z4812 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),(R Z5556 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7068,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3715⟩,⟨⟨(R u47 Z725 47),(R Z4962 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1825 4),(R Z5758 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7297 u94 94),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4416,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1087,(R Z5147 u103 103),Z1087,Z1087⟩,⟨(R u121 Z2112 121),Z6713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3072,(R Z7633 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z392 1),Z4729,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5445 u91 91),Z1305,Z1305⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6891 u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3491⟩,⟨⟨Z609,(R Z4847 u78 78),Z609,Z609⟩,⟨Z1569,(R Z5659 u103 103),Z1569,Z1569⟩,⟨Z2659,Z7112,Z2659,Z2659⟩,Z3793⟩,⟨⟨Z758,(R Z5003 u103 103),Z758,Z758⟩,⟨(R u68 Z1862 68),Z5795,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7366 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4539 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1160 87),Z5186,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2161 u46 46),Z6743,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3180 u64 64),(R (R Z7693 u46 46) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z462,(R Z4750 u78 78),Z462,Z462⟩,⟨(R Z1340 u94 94),(R Z5476 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6928 u46 46),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3572⟩,⟨⟨Z654,(R Z4868 u78 78),Z654,Z654⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5706 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2721 53),(R Z7159 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3858⟩,⟨⟨(R Z887 u50 50),Z5027,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1946 u46 46),(R Z5870 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2905 128),Z7421,(R u128 Z2905 128),(R u128 Z2905 128)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26464 ok26464)
