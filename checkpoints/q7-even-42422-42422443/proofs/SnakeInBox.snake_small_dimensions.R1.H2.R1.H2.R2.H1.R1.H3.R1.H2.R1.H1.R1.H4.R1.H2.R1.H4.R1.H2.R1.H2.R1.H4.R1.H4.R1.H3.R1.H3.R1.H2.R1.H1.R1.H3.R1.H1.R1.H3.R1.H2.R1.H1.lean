import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s22812 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136353267253326) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 6789122473134578204686) (lf 34637770711055) (lf 34637770711055)) (node (lf 6376054855) (lf 1153030369009254462) (lf 6376054855) (lf 6376054855)) (lf 17249050873)) (node (node (lf 1140973581) (lf 1022431474555158548) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1153025968144105492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1859747) (lf 3359035)) (node (node (lf 10404369013426299748362) (lf 1130517866820010022) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1597507) (lf 140749299908634) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 3539325)) (node (node (lf 95668787273890) (lf 8191020978444014092300) (lf 95668787273890) (lf 95668787273890)) (node (lf 13893198019) (lf 6936768496512700645414) (lf 13893198019) (lf 13893198019)) (lf 16980582645) (lf 125356405981236))) (node (node (node (lf 598033) (lf 139654620758136) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 1153024868229808142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798001593970114710) (lf 3260685)) (node (node (lf 11879587985) (lf 140752723296278) (lf 11879587985) (lf 11879587985)) (node (lf 136901614280857) (lf 6936696430122569564182) (lf 136901614280857) (lf 136901614280857)) (lf 1108012517094375590) (lf 3211591)) (node (node (lf 12819030159) (lf 1022424879901212728) (lf 12819030159) (lf 12819030159)) (node (lf 125907840344261) (lf 6789149504627947126816) (lf 125907840344261) (lf 125907840344261)) (lf 16040714415) (lf 113261241024556)) (node (node (lf 11342766245) (lf 1153009474932572172) (lf 11342766245) (lf 11342766245)) (node (lf 14027432077) (lf 1153022671488221232) (lf 14027432077) (lf 14027432077)) (lf 16712130775) (lf 117660227125306))) (node (node (node (lf 13624254603) (lf 1022420478901846028) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 720657306387431444) (lf 11879686289) (lf 11879686289)) (lf 1826911) (lf 3227927)) (node (node (lf 1243022086067363858) (lf 1022408385615937568) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1126004373065261234) (lf 7231970436092025864214) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 614443) (lf 3375457)) (node (node (lf 11476967587) (lf 1022424880303865918) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 7674692299359418548256) (lf 118211393151171) (lf 118211393151171)) (lf 958547) (lf 102266258800686)) (node (node (lf 12550791339) (lf 7305739392490930634764) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 1153043562209460272) (lf 131405666967695) (lf 131405666967695)) (lf 1040507) (lf 125358150811726))) (node (node (node (lf 112711552868493) (lf 1022421578547707918) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661720085) (lf 8191102047635353419796) (lf 33538661720085) (lf 33538661720085)) (lf 17114587355) (lf 3309861)) (node (node (lf 2214797333) (lf 1022408385884373028) (lf 2214797333) (lf 2214797333)) (node (lf 16980091067) (lf 87967909806106) (lf 16980091067) (lf 16980091067)) (lf 1941613) (lf 3359091)) (node (node (lf 99517413531813) (lf 1130525566220091472) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 6789194542823244169252) (lf 7047028805) (lf 7047028805)) (lf 2023635) (lf 139649654702126)) (node (node (lf 97318390243469) (lf 6493920524759159963662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 7305766440476973973564) (lf 14027448521) (lf 14027448521)) (lf 14093884496544902529118) (lf 138552827412566)))) (node (node (node (node (lf 548883) (lf 9371909873022863589454) (lf 548883) (lf 548883)) (node (lf 97318524510375) (lf 1153011674090078222) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976631495) (lf 1153030369411907652) (lf 122609976631495) (lf 122609976631495)) (lf 3416479)) (node (node (lf 2214731789) (lf 140752723279892) (lf 2214731789) (lf 2214731789)) (node (lf 4228325415) (lf 140747421319188) (lf 4228325415) (lf 4228325415)) (lf 107598678076771388835266596) (lf 3506491)) (node (node (lf 1319053) (lf 1022418282294476848) (lf 1319053) (lf 1319053)) (node (lf 14161584323) (lf 936852081955274778) (lf 14161584323) (lf 14161584323)) (lf 8523735119) (lf 3441023)) (node (node (lf 126455515504802) (lf 7010438364923710062604) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504331) (lf 6936804525309719674918) (lf 14698504331) (lf 14698504331)) (lf 16980549813) (lf 8486529193584326639668))) (node (node (node (lf 1384593) (lf 8486529214475047567450) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 1153025967741452302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1549304248285069336) (lf 3211535)) (node (node (lf 1543675923) (lf 124805710135322) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424494424216) (lf 7231862349700968775702) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66527500738601) (lf 3457357)) (node (node (lf 104464343285902) (lf 124806918635576) (lf 104464343285902) (lf 104464343285902)) (node (lf 125358017388738) (lf 6789194540624220913696) (lf 125358017388738) (lf 125358017388738)) (lf 17248919761) (lf 125355869110316)) (node (node (lf 12416524453) (lf 1153011673955860492) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 7674692308155511570480) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 9298140900131284402234))) (node (node (node (lf 1155085) (lf 1022431474018287628) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 140747420680212) (lf 3959857203) (lf 3959857203)) (lf 6376054863) (lf 3162395)) (node (node (lf 12147957909) (lf 1022420480244023328) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1153024868766679062) (lf 1548349) (lf 1548349)) (lf 2056429) (lf 3424613)) (node (node (lf 12013887651) (lf 1130525565012131902) (lf 12013887651) (lf 12013887651)) (node (lf 963883583378350274) (lf 7674701306558673305632) (lf 963883583378350274) (lf 963883583378350274)) (lf 974899) (lf 117659421818926)) (node (node (lf 6862972516324592599178) (lf 7674692288364302270476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 7674692312553558081592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2089211) (lf 139651802185806))) (node (node (node (lf 1215997189231337482) (lf 1130517865209397262) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 103916265447603) (lf 1153018271562596372) (lf 103916265447603) (lf 103916265447603)) (lf 17114587343) (lf 3440943)) (node (node (lf 270361) (lf 1022421580024102948) (lf 270361) (lf 270361)) (node (lf 16980091053) (lf 882795691481792538) (lf 16980091053) (lf 16980091053)) (lf 8389501005) (lf 3252619)) (node (node (lf 810742502202319010) (lf 124809468772446) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490512069) (lf 8191147092427720228900) (lf 13490512069) (lf 13490512069)) (lf 2056371) (lf 1474612)) (node (node (lf 103915460010125) (lf 675618011176157198) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 1153025970828460092) (lf 941365585509941392) (lf 941365585509941392)) (lf 115457101795695841518534718) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 126458199326806) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 7674638246268285353998) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976533143) (lf 1153035867104346182) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 5436088337) (lf 1022413882503069718) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544570687526) (lf 792716001010728982) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 9003074083391570215076) (lf 3277117)) (node (node (lf 1548429) (lf 1022425978875985968) (lf 1548429) (lf 1548429)) (node (lf 8338874188302428700867) (lf 140750239547418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2089199) (lf 95669054717996)) (node (node (lf 3825541159) (lf 999876089398640652) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 7305757421183091310630) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523800679) (lf 117660227125306))) (node (node (node (lf 1646761) (lf 1022398488668962828) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 1153043559927758862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967070931) (lf 3178773)) (node (node (lf 12013707411) (lf 124807723647002) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 6936723451720333836310) (lf 34638710399003) (lf 34638710399003)) (lf 909421) (lf 3211609)) (node (node (lf 122058542596238) (lf 1022425979681292348) (lf 122058542596238) (lf 122058542596238)) (node (lf 56630687948871) (lf 8191147090228696973344) (lf 56630687948871) (lf 56630687948871)) (lf 140753462198480) (lf 139649520484396)) (node (node (lf 3154485291) (lf 7305658327697637818380) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 8191210149419573297200) (lf 52232104501263) (lf 52232104501263)) (lf 141303956283577) (lf 1671244))) (node (node (node (lf 9887797121270329483274) (lf 140752723214348) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12148170899) (lf 8191075026037589147668) (lf 12148170899) (lf 12148170899)) (lf 69825364451415) (lf 3178785)) (node (node (lf 14429659287) (lf 1022425977802244128) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810925) (lf 936831192845123606) (lf 68723570810925) (lf 68723570810925)) (lf 2056431) (lf 3228009)) (node (node (lf 10773132750418941878306) (lf 1022439174357893188) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575865442498) (lf 1153030366995988512) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 111830139851395718072385586) (lf 136351119769646)) (node (node (lf 33538393350157) (lf 8191210129628363997196) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 7674701319752812838968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1711436586065756268) (lf 1884262))) (node (node (node (lf 13892722831) (lf 1022407285298987028) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447589) (lf 1153022669609173012) (lf 103916265447589) (lf 103916265447589)) (lf 6376005665) (lf 3260721)) (node (node (lf 12416393367) (lf 1022439172210409508) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 855775192826560538) (lf 8523341883) (lf 8523341883)) (lf 2072813) (lf 3187075)) (node (node (lf 1026919682631073957) (lf 6124958620587021942796) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 7010609514903689986084) (lf 1663051) (lf 1663051)) (lf 9224480056518695862450) (lf 126455917625396)) (node (node (lf 8707655931444491223180) (lf 675618016410648590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 8191291220809935880252) (lf 6107586579) (lf 6107586579)) (lf 9445881521099734106334) (lf 136354877866086)))) (node (node (node (node (lf 1597603) (lf 126459138850916) (lf 1597603) (lf 1597603)) (node (lf 96218744414351) (lf 1153022669206519822) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 140751447851088) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326217)) (node (node (lf 11879456911) (lf 1022431474689376278) (lf 11879456911) (lf 11879456911)) (node (lf 8120639541) (lf 999881586956779542) (lf 8120639541) (lf 8120639541)) (lf 108203214782563297027211302) (lf 3227973)) (node (node (lf 14966595735) (lf 140749300523056) (lf 14966595735) (lf 14966595735)) (node (lf 1459221259681833026) (lf 6125057710773940551712) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16040911055) (lf 8412526040109193527340)) (node (node (lf 7046766629) (lf 6789122472035066576908) (lf 7046766629) (lf 7046766629)) (node (lf 13758980293) (lf 8191246172719034187814) (lf 13758980293) (lf 13758980293)) (lf 974951) (lf 138550948364346))) (node (node (node (lf 1812045835) (lf 1022407284762116108) (lf 1812045835) (lf 1812045835)) (node (lf 11879702701) (lf 7010438369321756573716) (lf 11879702701) (lf 11879702701)) (lf 1794253) (lf 3293461)) (node (node (lf 945853788350218387) (lf 124809468690458) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105016045559979) (lf 1153018271696814102) (lf 105016045559979) (lf 105016045559979)) (lf 909411) (lf 3473755)) (node (node (lf 1319057) (lf 1130525564877914172) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854519879) (lf 7674674284960909033504) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 140753461969072) (lf 125355869110316)) (node (node (lf 11611234467) (lf 7674638245168773726220) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300559) (lf 1153030368069730352) (lf 114912858300559) (lf 114912858300559)) (lf 136905708437688) (lf 138552156323916))) (node (node (node (lf 13758472331) (lf 1130491476929937422) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 7010501419716539875348) (lf 1482805) (lf 1482805)) (lf 140202699612375) (lf 3178789)) (node (node (lf 1677910037) (lf 1130525562998865952) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 828750296124751898) (lf 12685107381) (lf 12685107381)) (lf 1859755) (lf 3391851)) (node (node (lf 125905424130211) (lf 1022439174492110918) (lf 125905424130211) (lf 125905424130211)) (node (lf 598087) (lf 1153043561135718432) (lf 598087) (lf 598087)) (lf 2007251) (lf 8486430111093989425198)) (node (node (lf 103915728511147) (lf 1153035863212032012) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465229) (lf 1153035866164822072) (lf 5436465229) (lf 5436465229)) (lf 14020088513050675347516) (lf 119861129461846))) (node (node (node (lf 113811198697611) (lf 1022420479438716948) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025301) (lf 1153024868632461332) (lf 134702591025301) (lf 134702591025301)) (lf 843875) (lf 3473719)) (node (node (lf 1270046982567772170) (lf 1022418281623388198) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551866543) (lf 846773490995822618) (lf 140200551866543) (lf 140200551866543)) (lf 15906676941) (lf 3416479)) (node (node (lf 6912598055) (lf 7010402336126691033100) (lf 6912598055) (lf 6912598055)) (node (lf 13893214411) (lf 882795693897973796) (lf 13893214411) (lf 13893214411)) (lf 8121131061) (lf 112162266251316)) (node (node (lf 1433647) (lf 855761998686928910) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 140750105673788) (lf 14698569923) (lf 14698569923)) (lf 9408965512754617893054) (lf 136353133035596))))) (node (node (node (node (node (lf 286731) (lf 138552290541646) (lf 286731) (lf 286731)) (node (lf 91277957943850287122169894) (lf 7674566188674247294990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6376054807) (lf 8191291221909447508030) (lf 6376054807) (lf 6376054807)) (lf 141304291885304)) (node (node (lf 2214731791) (lf 1022439171136667668) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 8191291198819703324692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876069) (lf 3391803)) (node (node (lf 10805747853) (lf 1022439172344627238) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 999900278654697498) (lf 4765294659) (lf 4765294659)) (lf 8523735143) (lf 3359103)) (node (node (lf 1035923583082487970) (lf 1153002877862707212) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14698537163) (lf 7305703377987562766374) (lf 14698537163) (lf 14698537163)) (lf 16712114405) (lf 136351522422836))) (node (node (node (lf 335897) (lf 139654889193596) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 7305766415188206534670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 712777) (lf 3293453)) (node (node (lf 14027071633) (lf 140754333909014) (lf 14027071633) (lf 14027071633)) (node (lf 101716906541208) (lf 7231844335302459260950) (lf 101716906541208) (lf 101716906541208)) (lf 66527500755045) (lf 3260743)) (node (node (lf 14966513807) (lf 1022431476971077688) (lf 14966513807) (lf 14966513807)) (node (lf 112163609419970) (lf 8191102054232423186464) (lf 112163609419970) (lf 112163609419970)) (lf 17248936145) (lf 1409068)) (node (node (lf 11879653543) (lf 7010501415318493364236) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 7010609521500759752752) (lf 130306155323533) (lf 130306155323533)) (lf 17114783975) (lf 138550948364346))) (node (node (node (lf 11476787339) (lf 1022421578413490188) (lf 11476787339) (lf 11476787339)) (node (lf 797232803100295312) (lf 738671705165348884) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376087639) (lf 3277079)) (node (node (lf 151736094490645) (lf 1130494776672829472) (lf 151736094490645) (lf 151736094490645)) (node (lf 1126004373065261226) (lf 7305757412386998288406) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 109412288176133264657432618) (lf 3408225)) (node (node (lf 12013838499) (lf 1022431477373730878) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8191201133424225517600) (lf 127007486173379) (lf 127007486173379)) (lf 958515) (lf 8043618181331607306286)) (node (node (lf 11745452171) (lf 8191183108030599725068) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 140749300367408) (lf 113813078204559) (lf 113813078204559)) (lf 1007707) (lf 126457662455886))) (node (node (node (lf 13758734477) (lf 1022424877082640398) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 1153012774004375572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699579599) (lf 3227943)) (node (node (lf 3825410069) (lf 1022413883442593828) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 140748226035738) (lf 12685058221) (lf 12685058221)) (lf 8389501029) (lf 3391859)) (node (node (lf 125905692598437) (lf 124808529248336) (lf 125905692598437) (lf 125905692598437)) (node (lf 663625) (lf 6936768495413189017636) (lf 663625) (lf 663625)) (lf 2023603) (lf 102266661453876)) (node (node (lf 103915728511117) (lf 7010429358823966933006) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448465) (lf 7674701321951836094524) (lf 14027448465) (lf 14027448465)) (lf 14093884496544902529086) (lf 139652339056726)))) (node (node (node (node (lf 548899) (lf 9298140911126400680014) (lf 548899) (lf 548899)) (node (lf 105015240155307) (lf 6936723447322287325198) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631447) (lf 936856481612562500) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 3288473613) (lf 124804636295190) (lf 3288473613) (lf 3288473613)) (node (lf 4228325399) (lf 720658405899059222) (lf 4228325399) (lf 4228325399)) (lf 1099008066820260036) (lf 3522875)) (node (node (lf 1548449) (lf 1022420481317765168) (lf 1548449) (lf 1548449)) (node (lf 13624729795) (lf 999902477677985818) (lf 13624729795) (lf 13624729795)) (lf 8523735087) (lf 3473791)) (node (node (lf 1384489) (lf 7305586270103599759372) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 828753597881057318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16443547829) (lf 112162668904506))) (node (node (node (lf 1646737) (lf 9372081016405773746266) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 1153029266276384782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1794139) (lf 3244303)) (node (node (lf 1812111379) (lf 124806381305882) (lf 1812111379) (lf 1812111379)) (node (lf 136351858360472) (lf 7674584207470803320854) (lf 136351858360472) (lf 136351858360472)) (lf 108807751456828358694338600) (lf 3457359)) (node (node (lf 122056529330318) (lf 140752723574840) (lf 122056529330318) (lf 122056529330318)) (node (lf 125358017413317) (lf 6936768493214165762080) (lf 125358017413317) (lf 125358017413317)) (lf 17248919729) (lf 126455380754476)) (node (node (lf 12416589993) (lf 6494001588452941152268) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784583) (lf 8191201142220318539824) (lf 52232238784583) (lf 52232238784583)) (lf 8121032761) (lf 9371927876426256826426))) (node (node (node (lf 42334217707533) (lf 1022439170599796748) (lf 42334217707533) (lf 42334217707533)) (node (lf 483379) (lf 6789122476433113088020) (lf 483379) (lf 483379)) (lf 8523604055) (lf 3195163)) (node (node (lf 98966248267922) (lf 1022421579755667488) (lf 98966248267922) (lf 98966248267922)) (node (lf 33539064504365) (lf 8191210135125922136086) (lf 33539064504365) (lf 33539064504365)) (lf 1941707) (lf 3457381)) (node (node (lf 8338730055520019054755) (lf 124807321288766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278210) (lf 8191210140623480274976) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 811091) (lf 119858445107246)) (node (node (lf 1417261) (lf 8191201122429109239820) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 8191201146618365050936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056411) (lf 1753174))) (node (node (node (lf 1216014781417381898) (lf 1022439170734014478) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 101716973740197) (lf 6936804515414115024916) (lf 101716973740197) (lf 101716973740197)) (lf 1144036915530088654) (lf 3457327)) (node (node (lf 466969) (lf 1022424878559035428) (lf 466969) (lf 466969)) (node (lf 1135011022429913260) (lf 140748494503962) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 8389500973) (lf 3408249)) (node (node (lf 1026915284316102818) (lf 140752723886174) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399367) (lf 792723701350400036) (lf 14027399367) (lf 14027399367)) (lf 1859795) (lf 117659824472116)) (node (node (lf 130303739076749) (lf 6051207674188580175886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 882808888037507132) (lf 1728595) (lf 1728595)) (lf 141304358953151) (lf 139652607492186)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 8191147080333092323342) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653068439) (lf 1153043563685855302) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 5436219409) (lf 1022418280549646358) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544570687510) (lf 846759197344481302) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1892455) (lf 3309885)) (node (node (lf 103364831641740) (lf 1022431476434206768) (lf 103364831641740) (lf 103364831641740)) (node (lf 1613893) (lf 114356189265946) (lf 1613893) (lf 1613893)) (lf 1958095) (lf 95669054717996)) (node (node (lf 7046766631) (lf 140746883809292) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 1153024869840420902) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800663) (lf 119859250413626))) (node (node (node (lf 109962438312080) (lf 1022399588180606988) (lf 109962438312080) (lf 109962438312080)) (node (lf 11215841098488869093392) (lf 140747018665998) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967070923) (lf 3195157)) (node (node (lf 14161191059) (lf 124807857881114) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 747680008495218710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 893027) (lf 3359067)) (node (node (lf 1318945) (lf 1022431477239513148) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 792721502327144480) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 140753462198448) (lf 9150503889449974857772)) (node (node (lf 3959791659) (lf 1153012773467504652) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 1153025970023153712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140754200477940) (lf 125358016593996))) (node (node (node (lf 1207006484530044938) (lf 140754333827084) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12550824099) (lf 720657311219318804) (lf 12550824099) (lf 12550824099)) (lf 69825364451407) (lf 3211553)) (node (node (lf 14429642899) (lf 1022431475360464928) (lf 14429642899) (lf 14429642899)) (node (lf 1423171021246464044) (lf 1153035863883120662) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1958091) (lf 3260777)) (node (node (lf 10773348923201055662114) (lf 124807723941956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1646665) (lf 936836690403262496) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 138550143057966)) (node (node (lf 33538124849165) (lf 1153025967607234572) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 8191210153817619808312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020088513050675347516) (lf 2031736))) (node (node (node (lf 113811198713999) (lf 1022408384810631188) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447573) (lf 7010609506107596963860) (lf 103916265447573) (lf 103916265447573)) (lf 663585) (lf 3309873)) (node (node (lf 12416393365) (lf 124805576458276) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 999890383049900058) (lf 69823216705583) (lf 69823216705583)) (lf 1941709) (lf 3219847)) (node (node (lf 1368103) (lf 6493893502061884063756) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8191201135623248773156) (lf 5302231115) (lf 5302231115)) (lf 2007157) (lf 136351522422836)) (node (node (lf 8707709976289488486540) (lf 1153003977508569102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1153035866433257532) (lf 14698602707) (lf 14698602707)) (lf 9445881521099734106302) (lf 138553901154406)))) (node (node (node (node (lf 106663500726410) (lf 138553901154406) (lf 106663500726410) (lf 106663500726410)) (node (lf 105015105904783) (lf 7010609502809062080526) (lf 105015105904783) (lf 105015105904783)) (lf 1108007568553951382) (lf 3178765)) (node (node (lf 14026940559) (lf 1130517865746268182) (lf 14026940559) (lf 14026940559)) (node (lf 8120639513) (lf 140747554897942) (lf 8120639513) (lf 8120639513)) (lf 131407143297191) (lf 3260741)) (node (node (lf 12819112079) (lf 140754334122032) (lf 12819112079) (lf 12819112079)) (node (lf 1459221259950293061) (lf 6493992592248802672672) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16040911023) (lf 8486313016404165951532)) (node (node (lf 3825606697) (lf 6936696424625011425292) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1153043561538371622) (lf 112713566560397) (lf 112713566560397)) (lf 974935) (lf 139650460008506))) (node (node (node (lf 1812062219) (lf 1022408384273760268) (lf 1812062219) (lf 1812062219)) (node (lf 11879702697) (lf 7231799298206673846292) (lf 11879702697) (lf 11879702697)) (lf 2072795) (lf 3326229)) (node (node (lf 1220629) (lf 138003608223770) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 6936804516513626652694) (lf 103916399648939) (lf 103916399648939)) (lf 909387) (lf 3490139)) (node (node (lf 1335331) (lf 124807187071036) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 8191183119025716002848) (lf 118211393167559) (lf 118211393167559)) (lf 140753327751344) (lf 126455380754476)) (node (node (lf 12550774955) (lf 8191147079233580695564) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945543) (lf 8191291214212866113584) (lf 122609573945543) (lf 122609573945543)) (lf 140754200477880) (lf 1687630))) (node (node (node (lf 112711552835723) (lf 1022413881966198798) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 6494001592850987663380) (lf 33538930286629) (lf 33538930286629)) (lf 14967070935) (lf 3195173)) (node (node (lf 2214797335) (lf 124805308022816) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 846764694902669338) (lf 139100906021045) (lf 139100906021045)) (lf 2056395) (lf 3457387)) (node (node (lf 99517413499043) (lf 124807858159686) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 140748226625568) (lf 7047028807) (lf 7047028807)) (lf 2007219) (lf 117659421818926)) (node (node (lf 97318390292621) (lf 1153043559793541132) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1153043562746331192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249050813) (lf 125358687682646))) (node (node (node (lf 13892968591) (lf 1022421578950361108) (lf 13892968591) (lf 13892968591)) (node (lf 103915996881045) (lf 7674701299961603538964) (lf 103915996881045) (lf 103915996881045)) (lf 1876195) (lf 3227961)) (node (node (lf 1270064574753816586) (lf 1022420480646676518) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 855780690384781338) (lf 17114325179) (lf 17114325179)) (lf 15906676909) (lf 3441021)) (node (node (lf 10847144907794660253730) (lf 8190993956846249820172) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13758980291) (lf 936838889426518052) (lf 13758980291) (lf 13758980291)) (lf 8389566565) (lf 113261777895476)) (node (node (lf 34637904994343) (lf 999877188910268430) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569875) (lf 1153029269497610302) (lf 14698569875) (lf 14698569875)) (lf 141304359002361) (lf 9150621000632472748108))))) (node (node (node (node (node (lf 548875) (lf 8043744299713359953998) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169870) (lf 8191075022739054264334) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839052823) (lf 1153035866567475262) (lf 5839052823) (lf 5839052823)) (lf 3195139)) (node (node (lf 3288473615) (lf 1130525562193559572) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 1153035863748902932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 57731139018789) (lf 3440955)) (node (node (lf 1319061) (lf 124805710676006) (lf 1319061) (lf 1319061)) (node (lf 13356277955) (lf 140749836845082) (lf 13356277955) (lf 13356277955)) (lf 7449927759) (lf 3383707)) (node (node (lf 126455112851618) (lf 5903633720499123699724) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893197963) (lf 792724800862027814) (lf 13893197963) (lf 13893197963)) (lf 16712114357) (lf 9150548929844295155764))) (node (node (node (lf 1188989886728962064) (lf 9371927891819419615318) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 8781442908838841073806) (lf 7674701296663068655630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 991319) (lf 3326221)) (node (node (lf 14027202705) (lf 124805307432986) (lf 14027202705) (lf 14027202705)) (node (lf 136351858458792) (lf 720658410730946582) (lf 136351858458792) (lf 136351858458792)) (lf 57731273498697) (lf 3293511)) (node (node (lf 14966841495) (lf 1130517868027969592) (lf 14966841495) (lf 14966841495)) (node (lf 1026932878649893058) (lf 747685506053357600) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 17248936113) (lf 117659287601196)) (node (node (lf 12416524455) (lf 7231862344203410636812) (lf 12416524455) (lf 12416524455)) (node (lf 13758931085) (lf 7231970450385677025328) (lf 13758931085) (lf 13758931085)) (lf 17114783959) (lf 139650460008506))) (node (node (node (lf 13624270987) (lf 1022424876948422668) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 855765297221812244) (lf 1466419) (lf 1466419)) (lf 6376087631) (lf 3293463)) (node (node (lf 10268876947) (lf 1022413883174158368) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486450858) (lf 7674692293861860409366) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1958125) (lf 3490145)) (node (node (lf 11476983971) (lf 1130517868430622782) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 846764697855688736) (lf 127008023044291) (lf 127008023044291)) (lf 974947) (lf 112161863598126)) (node (node (lf 12550758563) (lf 1153022669072302092) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 7010609525898806263864) (lf 122609439662223) (lf 122609439662223)) (lf 1007675) (lf 136353267253326))) (node (node (node (lf 918828891648401546) (lf 1022425976594284558) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 6936768486617095995412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14967038159) (lf 3309863)) (node (node (lf 204821) (lf 1022418281489170468) (lf 204821) (lf 204821)) (node (lf 139100905971885) (lf 792723697592205338) (lf 139100905971885) (lf 139100905971885)) (lf 7315693645) (lf 3424627)) (node (node (lf 125906229469349) (lf 138002668781648) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 7010555471708161441828) (lf 7047094345) (lf 7047094345)) (lf 2056419) (lf 102266661453876)) (node (node (lf 130304812916909) (lf 8191020979543525720078) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432137) (lf 8191210156016643063868) (lf 14027432137) (lf 14027432137)) (lf 14093884496544902398014) (lf 126458467762266)))) (node (node (node (node (lf 1161964990027153418) (lf 9371927887421373104206) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318524510351) (lf 1153012773601722382) (lf 97318524510351) (lf 97318524510351)) (node (lf 118211661586583) (lf 1153043563551637572) (lf 118211661586583) (lf 118211661586583)) (lf 3383707)) (node (node (lf 5435957261) (lf 1022405086409916438) (lf 5435957261) (lf 5435957261)) (node (lf 3825524759) (lf 738672804676976662) (lf 3825524759) (lf 3825524759)) (lf 1099008066820260004) (lf 3195197)) (node (node (lf 1220749) (lf 1130506872374657072) (lf 1220749) (lf 1220749)) (node (lf 14161600707) (lf 140750105313306) (lf 14161600707) (lf 14161600707)) (lf 7449731119) (lf 3506559)) (node (node (lf 2751782949) (lf 1153003977374351372) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1153022670817132582) (lf 1679437) (lf 1679437)) (lf 8121147495) (lf 113262180548666))) (node (node (node (lf 1384601) (lf 9371981942711529554020) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 1153030365788028942) (lf 1450033) (lf 1450033)) (lf 12765696389844703002698) (lf 3260687)) (node (node (lf 1812127763) (lf 124807186710554) (lf 1812127763) (lf 1812127763)) (node (lf 1116994424494424216) (lf 1153011674626949142) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 13282196222757367775272) (lf 3342673)) (node (node (lf 122058542678166) (lf 1130507972691607612) (lf 122058542678166) (lf 122058542678166)) (node (lf 1630279) (lf 7231916398394055458848) (lf 1630279) (lf 1630279)) (lf 15906513073) (lf 136350985551916)) (node (node (lf 828759099802173604) (lf 6936723446222775697420) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535523106831) (lf 846773493948710960) (lf 44535523106831) (lf 44535523106831)) (lf 13872496543863466164280) (lf 9298185936127558189114))) (node (node (node (lf 1206988890464952330) (lf 1130525561656688652) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12550840499) (lf 6936696429023057936404) (lf 12550840499) (lf 12550840499)) (lf 8523604047) (lf 3244315)) (node (node (lf 1237015) (lf 1130507970812559392) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1153025968278323222) (lf 68723570860085) (lf 68723570860085)) (lf 1941675) (lf 3424615)) (node (node (lf 1351717) (lf 1022425980218163268) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 1153025968949411872) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 811059) (lf 125356003328046)) (node (node (lf 33538393350181) (lf 1153024868095590412) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 846777891995222072) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056379) (lf 1785946))) (node (node (node (lf 1216014783430656015) (lf 140752723230734) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101716973740181) (lf 7010591491709087449108) (lf 101716973740181) (lf 101716973740181)) (lf 778321) (lf 3211569)) (node (node (lf 10268893333) (lf 1022425978070679588) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 792724797103849498) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 3424633)) (node (node (lf 1026919682362613922) (lf 17181728872) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027399365) (lf 1153018272636338212) (lf 14027399365) (lf 14027399365)) (lf 1859763) (lf 119858847760436)) (node (node (lf 6936768500368374268044) (lf 7010438366023221690382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1153029269363392572) (lf 6107619411) (lf 6107619411)) (lf 141304358756543) (lf 126459138850916)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 1153018271159943182) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804116066455) (lf 140750776762438) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 9731956877) (lf 1022424877619511318) (lf 9731956877) (lf 9731956877)) (node (lf 11437512784544167936022) (lf 855766396733440022) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 57731273252903) (lf 3350935)) (node (node (lf 10805764239) (lf 124806381764656) (lf 10805764239) (lf 10805764239)) (node (lf 1459208065542299714) (lf 140751447654426) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1958063) (lf 98967589650476)) (node (node (lf 3288670245) (lf 6051252709085342334988) (lf 3288670245) (lf 3288670245)) (node (lf 14027432139) (lf 8191210143922015158310) (lf 14027432139) (lf 14027432139)) (lf 1040503) (lf 126456320278586))) (node (node (node (lf 1138699) (lf 124803965206540) (lf 1138699) (lf 1138699)) (node (lf 1369121227842846736) (lf 5903633724897170210836) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 14698569931) (lf 3227925)) (node (node (lf 12013723795) (lf 124808529051674) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 6936768487716607623190) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 893003) (lf 3391835)) (node (node (lf 158331889188880) (lf 1130517868296405052) (lf 158331889188880) (lf 158331889188880)) (node (lf 12027736546106405347394) (lf 1153018272367902752) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 130857723101360) (lf 9371864818334892130348)) (node (node (lf 3959808043) (lf 6936768482219049484300) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 7674728336952530599984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153058410315284664) (lf 126457528238156))) (node (node (node (lf 1207006484530069517) (lf 124804099424270) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12550824083) (lf 1153009475469443092) (lf 12550824083) (lf 12550824083)) (lf 69825364418639) (lf 3244321)) (node (node (lf 117657945956498) (lf 1130517866417356832) (lf 117657945956498) (lf 117657945956498)) (node (lf 1423205656064065580) (lf 1153043560464629782) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1958059) (lf 3309929)) (node (node (lf 10773348927599102173218) (lf 140752723673156) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4899528773) (lf 1153035864554209312) (lf 4899528773) (lf 4899528773)) (lf 2056437) (lf 139649654702126)) (node (node (lf 59927477723173) (lf 1153029266142167052) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 1153025970560024632) (lf 1712209) (lf 1712209)) (lf 1711436586065756220) (lf 2064508))) (node (node (node (lf 11745222795) (lf 1022413882368851988) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 7674692292762348781588) (lf 101716973625493) (lf 101716973625493)) (lf 193520355377184) (lf 3424565)) (node (node (lf 12416458905) (lf 140752723410980) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 91266444738586) (lf 8523341871) (lf 8523341871)) (lf 1941677) (lf 3375485)) (node (node (lf 3154452519) (lf 6789041407241773760524) (lf 3154452519) (lf 3154452519)) (node (lf 6107537483) (lf 1153024869706203172) (lf 6107537483) (lf 6107537483)) (lf 8389599349) (lf 138550545711156)) (node (node (lf 8707709974640019669132) (lf 747675606019424270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 999902478349353020) (lf 14430134467) (lf 14430134467)) (lf 9445881521099733975230) (lf 138555109113976)))) (node (node (node (node (lf 204817) (lf 139653412798566) (lf 204817) (lf 204817)) (node (lf 105015105872015) (lf 8191201123528620867598) (lf 105015105872015) (lf 105015105872015)) (lf 1108003719927611542) (lf 3195149)) (node (node (lf 11879456909) (lf 1022439171270885398) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 6051252714582900473878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1108016365720846534) (lf 3342661)) (node (node (lf 14966595727) (lf 1022420481854636088) (lf 14966595727) (lf 14966595727)) (node (lf 112713432342723) (lf 6936714450018637217824) (lf 112713432342723) (lf 112713432342723)) (lf 17114718415) (lf 102266124582956)) (node (node (lf 7046832169) (lf 7674566187574735667212) (lf 7046832169) (lf 7046832169)) (node (lf 14027432133) (lf 6936804530807277813808) (lf 14027432133) (lf 14027432133)) (lf 17114800375) (lf 113262180548666))) (node (node (node (lf 9597722763) (lf 1022413881831981068) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 8191029990041315360788) (lf 11879702673) (lf 11879702673)) (lf 2072781) (lf 3162391)) (node (node (lf 1243022086067363858) (lf 17181728794) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 105015911276715) (lf 1153022669743390742) (lf 105015911276715) (lf 105015911276715)) (lf 909355) (lf 3539291)) (node (node (lf 2617548835) (lf 140752723607612) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1153022670414479392) (lf 127007486189767) (lf 127007486189767)) (lf 974965) (lf 136350985551916)) (node (node (lf 11611234443) (lf 792710507210866700) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 936845486496284720) (lf 114912858267791) (lf 114912858267791)) (lf 140754200461496) (lf 117661569302606))) (node (node (node (lf 11611021453) (lf 1022418280012775438) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 6936723450620822208532) (lf 33538930286613) (lf 33538930286613)) (lf 140202699612367) (lf 3227941)) (node (node (lf 3825410071) (lf 137999447556128) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 882793492458504218) (lf 12685107373) (lf 12685107373)) (lf 1663147) (lf 3285391)) (node (node (lf 125905692565667) (lf 140752723689542) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 6494001601647080685604) (lf 5436416069) (lf 5436416069)) (lf 2056439) (lf 126455514972206)) (node (node (lf 95119232770189) (lf 140746884448268) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 140749837238328) (lf 14027448525) (lf 14027448525)) (lf 9445872513900345131196) (lf 126458199326806))) (node (node (node (lf 927837190414786698) (lf 1022424877485293588) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 6936804533563976614036) (lf 8191210134026410508308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1892579) (lf 3277113)) (node (node (lf 1270064576834265106) (lf 1022424878693253158) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325167) (lf 882802288551657498) (lf 17114325167) (lf 17114325167)) (lf 16980484269) (lf 3473789)) (node (node (lf 127005338443943) (lf 1152999579327774732) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 1153035864822644772) (lf 14698520779) (lf 14698520779)) (lf 8389566517) (lf 117659824472116)) (node (node (lf 26941189316623) (lf 140747018027022) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 7674737351848366751806) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249067261) (lf 117661569302606))))) (node (node (node (node (node (lf 286739) (lf 8412679181188222074958) (lf 286739) (lf 286739)) (node (lf 91277957943849737030778894) (lf 1153009475066789902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 1153043563148984382) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 5435957263) (lf 124804502716436) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 1153043560330412052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 107598678076773038304280612) (lf 3473723)) (node (node (lf 12684894349) (lf 140752723427366) (lf 12684894349) (lf 12684894349)) (node (lf 13624713411) (lf 855787287454646298) (lf 13624713411) (lf 13624713411)) (lf 7449927727) (lf 3408255)) (node (node (lf 126455515512999) (lf 6936651388628737638412) (lf 126455515512999) (lf 126455515512999)) (node (lf 14698504387) (lf 1153018272770555942) (lf 14698504387) (lf 14698504387)) (lf 16980549861) (lf 8412697181293080428596))) (node (node (node (lf 1253521) (lf 8486529212276024311894) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 8191210130727875624974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 991305) (lf 3162383)) (node (node (lf 1204243) (lf 124805575901210) (lf 1204243) (lf 1204243)) (node (lf 136351858458776) (lf 1153009475603660822) (lf 136351858458776) (lf 136351858458776)) (lf 57731273498665) (lf 3342663)) (node (node (lf 14966841487) (lf 1130525564609478712) (lf 14966841487) (lf 14966841487)) (node (lf 125357748953282) (lf 1153012774809681952) (lf 125357748953282) (lf 125357748953282)) (lf 16040730801) (lf 119858310889516)) (node (node (lf 11879653541) (lf 8191093036038052151308) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 7305757426680649449520) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781975) (lf 9371909862027747311674))) (node (node (node (lf 909820592747806859) (lf 1022425976460066828) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 434227) (lf 999880487445151764) (lf 434227) (lf 434227)) (lf 8523604059) (lf 3326231)) (node (node (lf 12147925139) (lf 1022418281220735008) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078634) (lf 8191201127926667378710) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1941731) (lf 3391845)) (node (node (lf 12013854883) (lf 1022439173955239998) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1153024869437767712) (lf 127008023109831) (lf 127008023109831)) (lf 974931) (lf 1425454)) (node (node (lf 12550758539) (lf 7010609501709550452748) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 7305757431078695960632) (lf 131405532684431) (lf 131405532684431)) (lf 2072827) (lf 138552290541646))) (node (node (node (lf 1171471) (lf 1022431474152505358) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 7010555462912068419604) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 17114587351) (lf 3408175)) (node (node (lf 3825475609) (lf 1022420480512458788) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 855774093314916378) (lf 16980091061) (lf 16980091061)) (lf 7315693613) (lf 3506547)) (node (node (lf 125906229502117) (lf 140752723771472) (lf 125906229502117) (lf 125906229502117)) (node (lf 860233) (lf 7674638258362913259556) (lf 860233) (lf 860233)) (lf 2056403) (lf 113261777895476)) (node (node (lf 130304007577741) (lf 1153002877996924942) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 855787290273235004) (lf 14027432081) (lf 14027432081)) (lf 14093884496544365527102) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 125358687682646) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 6936768483318561112078) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804653068487) (lf 936857581124190278) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 3288604689) (lf 1130491477466808342) (lf 3288604689) (lf 3288604689)) (node (lf 4228177943) (lf 747680004065935382) (lf 4228177943) (lf 4228177943)) (lf 1099004218327990436) (lf 3244349)) (node (node (lf 1548437) (lf 1022424879364341808) (lf 1548437) (lf 1548437)) (node (lf 14161633475) (lf 999903577189629978) (lf 14161633475) (lf 14161633475)) (lf 1958119) (lf 3539327)) (node (node (lf 3288670247) (lf 855760899175301132) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7010609516003201613862) (lf 44535388872717) (lf 44535388872717)) (lf 991351) (lf 1523770))) (node (node (node (lf 1646745) (lf 1022395190134030348) (lf 1646745) (lf 1646745)) (node (lf 26941189365801) (lf 1153035863346249742) (lf 26941189365801) (lf 26941189365801)) (lf 12765696389844702937114) (lf 3326223)) (node (node (lf 10134659219) (lf 124807320944666) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 6494001593950499291158) (lf 1531963) (lf 1531963)) (lf 13282196222757233557544) (lf 3178841)) (node (node (lf 122058542678158) (lf 1022424880169648188) (lf 122058542678158) (lf 122058542678158)) (node (lf 47834058006599) (lf 7674638256163890004000) (lf 47834058006599) (lf 47834058006599)) (lf 17248690353) (lf 138550008840236)) (node (node (lf 1400875) (lf 7010510422517748121612) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 1153024870511509552) (lf 52232238784527) (lf 52232238784527)) (lf 141303956299961) (lf 113263388508236))) (node (node (node (lf 1207006482650996746) (lf 124803965845516) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12148170915) (lf 7674566191972782178324) (lf 12148170915) (lf 12148170915)) (lf 52232909938767) (lf 3277083)) (node (node (lf 1252047977019793426) (lf 1022424878290599968) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 68723570860077) (lf 1153030366324899862) (lf 68723570860077) (lf 68723570860077)) (lf 1958115) (lf 3457383)) (node (node (lf 55528894341157) (lf 1022431477776384068) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865450695) (lf 1153029267484344352) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 679987) (lf 126455514972206)) (node (node (lf 26941055082509) (lf 7674701295563557027852) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 1153024871048380472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2072701) (lf 1867876))) (node (node (node (lf 1216014783430647818) (lf 1022405086275698708) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 99517816152213) (lf 8191183112428646236180) (lf 99517816152213) (lf 99517816152213)) (lf 778273) (lf 3244337)) (node (node (lf 10805780631) (lf 1022431475628900388) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 846767993437601818) (lf 4228341807) (lf 4228341807)) (lf 1941733) (lf 3449251)) (node (node (lf 1026919682631049378) (lf 5903597691702104670220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114362699792580) (lf 828752498369429540) (lf 114362699792580) (lf 114362699792580)) (lf 1728691) (lf 125356405981236)) (node (node (lf 8707709976289488486564) (lf 7305586271203111387150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1153030368875036732) (lf 6107586627) (lf 6107586627)) (lf 140204310257855) (lf 138553766936676)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 8191183109130111352846) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951430) (lf 1153043564356943952) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293449)) (node (node (lf 10805715087) (lf 1022425977131155478) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 882787994900316182) (lf 1515577) (lf 1515577)) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 12819112087) (lf 140749300326448) (lf 12819112087) (lf 12819112087)) (node (lf 11953940561512800755778) (lf 140752387293210) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 17114718439) (lf 98967589650476)) (node (node (lf 3825541157) (lf 6493974566855176880140) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1153025969352065062) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679) (lf 136351925076026))) (node (node (node (lf 1006739467) (lf 1022405085738827788) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227708629008) (lf 6936651393026784149524) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1126021967331868874) (lf 3277077)) (node (node (lf 14161207443) (lf 138002668584986) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 792716004769005590) (lf 105016045559987) (lf 105016045559987)) (lf 892971) (lf 3440987)) (node (node (lf 1319065) (lf 1022439173821022268) (lf 1319065) (lf 1319065)) (node (lf 12027736550504451858498) (lf 6936804522011184791584) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1153052362329948336) (lf 117659287601196)) (node (node (lf 11745468587) (lf 7010555458514021908492) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300615) (lf 1153029268558086192) (lf 114912858300615) (lf 114912858300615)) (lf 1153058410315284664) (lf 136353133035596))) (node (node (node (lf 11610988683) (lf 1022405085873045518) (lf 11610988683) (lf 11610988683)) (node (lf 837768498751226002) (lf 6493992585651732906004) (lf 837768498751226002) (lf 837768498751226002)) (lf 122610245099727) (lf 3277089)) (node (node (lf 1253401) (lf 1022439171941974048) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 738678302235164698) (lf 103916399665325) (lf 103916399665325)) (lf 1859787) (lf 3359083)) (node (node (lf 95119098552483) (lf 1022431477910601798) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416071) (lf 999887085186564128) (lf 5436416071) (lf 5436416071)) (lf 2007267) (lf 113261375242286)) (node (node (lf 97318390292645) (lf 1153030365653811212) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 8191291218610912624696) (lf 44535523156041) (lf 44535523156041)) (lf 1711436586065690684) (lf 2080894))) (node (node (node (lf 13892706443) (lf 1022418280415428628) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025317) (lf 8191201126827155750932) (lf 134702591025317) (lf 134702591025317)) (lf 827491) (lf 3424567)) (node (node (lf 50031738707979) (lf 1022413883576811558) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 140748628738074) (lf 12819325103) (lf 12819325103)) (lf 16980484325) (lf 3391869)) (node (node (lf 3154436131) (lf 6936615359831718608908) (lf 3154436131) (lf 3154436131)) (node (lf 6107553867) (lf 8191210142822503530532) (lf 6107553867) (lf 6107553867)) (lf 8121131109) (lf 139650057355316)) (node (node (lf 8707709976289488437388) (lf 792711602964217870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1153043563014766652) (lf 14430134419) (lf 14430134419)) (lf 9445881521099197104318) (lf 139654889193596)))) (node (node (node (node (lf 335889) (lf 138555109113976) (lf 335889) (lf 335889)) (node (lf 131403384938639) (lf 846754802251038734) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568553853078) (lf 3244301)) (node (node (lf 14026940557) (lf 124804636934166) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280873) (lf 6789122477532624715798) (lf 136901614280873) (lf 136901614280873)) (lf 1108016365720846502) (lf 3162439)) (node (node (lf 14966841505) (lf 1022421581366280248) (lf 14966841505) (lf 14966841505)) (node (lf 125907840311491) (lf 738678306798600224) (lf 125907840311491) (lf 125907840311491)) (lf 17114718383) (lf 112161729380396)) (node (node (lf 7046897705) (lf 720652913172807692) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 828759095439196208) (lf 114912724033677) (lf 114912724033677)) (lf 16712130791) (lf 8043708259921224646714))) (node (node (node (lf 11476770955) (lf 1022418279878557708) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 1153003977911222292) (lf 11879686313) (lf 11879686313)) (lf 16913219788) (lf 3211543)) (node (node (lf 151734215417874) (lf 1022407286104293408) (lf 151734215417874) (lf 151734215417874)) (node (lf 9224227824150620029098) (lf 7010609507207108591638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811051) (lf 3318163)) (node (node (lf 11208532131) (lf 140754334220348) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 7010609512704666730528) (lf 127008023060679) (lf 127008023060679)) (lf 958563) (lf 8412526041208705155118)) (node (node (lf 11745452195) (lf 1153018271025725452) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945487) (lf 1153035865627951152) (lf 122609573945487) (lf 122609573945487)) (lf 1024123) (lf 119860592590926))) (node (node (node (lf 13758505101) (lf 1022420479036063758) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 7010510426915794632724) (lf 31339638464533) (lf 31339638464533)) (lf 14967070927) (lf 3260709)) (node (node (lf 204823) (lf 140752723378208) (lf 204823) (lf 204823)) (node (lf 139100906021037) (lf 891800691847462938) (lf 139100906021037) (lf 139100906021037)) (lf 9224444023323630321834) (lf 3482023)) (node (node (lf 125906229436579) (lf 1022439175163199568) (lf 125906229436579) (lf 125906229436579)) (node (lf 598085) (lf 747687705076613156) (lf 598085) (lf 598085)) (lf 2023651) (lf 138550143057966)) (node (node (lf 103915728511141) (lf 6124985643284297842702) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858316945) (lf 7231979464182001549372) (lf 114912858316945) (lf 114912858316945)) (lf 2089087) (lf 136353804124246))) (node (node (node (lf 1187857) (lf 1022425976996937748) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 855765300040679444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859779) (lf 3309881)) (node (node (lf 1270064576834265098) (lf 1022431475763118118) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 139650796044462) (lf 96764002959386) (lf 139650796044462) (lf 139650796044462)) (lf 15906480301) (lf 3506557)) (node (node (lf 127005338427555) (lf 7010429357724455305228) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 6789194543922755797030) (lf 13758980235) (lf 13758980235)) (lf 7852564533) (lf 119858847760436)) (node (node (lf 34637904994319) (lf 6493974567954688507918) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 8191246185913173721150) (lf 1761367) (lf 1761367)) (lf 17249067257) (lf 126457662455886))))))
set_option maxRecDepth 524288 in
private def p22812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318e0d08c6283d7027c0f545f58b9217d22f9c5c90be517de2e485f68be317242f845f98b9217e2163c5cd058d10de2e58436829712040a5431188fe0c42246c47b0919123e23d848e894311f4250449f88fa127a24ec47d09390afe2e682be8583173416042c38b9a0b0a162c5cd058930ce2df8c32892311ec24845dd8b8e17723d4c5bf0f5120ae2df882a891713bc2454d3583a207344d44d33808a137a698c025017a18cc3084d2f869a11fc18685709a5b15c405c8d249a5713640e381c50ae234a61fa83f70035349e5a3847317e5349626c84d7008e3272691c30b069534862ab855f0b651ea62e185c50f5120ae2e185c11055178e23e85e2972f28a40fe8b969a3f160c2d9480b8b42106420d830d069516f62268447101516ee2dd85530b7934761c28077008d346e2898379079d34665138c03075a2ffa68bc51307ba14da2ecc5bf0bb1125e23c85070b3205e424b45498b7e152268ac5590b6d174e2df85d29a1f11f46874d138b3a33fa688c64901f117562df85d4985f06d46174d0f8b3e33f2686c1d909bd320628785328a93174c64085489a17342c5f346ab8dbe1aaa685c48517bd1a0622885e08bb317643404d098b8a06d417782b29a0f19ac3434c4b98961542682c18d120933e667c80249a07083410982c69a03009467c805499ff14442f94cfd8a1e127a67dc46719a9122e23d858309151b2e36f86ca8c271ba4309802499d3009467481508d931b2437786fa99df03c401946f1841e060a357c6af0c7b1bc431e476381ea33ba371c6f90dc61542336c66d0e3a0b3438a466d859e0b443b146158c2a0092319c6f30c65187630e866d046d33e66788610904b02a40674809888611142238808901b2094224880c900b112c226880481ff03fc30e4cf799e61fda33bc6ef0ced33d62bf86e58dde1b942a846278de2189a679c2f10f3133c6379861c99df02840194ced80ba07ca403c45108a6201a675c02502a633a632d86108c2b185405f86dd0c6d339e2ae85550b651976374865c99cb08e4671c515044d30ae1f9830d06911af616e8c2a8d2f09541298c9e8d171a2c34b86bc99c317242d185170be5337e2e282f10d89321634b868a8d9f1b7c36747038b8a0bc464245e3868e12722a4c7030d0217042f18549056533761f684430859322623c8c8899b7164428185e099b306ac15646498de2192266bc65718ef31dc012467b8dd219ea33fc6bf0cfd1b6e279853089871b6c2614cd58a2217c2669c4f5070632f2668c515044532862d285f08def17342b7825304aa328421b46098c121bda64ac5c306ea13a464a4ccf8382137a666c379199701ec1e7470589fe1c12664c1bb05ba1c1603181f28d671c1435945e78b82179a663c5090bcd331628885f68d8b16542f2460b8c161b1263cc02518f20a7265ac4eb196a1782661c5cd05f617e2660c0710485107e2e68c9a8833107c2b08418997f142c2e0859505ea178a65ec51309bd32ee1c28381003532e62e085d1191a32de2e085910a06178a24cc479093132d664685d6996717f42f94cb183421232657c47d0902060a36bcc250bc1183630686d709851b6626182030db21be43334cad89861bd438286d6995713d462f81ef0472060a35dc60b0d7532a62748ca788a6170465285d10dea183435987031871329622983770a12170429e85410bc2310c21646b58df21ad2651c38919430e1c00d4c9f86fe0dec00d4c4398861ad2366c6cd0e11327623f84810035326e1f9845b086d32662c984550bc11aa636f86a8992f13fc62d4c958e0e182435a87030c1a1bd42e885410859324e2e085e2992311ec2c384f70919323e23d84fb18b5323664087028d9b1bbc3664c8b836a080a153c2a7098532261988498990f018c0fa4c8584960aca2f0c5c10bc1320e3598c818e0a1bd2335c6df0cd531fe33586df0e1531f60c0851b030931ee05780ca98f319f463bc6dd0c2931d6182834a850f068409f816c84fb09f42ad828698e7068c107818098e318cc07fc6f30ca503f607f800101f931be0448134816702cc058857098db007c635c039009931a612682be98cf03cc019449b88fa126c26f4c65827e05ac0b4858b0501318e09f816a98c30c2c1bc834898bf068c0d081ee98bb05140e44c5b8b9a06ec26f4c59800a0c52592cb19164a063458f4b198326066458c4c57831e067459241eb83d60e8c0324c55834a00ca629c37d09bd19b6379866c881f103c204857098a309dc152858302d9313e15582a30b0a0a12081c103020e0a1232dc6f30cb531360d0813f03091a7e378869e8bb3183437a85d88dc3171c27b85870bb912fe62685d90dea183434086e1056612fc2a84c4d896612dc2a882b318971b943778684989314841e94c478b42105a622c7050d01310e3048706983f307c21b4c418682006a61fc3d908e930f60968213025530ee23d848a9873170428483770bc2151c2164c3798421b0261ac5cb07e6115c1c18436986715f427582d10ba530c638386838df21a0a617c249056530b62e086b30d6a183430486f50e0e174425885e0985706ec1614c298b82179438386090d6a0dd42768c270a9610b2613c5c10a1606c42f18c2589861c1c153c6f90db10a96153802d0549308e18283690b060c9a610c7050e05307e1fc8c1d87f6006a60dc30b06a1) (ReplayFast.packedGroup 6 0x37b60d081809bd70ef41a74de9817a00040264de78c96188a6f2c0ab017d378e1ce83229bc3209431f8ddf8c6602fa6eec001009d376e32586389ba300dc6e84dd999e218a26d7c0bd1b5e033a6ebc02707d1375601681b7038605a4128801a9ba301ac6e886289ba702b407d80cf0c8219326e8ccf1009d373e01c804d01f63736324861a9b7f324c618cc31056536ee1c1845f086d31066948dc7082e034c6204db9834e05b26d9c1a902d5325e06d8965015a18ac32080ce98e717342e38c5b8cda1dd439782cb0f3124e601e806480db144c1ee84f300da14d2461c07b05fd103e1f9841a857b12c4649406d8a260f741bc806d079e0f2446184f3035602646db82bd1272137c0dc8c5b18e617ac24f840e92730af42e385c90c050af628983dd06f201b41e788c3035636dc64b82130bfe0bfa107c93908da24d2036c12707ba144c27985350bda230c1bc83cd1b7216c42d7820f057a36cc1bc83cd08ca30bc03683a6857b0de426f820b0579083e0d58d0f041e060417f81450b9a137a6dcc3dd0a2613cc29a88c306f217b430185c703560aac0138c5a963302140418b2e92cb00ec03548dd8122021c4ff48c38abe11f424083dd09e60de428985350356230c6db812700ee04841e48dc7185e36ea461c51307ba13cc29a847d1b6606ac2af847b09020de41e683cf1b7217b41b483a71b82230c2d48dbe91870f741bc8513079a11f42af8db906d20d4c58c83ce911f0d8c4b1486981e60a12036c37907520f3c092811f013a06ac031824303f201b442cc35f06ce0d8c605406d90d211cc44788c310b2237406f8193010e01b2434c8d5120221a44b280e90326020c036cd7100d92c66092811f1632234c47f894f11de258c43380e9032612140418dca963311cc46788db163222fc4468857090a037c0438dcb8c221a342574dc981e20aaa6e3cd29083537162b1856f083536f601382aa881f06ac1bc85c90bda17ac1e78db7081e30bc1d381db09be36e401782aa985f0da4617440f83560de41a0833b006603c420d85590ade15ac6de840f064e0e9a62dc4df04160bfc62d82429b8704f40a84dc183c205aa6dfc43d0c05103e20784df079e076c6db4dbd88f6123420784df0ae205041e780431a5136ee03183a69b6f084c04c8242997315ec65c42bd86f20bfc2e68db71b72137c15e82b91b0e34ba6dcc47f0ad60d3423283cf0242106a6dbc1ab005600bc12182a305af06ec16b8db5849a0b126d9c20f1ad930de2f38c3708e936c627585d69b5f18cc31f4dad8a32137a6d5c58905b609342ee84cd0589363e0e08d8e9b53066463b4da78aea17526d2c6210c6d368e0e082c68d5f1abc2144da189d2175a25dc547097610b26cfc70d0dfe179c2f284b10a7a17426cec5190bc7169c2f14d9b829e15fc2434d998a16179a6cbc5890bb936562c686e49b2706dc0f94d91836e137a6c7c2d918d1363616c8d7a9b1715b41624cbb9976137a6c4c5d1191a17926c3cd2b0589356628c8d589b0b162c61d4d83807a006a6c0c4eb0ba135fe0b3848c9afb05e41014d7b849a0b0261cc50d187135e60e382c29aef12cc2e84d758d1e35ce31a80bc99af335c09a4d718c2618aa6b7c5751a0535b60d281869ad703d41554d69849a0a026a4c2dd1a91359e319860e9acb148426f4d6383760afa6b0c24d0ae1357e271857b0ba135760ad81ee9ab7167c2504d59868e0f226aac5a30a2e17c2616cc2d085a12d425d85d1191a1782250c49d0942131428d8cb11aaa06026abcc8d0ba5355609f848c9aa70c141a44d5181e60a8a6a7c6b5085935362d98585054534de18a869500490c8627c83211875154635d855089ef13dc69b4d4b8aee128c2d64d4983760b126a3c2d9058935160d582a29a87089c11481bf030935060c986129a7f070415f4adf880a2b7a69ec6110cca08d269dc405159934e627585d29a6f161c61d4d1586ea1b7a681c4e90ba132d62ba84e9196a33ee64185d099bb14746504cb587da32ce1ba842c990f069c0b84c5986ee10b211bc6110cca08da628c51d0be130e60d884c28797134c1e54c2f860a0d3260fc5bf196912fe2df84be8ec7172c60f46f983523142229c45318711bce2b08d148ddf173468146ed8b8a30ba374c5c919f51b9e0d587628dbf170c66e46dd81e20a8a36ac4ff190d1b4e2e48cb28d8b170436246d186be31622f2c5c10bc91b1e37c86c6801b1b74006469b8dba1a6a32fc6dd0cbd188636e86208d7f1b7436946718dba19c2316c6dd0c591a8e36e86a28d5b1ba436846998dd21a62331c6e90cc5190637486408c6b1ba431a44c38dbe130a34ec6ef0dd919d637786748d2b1a5434e46a78d2a1ab2349c6950d4d1a3635f86d48ce71afc34946658d7e19ca330c6bf0cc9192e35f86608c0b1bcc30246198de61a3230bc6f30c9515463738550804b186401246118c2e0092307c6110049181e3078024801b181c00646058c0a0032663c5c1198d0ace2e282b2856b171415a45d18b7e17422ebc5bf0bad17a62e085e8885f170c217442d8b8610b2243c477090d122623b84889a2717246894cff8b9233fa67ec47d19f9346e1ee8d1a9a2f13cc68b4cc989fe332235ec5cd0d7933960db8ce4998b17246624cd58b923352650c5c9194132c623d8cb09933142464c4c9b8b96326a634c5cd18d1)) (q (ReplayFast.packedGroup 6 0x1b72347ce9f11ca247413088768c47020c43344a98c021772253c1f51d4607ca18bc0e510dd001e17484fd0aae1774300800685ab0e3c0468054800f001c16a8e8511b50b5627e855705d213642b68109020a07d40f981a71d4635ac140400984ba038c05e400788f613f42ab82e9087a11fc19484d90bba072c2e78c5f000e07d40d38ea3001209d416a893b115a24bc420891d06c2022475280e7033e33e216ac4fd05d2136400381f518be3a8c2e7843d04b211ec23f832903960c5c4588845011200e416a804d0c421a4218bc5cf03960ba462f847b09fa155c2ee84d9000e07d40d38ea3087a002413a825908fe0ca425382d50d221864310865308fa12040e5852f0472060c254831701ce31bc144883a894f173c0e582e918be13f42ab85dd09b2001c0fa8ea30ada352412c85fd0a5e08e416a86910c42129c254c835116a02241c78054894f0bfc7528842862f20fc740808900720142004c25908f611fc194887908fa12040e5852f047234140c18009109e254c4b18089071e129a004ce9301220c5c00488fd1d2a21f2004c091062e0e3c0044317906220ec0708316801302440048831094f01547568622801311f4070800910760c5e0c9868e8013015430f86350d3202f40048d01062e12a425387fa90f311f423d847f065212040e5893b10f224bc420836101c2022429782391266060c1c78dff11f5054605c8c9c800f155c2b682e918be078427e810d050a11f42ee843d09b212040e5823f0a5e32ac00380d701ce03841568876800f11ec23f83291a0a18440038871110e21f44398ceb1101001e23d847f065234143088d670aae15b41428151000d341674c895306ba258a308ce9b1a0a23ca0a8c09111de09843b440078c2231dc32586371cf6098405e800702a139ee6f288a69aeb09846e14d679276239c43c892f11f624cc74d8e9901c233ae242813d012233aa62fc47b09fa0ba421e847f065213640e585cf03e607bc02b810d18be359c75588f701d239ec4948887035235d273dce7b10ee21f443a8e8306c2023c12c868f8c261a3c16a4e7b9aea06a464e89091242029c73d4d7588f612040b68259193a029c6ba4ead8ce60b5262fc4d908fa120462f81849d5724ec485891d115a21e4497819d011e3a0c07080ab06c209646984d678ada11ec2408557052e039c140816d031632740538d671276242c43c892f1cf7023c1b086149acf039c6b38eab04ba21d41b38e7a9d570b54347867b1d5316ac14e4d6781ce24544a98887011e097405e835f1acd35d66ba82d49d4f31dc2d5867d05393a960448c6a9d4711ec2408db89d4304741154e9f9d3e21e412d88709d3f097412f88e69d3b11cc4994869854a21a41554e9b8332064c4704e9986ca0d844a74ce9827a33a2748ce910c1d3a5e044809110913a4e440894f109223fc070836101123a4a74ac0e11d27064c309860f0c3e37a63198de89d2318cc0614e8f874a0ca2746c2751d053a2e23989629d1300f403e48f791ee24540c7890491ef06740c988f691af3a2446b846d11a53a26239846f12bd3a1e017803105593a1623d847d0fa61f3c25187d09d0711ec2408e669d03248c490838f107d39fe24288ce9cfb036c0674e7b811e08da408c47b08fa2044251880e9cf3157c2b5847d08fe107420d83bb069539de4b685ab125539d603883ce9ce711ec23f83268d1b1a34308496792ce11cc46f4e71873a39be1b683249cdb08fc2994e6b851a2232734c09f07d1399e0d4816c9ccb2564202889c9cc717f466a4d7f8b1635fa730c14704ad397e1438e4f1cbb13ec61d4e5b860a0c9a72cc383079d395e20684150ae1395624183269ca706940c24e51815e03b406a4c7b81da31ea727c13f02d139361008b80935b26b414789869c970a1c24f4e4984a6071415f4e47883e0352248c4f9063e1242722c4ff03e92dce4e58b73039e2eaa721c09d014a0e9a720c5af0b6215c218ec4f307ca0c741d34e3f8a5a149c26f4e3d9c760b1a37bc56f0ded38ee26e81c5038e1d8a6acc37907ba35621d9c5fd076505c60d481709c4b343c6408ca10346389271cc62d0c9d14ee2c983ed185914e629d84c50a71320e2e88c8318b138de28e8469198538d622c85f88def10dc1c486f69c670fcc20b4e31868e169c20b46818b261a02717c41f09ba0b1a716cc850e1e324a715c37d193538a62fe85dc9c4f069c1214e25814a090a711cc93097a0aca650c50f0a610ece2888ca086630cc464c84550e161aac1d946ff98b21bae35d86ff0bad1b1e36386ea9c4330846494e1f84a2031c1404e1d83ee07cc0ad81bd0035386e2b085b89aff13ec6bf4e19810604d270bc25f02a136b61a6834918c236b270ac0d51c2702dc05a85709b230de42908d908d27002400083ad00d618be19986930c5d38460df817f0a36088a707c0a90181383626284d3074d382e12782a29c13094c0e282c49c0f0d5418180bf0c760c52702c49502f5380e368804e8c8f09d406543d18d26191a1e5c3cb07a1199628b85f88467184433282329c0311bc59e4d4d806200bc6a682aa9bff064c6804dfd8a3e0bf42fb473d8e7a109439b4d9189fe364231dc6950c7537ee0558dce9bf30d6c30943a3872e0e8c26f4df7874a0c8a6fac251055124e604a89389be702a405f4df1815237826f7c14302d9) (q (ReplayFast.packedGroup 6 0x1be42148339170206845b181a5173a2be474a8277156a008c37c86371db631da19cc3390c5f18bc5074e559caa2e92317c277156a048c08a8bab08de2caa19cc277156a2be401d8e6901062cac08c811717562e8c1d88201067201bc005862e9cd309dc55a8af900761be401186130c56259475583b1174604945d543399cd20ce424a8bac9cd32be401d86f9085200c401180a7002e1a8434f86050c0e0c0c0438081174a2ea44da839f06451be613b8ab5015e1be213bc0df04ed378e1a48eaf069909de13b8af89ae7154c75b8285054935c601b8de284ef09dc2018bab080a2e9c00b842900620ffc1a483bb17520d8c73d8a0f075235cc0118d7112c937de04089b484ef09dc5958ec901be029c05f86310c7a037c05380ce9bc702040274c9789f2123213bcaf9014e39f432186a3192e283c6fb8ba91cd2008474c82771bc62e9274cc0891d3226d213bc3bf04ee2eaa74cc429005200c41d083e89cd337dc5d480db014e39f432180231bc62e9463b83611759378e2148031002e378a6fbc0db014e39f4321863f19e210a40188023002e02447348ba51bee26d46fa83229cd30d7463b4c978106325c1d480a71cfa190c06d8429005200c4011847318be2ea45d2839d07d110a67718e6916563b8450780831dbe2ea421480af156a036c57c8023014e005c7728ba7123a2e941af8c5f0c0e190c3138e989dcb39a45958ee1141e020c21480af156a036c01180a71bce0d6463b86429dc739a45958ee1141e020c76f8ba9085202bc55a80db0046029c1b5836d174e2e946f38c5f0c853b8676f8ba90852026c770810d13693b862148ee3174a02bc55a8e691656036c01180a7002e022462f8643019e379c1ff8ee1174d3b8e76f8ba908520db406280329dbf008c21480af156a39a45958edf1d890f0601d83c09dbf0d945d64ec58122036c66b4e9992ca033c1d483ff069139a608284289beb0e34765442994ca10a45d683670df2008c0538614885310a45d3807f1cd22eb41b386f914ca029c6fa803301e203bc5ce8b2b0b56020c0308a0f0802048c5d54df59d8a10a45d38bad06ce1be453280a7002a0db45d283031d321a7c76f8df5066d3b7e7348429174e10045d58edb8246283c041811916553b5e5958115141d3b165d48091011a3b1459544299cd2034c00b8429165611cc0418ba9141e3b561b583bd069110a6734807f01de00cc1b584289da710446b94e69975a0d9c37c8a650046029c00b8ab50c2a37841ff8403080a2eac5d38d739ae60dac5d48091010e2cac08e8a0e9beb124c24a8ed29bab0e340274d7386920eec73d8ba9010e283a6adc039011a33e476646f981ca2992358c6390cfe0a720fbcde3175107b60f684cd03ed10a65d4808d1d890e6e1d08e688047008c76d8b9c80e716a4030c4291bbe1ac2011c061174e01cc12c8bad03322d8c13a8a651dae2ad401180a71bce18fc3198e0e855313bc61d407380c2062c00a8017121624340398bad0332064c5b18b8102d205b476e8185030231f427d8d5b036e0aa40f984df005e0e6c191407380c200542a9818b175a064c5c0818518fa1272030c18b002a37545d6819916c601842c1858502d901866ea818b002a2eb40c98b81030a167c0c0819916c61be4485890d016601cc0b4816d1dba13ec0db83691da207cc030803280e729946ea818b002a2eb40c98b81030a167c0c0819916c61be4485890d04b209ac1fb8af903f23b5c55a8023003e01cc1b58ba91c1e18c4313847308da2cac5d5811d115a283a039c023003e062c053801700660d241d48073141e35cc4b246f99baa0a840c58015121a2eb40cc819316c62e0437c816902da3b740c2818109f606dc7738ed09bab062c6b58b2b1dbe062c0078015002e242c4868ee31a523b547728b81030a06042d38bad0ae206646fa825116c605a40b68edd1baa13ec1918ee783e60e6c24d4ee583262eb276ac18b067e3b52771c0171dc311cc2378ba917560dac1dd83489dbf0a942ac8553121624341358b6303322eb276ec1691cba05b276bc18b1db62e740788ed705453b6e0cf8bac9d773aec05e4ed79dae2eb26b9cd730c553b5e76b80b70316242c4868199033e2d8c5ce80f104d63b662cf82aa9daf062c00a8ed5975a064c769c18517013b46182836906453b3e1cf83e89d9b02341c7804e9d9700e40274ec9820a2992231c5a508c63a6a763cba9077a283a762c10913693b0e0d282a29d8300dc040806a9d7f13bc2994ebd817e3aee3198eb98ca604d2689c5ff1a2509de1d483bd174e0c0c203833284d709dc13585709bd333c46f44eb78b42167c1a64eb5860634da759c26b02d909e6065826d04f215c2758c305185e0d24757c519093d3ab60708de4808300fc02084de9d5708040344e4f8342393a1e0c3ad00d50cd6181849506690ee61dc83c109bd3a7e3278621009d3a6e28e85f899bb118c66e43c787860f1c26f4217841a085c26f4e998c6202fa6f3c405019d0e5e04f839700820192029c0531bce370a74ac0ab04be02f2749c0df06ce36a2742c34f06a200ac740c01300f939ee1e283489bff063409e81549be306a42464d6781b237c2675c043041a01f2655c369078a354a62fc35f18ed24761b68de2915b00ec034487988e621223fdc47312851a6623988b4894f136425346918356) (ReplayFast.packedGroup 6 0xdcc3064f0786ee3c1a7a0c4d503e53cfe27a81f0857b0af42e84f3d871210da79dc4f503e51bb616686ec8b0f0e2400d448d8b0e123279cc5110bf13b96772841e9e6f0fcc22c84369c6b169471a4c258a06309261dc50f1875310e2d38d868db311e428381790db130ee6218c3a9e6b144c1ee85349e6701ec68d4f318a16324a710ce210de9365e34287091c451bb66cb86ec999f14546674e458a2a3912797c1a304853c0e20d85670ad60fdc1fa8f0298a3117462845f588ce17d2796c2fb0bed3b8e23082fb1dc53cae2d2846719853ca61718f1a9e073c0c26f4ccd8a2211a41ee8ccc9e4f0f74792c379074d3c6e11c81b70e0934fe17e84691d350d161a2849c85bf0b7c6b142f985f234fa77ecefd019d147e2d2851f1e353c8e23385f88ccb11a43324f1b88ce3c6a0afc15f09193c8617d8d8c9e3f0bec35e4f1d8a3e3c6e17e85f8819703cc0654f1982e633f26cac4791b293c5e0788cd89e2b3ac4789c4d70ae13c462d08585049a34ac6a34eb1849e3ac2787c6b10ae1386e2ac8e1a9a8f09346a34f0d83820bdc1614f0b8b3e1272784c55b0ac616e2783c50d0985060e01881829c6716947194f05815602f2781c1c3037e006a780c38319953bfe2d782789dfb00343214efb8a1e243277cc3f30ae13bde18f8c3a9deb14841c184de9de706940fb415b849e056a28bc5170b46127a0adc1b902b5363e17b8d8e98a713cc6294ef18b4e33f2777c02d004e090a776c09d00c93bae27684c2871706ac1214307860e0e2a6dec0291b793ba60e082c29dcf38ec37b82c49dcb13741624ee3858e135426e85f91dc3158421b4da385f2368a76fc5a108353b6e0d582aa9db3167c24f415f82be006a763c2f71d8d3b5e246848f06d20c1427c83229da705342464345868a006a6a7c4d3086d32c6658818499971484665468183820bdc16344518d020fb42288d4f0e0d3b4627a85369d9305e433cc291040619ac33c4d5d83723572763c1c118d13ad628a82391d6713d4299448789c615ec2434eb18ade0944651843682b7056c0a54e9985ae0bfa74ac4f5037607ba369c4f10da6154c2ee4e898946125a722c1b709ea137a6dcc4ff1c8a36e40f94d579aae324a2d6c2990b1e16b2620c4651881361e2e68d86984b17046124af980622be2030c0e500c139ee1aa8eb480a70634029427981e609e237fc4450dfd34ae2e68d2a9c5b1654716449185c61242532c36714c91a4e04386929cdb039c70c43318a120cc2632c1a118c937ce1258df28df3038c37c4e6981c63a521e0c08707810cd61b083349cb70da47584de781be379a6bac18d1ae9385e27a8e6c9ba302046e84e05832638126a5c1971c2d16362c68d4a80b70dfc02d4dc383523aca1bdc18d1b850c761bd831c894f131c253464781e6191a6e0c1a71b812c660438b1891bb024c46e482581b22092374c5a50dd11bc60d186f08da714443694ceb813233aa72ac3691cb538f604a8e888ccb168c3324d5386d2354a63ac36918e938b61788e2d0e0537ce0d982f10565309623c8c25196d1ac612886b09bdb1a5c16246e18bfa1b826c9c2391b25365e64287010ba90e462ce83909b0b04e409b80328923162c0b386d5092206f40dc801b04a2031c14242e585ca365a621ced1093910be2178c430bd112de25884b71b7d35ce192801300c9325e1918c97064d35861b583bb069d34ce018802b03c23704008806499ab00c40178181002a03525d6c0df0c252ea60b48d8502d52e9e018802b0a2a090a5d2c13d02a52e062c1848c96c7026403e8ceb1a652be6017836b1db2127255ac4cb079d29960cf80eb0c2526d66318e4f0b160c82486c4f50a69204e26a84dd07a51e1607f8c6e8df3097c06146cb898a13540f746bf813601f2358c24f003516ae09f8dec89570c1448e4489877e10a604d83e8876f144c1bc84f309bd0e462ff8cd4867317346b0427786e60e42114c47f08fa15ac2af841704430dac1a541f78452135411041eb8e1e179a0eec6fd0d9612220d6c56f086238f202dc05b037a011a060c50f0a6902d607d86490c61008e06c8df280170ce400586f904ee2ad40578a650046029c05a8ba708022eac76d8614816b1be413b8ab5015e299401180a70c2a09dc55a80b5175202440438ed6816b005c214803100160ffc1a481f7136a09dc55a834d0926146437c80af14ca02d401180a7001e0054485890d076e2eb406081a9034207ac5ce8de3017e137c2d585530c6e077414086bf02de120c25540c184ee2ad45d684290df202bc5328023014e2d8c0d681a5173a16ac12f86b1018106b62148031002e002c1ff8277156a02bc05a81ad1ae6378a0fbc08d01023b1a005c00b175901ce6788eca801701cc5d2800b174e0ce437c8277156a02bc53284290062008c0538017017e18dc63b8ed3175611b40fb462f89de1232039c277156a034c189800b174e10a4018801700e618bc6f18553102616ac5ce81a916c6123c242880e8c5f09dc55a80af14ca10a40d281a1173a2d8c13e85ab04be1e12039c3390df209dc55a80af14ca029c039433986ce2eb2005c00b06b62eb2005c277156a02bc532842906722e040d28b9d03422d8c12f86f915f200c401180171d2a18c431b869f0cbe39a45d5862f0666002c1818e5502a918be1d8862e9cd309dc55a80af14ca)))) (q (q (ReplayFast.packedGroup 6 0x37c6e942038a0e080a644c50b0a91174e359854b18b1165e1b5834c8a87150c2e945058b2e1412618c5850b96135c1c48f0e901b172c78984368e1f16142e583f308b2169478a8f3682bf0fe41fd84cb02bd15362cc870e8a8b1bd42eb44bf8a9614fc2a2854d097d1b6e77b86f48a93152436d854318611b6e649853d0a91178e2ca8e228bb313c47a1420385de115c0bc8d070405171612981c5058d153e2c28285050206a46b545058a0a322225ec5cb1df112c62a78541097a12c4259458b87be39d2250c8091019057e1c4815e893f12842f1849e87930de41e445898a221b6a2c2cf510f1e161421285890b1616146af86fd0d9e17642e28e890f96147c3a345c58b12162c2e28d5f0dfa138c2df85d908ee1f2c3e8851f1b3a1d1c68587ba8b8b3d443c785850b123d6c2c584e308ee3bd43dd87cd08721ec46b785c50de9353e6a785f89deb17642a987471dea1f327adc7cd0bb2156422e4ef189863bc27a8cf210bb13d1e16787309b2713d46c945c58b8a3d1a7a6c14103913c9e1ca85309e0f04441d34f018a6214cc05283e88bb317643eb4efd813208447974ef7984232fa2ecc5891dee1d1c2c585d9197d3bde2c2814f1b1e1e3a2c4c5890fa90f0e26e83c304553bd62308f1c9a1706d47834c4b9a162dc2381c5c10496312c38145858b0a1f4a778c6fd1abd3bae0558ebb81c23aea22ec45d1d41162e2c587ce9daf14546294ea1870610da731c341084134462888cc28d1b3444318445186ee1142256c68d095933ee2d085b8996713a42a3853d19f632ca6cfcc951b3e179435d8547091933b627a8cec88a314242284cdf837e337a104c1a3028a08240c04e318b3a17e2674c18d19d138b601b80689c430b747864df381ca02ac6984bc988da2f222a8c5c31a2a0fb42a84dc3801a193c07c469789e61a042b68697199d35960e08d648d930fb42278c58890f121c3648d5e9b5f33e47524d9b98e2030a684c0a90c291b2e11f86ca999f173466744f989f23bda66fc5cb1de9314e2e58c528a77111c29d469386ae1a4a65bc4ef018111562c984548beb16942fa4c4989e63c9a61fc45f1e011b4e2fe86d29037050c6e1480389e614ca363c14f0fad163627384a31b361b1c2c6477983661c42387c24b1e9a115a34ec045060d17a62a98e6287930f741e445e38b563b5a2d6c1450311139603d8c4884ef0f6413b4457849634221f8c0a91b5d0fbe0da82b2868f08e417f42b58b4e0d1a0a7c2b5029e337c22387cc857b111c3df42b588760ad41f882f10b1e053c64985090962092c1f7857505790fbe0a78cdf05e2163c6498509196e0fba1f8c14f19be0fc438784470e4d0fc622387e887df206c40184570b590ad6178814f07de163c649850909623d4466f85df0b52092c30182bd088e0ad215ec7d50f760e0c15e43ef8aea15dc2bc8c3f0fdd0e4e11c890c856b3ad43a54173844a0bfa0a7c5e9087a053c38386b50e16171421d87cd02e61c8c3d883eb0a960fb40d984ed06ea13043e584c30f7611942818e310fa105ce3e6848d0f61053e0a781730bd213f46bf843d08761c2c35487cd0f621f3c1ba84e50bc61d1c0db8515047207cc024839307aa24320b9c5e90e0e1ad40b985410af210f43bc843b091a1dfa0b9c3ef0bd210f40e587070d061ad4384869d0cee19d4178858f04961da43d884471a2a12340b982b487df1f3421d85e882e70fbc1f881728bd31f5438787230faa1c1c30485e91afe36fe6af87ce8bd31f542f48d97859a1da2663c1b9030105ce07b8172902b109440a4cbb823e3a8261fcd7f0ee9191628983cc8b5b112c40a44c18a123baa133c44d187d05ce2c782990b5a0a4c14880df019e064c322863f0c6602fc13384c102e50af615e83eb1b12110421b4c8d8a2632ea39cc4471b11178e23b84e50bc51c3e16785e88bc7171428581b5098513062c78291052605dc06f8efc885f113466342e5811e335a15ac2b5097a1304217426589fa0b920a7c2c9029e17a42f182650e721dd22f1c2c90bd2053c0d98df31c5a321428085030a121c3c66f844b0bc6200a132c2c905e2092c2c78d970d3a19dc33a8dbf053215e42d6826504c60a4c148819302e618e40114173827a05ca2f1c81b0bc62052407c3670c251cee0db85150472088a39cc2e30e5d192e28a82248bd3163c2ba8c8c891b111c659414f829e15e42f441738cc2192c0bd858d02a5053e16482f10496163c6cb86770bd20a6414881730d3a109433a8263029a13c4246814f05d216a439c873d0b1a3bc439d414f8366053c716880f0a063bc440c45e985ce1da21a3c3470841115628484550bd1323612582f1096e174c6468e209eb3132c2698532867f169c287833f09393d162848f449eaf06ec1214ee18a260f7436d415f8b16057a710c4b71aad323637a84bd188a1c0a628c1b5096517666468d5e897311741c18ee118a112ce2ec82b2857b0af425984b91c421742633c1ab18cd3d561a083109ea709541604f198b4e3c627a8c2f51e613d3e0d98e2c8d9706a43658e169e9b05e4342867705213d2e6818c8d19313d2607880d488af0fcc22b8e309e8f06d43064e3388b238ca7a2c5c503663bae1b98eea9c5f042c09746e388b61bdc71742bd8b7e1b8c37287070df60af26dfc2f30a1606d46df4f438b120b9c2ee460d8a1a) (q (ReplayFast.packedGroup 6 0x74c0e888eb1ed6243a034c0e300d2248405d819b032e243c75188ea81c7041c034892101c619fc44a80a910c621140f480bd129a1c6a0f4c069124211ec240825904be0974475892f03d205ba431c67f112a02a4083894f00d2248407180bb099e131c046871b017a097c4758ea30a691c6e034892101c63e8c31b467f820e253c38d867f0c6e0d8c034892101c611ec2408941121e218c47588b1015602f412c825d050e05bc49788fd12a6072c0f48fab108a33c46d948638cfe18dc034886312412506034892101763a8c47588639cd222c238dc08701223eba33fc107129a19fa38cc1a30df30844657467f820e253c1b180691242038c63b410780d2248408380bb0ada155c141847d189a23f4144828d1282225433f8117119d19fe45880ab00d224840838259017615b42ab828301c602f431986531d4619fa083c8b1015601a449080e310c602f43198653020e233c4aa867f921e023c09a410780d224840838fa91f2a23f2083cf8f11d622c405580691242038c43180bd0c6e18844878107108a073c6d94107921e3e3c47588b1015601a449080e310c602f431c867f0df2041c38c81cd1f411c6623d847d0e321c6c7cd8952820f3e3c26c84c7020e07ba7cdc0691242038c251829c9f1f01a4490847b050e3ea447e4db38072022c0264863916201a449086f901c602ec23d848104be0974475892f1d4605bc0f4890f12a6072c422808b18d6203c30f46f9833e254a0f1c6530c661be2081c1f105d501a60348103116202ac3198dae80d301a446782591d0623ac130810b125d01a64588863108a01a40818cf11d4a078c48789558a5e2552431c8b10156040c3198db3119e038405e82591d0623ac7d388630332254a6d9c0e51f4202ac0818633017a09641308e8311d536be07280bc90c701a445880ab020618cc46780e1017a0964431890f0a5e3dca431c8cf01c222c404786130c5636bc43188ad03fa3ddc47e4daf919e02ec2b5856d090211fc01e801b0172048c237895080d302ec2b5856d090211fc6828f7711fa2534034890f031e36cc46780e11f3625047cf81fd10c636bc01e8f8f003536be6d98f7711fa01a4487818f1a0a21140f18dae9f3f341469e4f9b831e07ec69e4db380d2243c081894d19e23e7c7da81e388f612040e581cf1b6623aa034c1030cb63ddc47e894d19e23ecc4318069108a00dc0f188cf009a072c7b58fad11d5078e7d9886300d2211401b81031eee23f44a68d05129e33c40708f9b11d635c40c686130c560f6403540699f66218c0d58f7711fa2534682847b0902370404e88eb031a3edc0f18243116207e401d8107119e0384309862b00d13ede240847b1b8223ac0818633125e098408488b1119e3e760558f9c9f67040c4a686331f6e23ac7d988cf01c23ee401e8c9d014e04444978fbb84c202f27dccf7711fa25347db88eb031a34147d988cf01c2184c32a8c6f10893ede0d5810319e211ec240816b1b82072c4228fb598d622c27d9c1030cb63ddc47e88eb021221147d6c10b125e074c6ba494d929e023404888450212233a081cf770c7e02ec47e8103112a03647d68fb30c1e25344a7808d1f6e21124a6c103112a02a47da863f06d625327dbc56d08f612040498091121e233c0d58dc1020e03d46274fb58206225431f80a90abe15b42b2847d0aae39e4697894d9bce25327d9c89508fa11fc1a9895306b625341a683ff10493ec60408e2c820723f4081890f031e254c1b380e50c1e023c0428faf919e0454431410392aa06ac07888fd1f4e254c151819301ca183c081852f129d040e2b6847b0902155c048808d119e21146e081029f5b064c4a94fab8326183a7d4c28d0512225408b89409f4f0d9c4a94ea38ada155c77b82811d453e9608288ce9a6302a46984fa39a0a31da7d0c107125d3e7e08488449f3b038405e4f9b9ed6072c0264f9984563e54113485b8106023c42d4f5f89b2131c7af4f97851e224a3fdc7fb11953e5623e848103460612735ce6b118d3e4e2b686809f23092c259c1b309653e3e09080b89f1b020c0348f8b8c4e3e2632881349cd739ac4604f87805e00c41554f85805e00c41514f839f06255a7bfcf7f11a1223e1b3888e9ce311ec23f8e709f07258c24a88fe9f0311ec23f843906513dfe460849511b53df61c683289ef7046408e8f149eeb3dd44b641dd89c615ec0ee8d5e9ef309c47414d4f81e6353a7bbc47d0902394a7bac907092a25727b9c55f0aae16cc1524f7192da255424288f49edf39fc46d4d8b89b2362a7b6c2ef0f353dae23d84811de93da646281cd11913d9e26784c70a693d96420892f071e24ca7b1c837118a073c45f4f6182d609c40f948ab914e22ac0e788349ebf015c0fa4f5d858e0baa7adc1970336238a7a8c55f0aae16e273fce7f117d3a7674e88c89e6f136426381f1047208fc657424984920b341314f158abe15ac2b685650aae04146964f1391ea24ac12f88889e1f157c2b5856d0aca155c08b8d2c9df3110c3f54ef788f612040ef8ef5834e05aa6d7c8cf108a22c404480e11b5d3b8e26684d50a6539d60448e2381c204d23d7c37506ee1eba6b5c0a107152ad62628ab49a9f09cc151433186e60cc22c8c5910f2933066658cc089cb332c2cb84e4969311b45a44d0b9dc6158c2b78d4e9a0f10042028ad49927) (ReplayFast.packedGroup 6 0x20ba0a9c3ff015200746f04021906600842af856b0882106c41880a9109e100c0a9401f803e0084419883101520cb42af856b083a213c20281539022018200fc003020a20da001c02100a60224041862300063a5c4178719109e20ec07b88470606125400f8833106a02b40a9833707a239f20a9c0f7080a211a00fc0890006188c041882f0e3220ec74b884f01ee211c24a855f099e13642b6847d0242210c1638795024617e444b40038c460244029847b0902370400188ef003e12144b1401f81221204311847b1b82000c47784210e3223fc01e8c9d014e0444499801d09b215b41098943057e007c32f8637051e22642cb8fbb1101007e09e801f00fe11ec6ff815303960b441658065087a1eb2109c623042606ac048848108f6370400188ef08421c6447f813d007a3274053801d003e04846db88990396049c0a9895f0cb218f41dfc403019d084e00180910c46108438c88ff022224cc240847b1b8223bc2b6847d0aae248c13f825b0f120a240bc894304261cfa19ac01d0042216a001c6230106000c297886c81ef0ef41104003807a32743118719090211ec6e0807f0abe15b423e80f700fa084c37783350442181409180031e3a238447688e90fae12541788794844311f423f82208007014c19a8485007a01fc07b807d0c46327438c855f0ad615b423d847d0aae165c09180d3101a3c7408387d70006220c43983bf10fd000e01e855f00fe01f478e87d70ada155c2b5880d00a6121464e80a70e3211ec23e800304c2044449b88fb12620efe40384951051000e00e801f08f602f431886370c92197c6ff81551152240c001880701f50cd619a862281ef188c07b83358a5e25b207bc4810c4611ec6e0889507520efc1de80f70e32014c2af84cf09b215b423e88a9114e222c4598335027a048424a86a50bf20b1c45787950cc21f5c1798e0481ef00f464e8605024203da302c56b0ada21aa07bc62307520efc1de856d0aae157c2b5880d099e13642fc82c70fae03dc297895c81ef00f464e80a70c461c64240847b1b8203dc297890681ef014c181847d092a0cd43ca86a101ee0bc447440f780a611ec23e813d090a181407b8828912b00f464e856b0ada225242dc85b019d2196181833290b7190c35183328c47023c048856b0ada216c3118913007a32744328895819a21ae08680b890cb2244091856d0aae157c2b5880d074224e4003843e90c3062c0ce819f03322184484485f81123ab4422cda51d951e7e1ad8c7680d311ec24088f71b821842029c84510be064c0348e7100a61e7c23988fe8f3f3ddc3cf486189b211ec263848111c63d84741485f80d239c4745805290ab3ddc47b484580d239c4029847b08fe21147478e96908b014c23980691ce2223c074847b08fe3a3c19488b510920e34039c0730c1d185605586148f3f01a43cf80531ce211ec23f8329074a21e23cfc05300d239c474580e908e6248c0cf805300d239c40448699116200e423d847f1bf2187c47546f9833a06540cd88f31d1a24a2311c08f011220f2210c0910c450f6e47c8f97123d014e029806907b604240828f811ce600c42af84cf09b2120423f887d0036046c08a811d00ea34742fc8caf0842240c44e828f128d0f6e02983db00d2157c26784d709b215b473888670212042c7c0889510aa011c42f82c51e2a21941e68c9d022e0464069886110d617e4158880907561e7a029c069108a0f6c42b8e711ece234c23d847f00a60234747883680a71be438c88c1119e13642b6848108fe014c41b803d003602bc446828f051a232c4638213035603cc6a78edb1c7a0b142ff88c280a7229446d88d306ca22fc0cc847b08fe00e4029860f19e223ae6ea832880a7229401c88c101d6037c463888d11d60e3463d825904e6014c0e988c891d711ec23f8328919f236c469836510de233c41b808d01ca1be445f88db033211ec23f860f19e222947be8eca919f11fc23d8e8e8df3236c37c88c7033e39c4469836508f6120423f80eb1ece37047b5883703960ca4046838d1a011be646d8e7111a611ec240847f03523a0c746816b04b209c443780e51d1e072c1b284d9098e20dc0f9808d1bd23eac37c88c090fb15ac2b68115017121164678625898e133c29843db80d20f6c31280691ce60db423e83a918ea211443e8067020a157c2b5856d0aca155c08c81091a59233e7388068912f0bc43eb43f181b20fc2312c47d075231d446883ad0c490f6e03483db112e2254468489780d239c444b8068916311ec72a895687b701a41ed8625020a39c426b832d099e019c1e684d908fa22c44a18f671f2a3e0c47f822b04021d62458c06702123c3a353c0d91a11189673888d287b701a41ab88b1010e11ec23f8329071a0e9441b8037009e189435383da916301a41ea889788f611fc084832900ce3c541c681191ba22124236884a912b11ec72a453b8af614ea210c7d70abe15ac23e8c7508422024402487d92be0eb44ac48639cca10042018896908b0ebc1d8895683d3376402640e3815a033a034c1e900d221f426b84d901c602bc0918c9d021a011a071c895116201a443e810501c6233a38dc63d1f11038e06d806910fa043c086892f108a02240718ea50cff33c475c4597815e327212fc123083907a64a8806910fa11bc7d2410788fa11fc2cb40e38396))) (q (ReplayFast.packedGroup 6 0x27fc040899693d712543ac48dd9632237450849df834e06ac141485b93d627c442d89ee8187030c42d863692df0224041897292c30214501493586d200ca493c9a7189a0a12492c1a905092406042808b12dd236678e807c91ab07fc53348bb86ce1a9a45bcf8b00d5226e2428885839e1ca2426c0e11b3639d23d3c085011625d23a1c3671d4d18560fd81ff13bd171e3298e7489a323b43aa42b581c21852107c61f015a190473e40bd817a11bc10740bd817a236446a420f88e6258205ec2b508da0ad42e3838d020a042408588bb110a213410780ab01ca023401c804f0c3e18d400480bd124e096407a84d10545171e2e585c7087d13461648569035223f41428c72856b258459084d1116e045408d894509b6332c15a82b1021624d215ac9610e86226c2e585c90ace17343d3828f05160ad44808d6d12491d0e2e585cd088e0bc417a87429653111422687ea89a3258426d84d1079e2c865908445089a17242e587ea964325842e582bd0b921f221aec35d1ab52c562f68602950b131c26b83a691b311b446c4a83811a181c30986270c3e3b041ec804e94cf0744196426f8b0a09bc2b84a5b94b6299c0ce818f1715299e52d8b7f03262e7a52dc191033e066c5c2463b8746019218cc63b063119ce0d181808c733c1415886390ce60b4a404cd7900350a6e14c817910110a4e14d80df052517ce2f8811f0be51c0e50a83ad17711b360cb819b16d915063818d350d99130e27581b10b7e0ddc2868a5b09861ae437e8c590a82360252dc54b0a7e320a2a1c2cf036613ac2a182b28a9306cc2a445e3988a308412582f10bc509962fe82648b27164c22585e49497039407480eb1495294604f836d1d9d08461088b6293c3101405480609377005400781c8934f051c0c2495f95aa0a3c5cd47ab88e62c523d3c7a708861eaa4aec4731509255e542847314a9050e0a1816e8e6f0fb439b440f96e6103c0e681d31375103e20789a692ab11cc60b45518b3615424a9c1d3090a1ca24a8c5a10b6520262ca8290900b02ac0548a948943202440284a0929f12141b08dca896b12d42a0842c929b144c72c49438e1a182c133494191a21aec2464931849e05aa450c24d114124be1c38c309247009c151492182d609fa48fc181034a16d2489c9a1169e0e3c5aa46eb89d21bac68a4911825e04c409b80d4921f09c40b44903807203e247fc1b7198d23f60d581a903d923ee0468eca91e70b14704856d04aa3232476c2f505e21d02475c0ad01f5238623d85830ae112ee22388d10bca179c35d84ba89f713ec5c043bf815a0efa469c1a704fd10a61b583bd08512346223870d0d8907a6760803703d101060208064919f06f402b8d1c9197068c67e48c186f2390c04c8c2f079922ce0d482a288ab0bd422a48b1815a03e232fcd7504c2197c31b886488ab05e422a46cd939a073c5ba45058ad2095412981bb1919115628286cd08a922a66b685ba91430b6413f449f8a1e127a436c86d0b55012e042804a913b111c6cf458b8b9a3592124c57d049114861bc858a878714841e1454d85de1532432c0d91c1d11660558008870b0d544324079870a01e21edc45907b51bbe2fe86ee9133020c456489785f6342a44ac3f51ea922462c28d688673161419c488b8b0a387a13fc58504fd0a162c282848503161414044c18b821302376c57d0dd922062778c3a872f3bb41cb803f1c7d21d636d8d0290e71364163441d8b421072436cc4d0b3e3ad468f8c62842704f410942838b0a0a0a435c5b10b5e384a433c58518f5204627986231a1e11f46738c81194220441048c611c7d21760e88db290b70d6c6d440058c5a1a8c035800506650c6618183550631210e0d280f304da0a8a41dc089012227623c1c5750afa1e0a419c0891d950c561af8314905f037c0674079838601e4023482994022c840fe8b28904f13bc5c0481189e6143c403c3e50a611eb64f08a5b0402299a3c4c4dd074d1cfe2398b7c8e072ebc4df81d316d9080e0da82028ddf13c428885328d4b0b84254c4f10b0212a2330cf271e011966166860585e61812311c50f1e1518160da8c888a930b3c2a44421848e10822ecca5108e62a0a2cbc6010bb112ce2cf85b28937165438142638532091c131442188ee33d2207c1d116d10f6e2d2840e86a313ac259432d806e02040f48e2c830701f400980110086011424d818306950afe12a86808463026c1b583bd1d020d2a109cd4b1bb639a2025c1fd0461007e001801f0096042444640b987760882025c01f021a007c001801d00a60c4c2b5856d08f6120405c804b042621bc42b80a9010a23146e08f95117e3dbc46081111192098405e8ddb1bfd084e084801e8097120423f8d82803f000c00e805309b2131c00f808b0426054c08382bf122223144488405020a042c43a81f30152381c0258736857f084c0a981070006014c189847b08fa0afc7ca832d111a236c7bf88d1080a209c73f8ef71d1a044a196c0f50a5e348476d42bf8426007c04080031f2a39ac15f852f11420a3448342bf9f2a217408d83da82a7157c2b581530839084e00f808b0102023400188d310ce244c38c88ff1132046c147894282a70dac73c4021839607e4121401f800620dc082801f108e11f423f80211096054c083821306a1054e41881531065084e1e28849010e) (q (ReplayFast.packedGroup 6 0x160e2c183209ec3117c7734f5787da1f2a7aac76905321f4a3b6c76d05321f9a210c59b08413d0617a8752987313ac61c4f3589d21c7a399cdb11b4e368439945b78a363c2a0bfc1bf02fd14662c285b6867b146419e8f0a9e4f05f476c45b79b3e16da791c0f11c293c762be8768863f312461783c882bb0574245831f0035328e4138ef50b750afe7c982bf05ee333c2e28ca29e2b2b242018bf69e1f05343174f018b3e160c2dc4ed183823d5a48fc51504723b421e9c56b0abe0f4a0a3c147123d3bfe0e2825302950f4e2b6880c820f133c08383d29df3132c26985308b6b158c2da4885910a2e8a74fce8119c530566578081140d2a1601d8087182a23ac1ec8e9e903f014c1898a84902b205440f4801900210943fe4bcd833606745e64eaf806200b47574ef5835205a2776c56d1ed60a1272cce590fa91eae3d58ae293b3268423989d89cff255473f488598962dc444289c68c3b022c0cd861c9dbb050477a4ecf807200ec4be4ebf95c611bc58b461d83a2187442e4eaf98aa378a753c4cb09a614d274bc1c3186139be1ee85131d7e39ba747c0df01ca28e2262c4c512193a0626684d50a6939fe5ac846d16a902d605580b51e0938e62e5843308be33ac26f40b19dfe02c47204e05815602d47ce4c15810223ac71c896496bf172c1c18c1516bd112670287e308921f22416c09d105a010273eceb105012a7e06f80eb153d39e612e8eea9ceb036c09a45558aaa15742dc4e738c6a02fa07fcc6f01fe3a922f0c5950bc122de04188b68e8703ac3a147818af615f43c04e718b2a3622735c36d06d60c426cdc4eb1b3505fe0bf82249cd3100c0304e6588963be2730ce5f0f952c763c98d150f1520860e78b1c902f205c21288209cbf10943e94e598e460b3c3c7415d82ba209a2a1c6830c12150a6cfc2a11b3d3926150829f1c1d38b6784827e9c3f15642b085b29c1f0f9c1f280329baf00bc6eb4df98a4637e24a7c199129d3816226844b0f7937fe0dc801a99a7172c6694b7f81062dfa6fcc5291bdb027c0204de98eda0b443934ddd9a2a1aec4684cbd8a4637725afc4f5197927e617b86e2935f014c18988f5120e3c4c7b88dfe829f1f5c3c9814f0fcd25e60ce8195031e2d7a4b8c97903f607fc4b84979935e25e24fac9f903f607fc4fa49f993f207f457846158c2a297c0fe89e29bc3279c0fe8a629bbb14a426f463b813e18ea4adc05306c20d544ad476785321d9a0f5cc8503d5376e12a82bb191937660558b689ba71444795423d847608f40194db3847e090401944b58bae12d42ea4537872a14da6d6c4f31e69367e14f8032994b32942ea86f50d6630842294d9b89c61ca244fc0530626341446d89631d8a227a6c1cd711bb23ec21bfc3791e0d08561bf807c8417082c10a84de9b03034c0908d24972f3c1c21f4a0d972e07ec0ff8a0c89b70a2c5d944c98992136c1d344d191da3db42684d7586060d5419b4d6981122dca520c825019e02b4520428798c60b8c1434d65904a00143214d5b826a1944329863d19e237740674b7381b602b45b94d4b99e220ca62ec0ad1cf9306601c8dd28a0b15b42824ba582363c3a27dcd6d09f50efe07483be921f010c62e4897899e30620c6c18d17490f2628983c8912b06a448748738ada21ca2d3c461112d0e061c0889480e7022403943458b4e0d1269ac4dd1bd934362d28f2298e30ec45dc4b1997662ae41458ba0933b2c644ce4b2998e20bfa15ecb290579342e1ad8cd6857b0af43e44d099b5a05146f148eb807623aa4d7c1fd135d26ae4db820113552116046884493cb26046b889e498bb086462e4b7d85fe04ba4cac1cd03a2265227dc5ab0312093c13f416382c613ea1a1ceaf06862df2681c087012628524b7c08b011a2efa480c90112dd33d607080db147d331e3588284995f020c044897c964f2cf4553828d164d32260a28180990704d407f883292c325845e14c818aae15b42b58d2c9203023c48049319262016c3584c7981b6039c55e4961970e12545dc48dd91ba2582639c8ff0b5607c2638ce6104ae05241124c618336335a3c4c4cd0f1130ee0868a8498630dfc02348099c923d4c4044931926209f260cc4d91f3105462b6856b02a130560dc876298231a3c3b44b6f849e0a0a33fc67f00992d860468d0083cb0794686499d933a2dbc5b08199173d21fe029887f10ee039c73d427b84f607c25e2c0e718f12e2e26384d903e920b60ed81e709bd13162628f408cdb11dc23c882c859719b4165872e97032aec5e2828f17112c867118c711d59299e0d482ac93733b746f78b20922b06944d3490b922a242a0c3c18b030e296a4cecb6f14cd245604789b8921726e4049808b1339238e7b78f630e5120f602981ed107a242c48a895311c52dfe01d88b691b3025401e88d8866b101c056833496fb051c00d43cf8a3a0f3c1e583810699237604788dc92c3258446e4b738e3639f24b0c09312c12dbe0ce819503362c645b74b6b8c66194c7114b699b9a03e2533cb1914cd050e0a1816f164312042b84b198316397c52d4a67832e067c5b541a3834600ca4aac46f12a9284626681bf036e2ea23a1c19f0e85280e0468091134127fe4ff8c1906b630424ffc36506ae30524f8c1a7035609f24f7c585053e16e24dcc9ef011202444dc49ef932e0234597496f92de) (ReplayFast.packedGroup 6 0x14c189847b02a51a66087802486a315b423d848106a205ba012c025021221ea012c0250ada11ec2408699000e20e4012856d0d32001c741887d850a215603482a48d33131c26780250ff614d408983a1110610fa34ace351cc100963fd8f67017233a4088810b10e20c5c2ed806900a613642b6847b162a0b1c441843f071a040c43e828714b60094307869519e21a6470188368d3333a434c410390e20c5c029831309b211ec2638f79020607c4471825910aa0152441c06908c2180a43ec4d90ada131c0f8828300d213642b68b151eb921de01c80b48f3b01a40798eda87a706ac034855f0ad615b42b285571b9236dc69643519d060a020a8c285108215b423d84811b820a14034805702a23c5c6084221859e0d42034c069111221dc09985a900a6133c2ab8d8b020a042443e8ba510f608841148e3107a633a43eb84a1126e251c441895911720ac407280ab00c21e744a18e069097212c49b488980d221dc2ab81050212207c43d83d3095210fa425c05308f625a4425895311e121ee2af856510f521f62af84d709b2120468e8c9d02a2310443e8119020d21ee08e8119190121de085806890c3014c4738485127506460c8819f032623e20c8c929032224120cbc1971d21215e6c58c5a90a33a3408688479716014c23d893d12da21444a988f49083316c49e4839850205bc60847fb898e133c2994729839a074441c469999ae19fe07080e710ed097e46f8889056a22f2034c0691ea105ce34c81730072074c33f4153917e3dbc7b4872880d3054c0348e8d08f604340878d210a5e0b5441e88710df2097c63d87fa84bf01a40a9810f021a3a34690847b0a5e20f416a86f910e2031c12f87fb911a1fea12fc55f0ad6394469280f704bd1fee6748cd682a7054c0348e8d00a611ec43c810f1d3a2e2c16a8e8b12a605ca16acb8b00a611ec464417388e623ba0a9c10d00d1030e029847b1082239c44d893a80d301a425480690abe155c2ed85b280d30b540618113074210fc0a9856d0aae15ac2af880d1a4217fc034801f0006048c42b88c480d31f5c26c856d058a16a402983130abe133c2b5856508f611f424085570ff606a44dc82591ca605cc034822311da252c457887b06ce37ca3fdc31700a62424473894f1275030e16a80c302a714bc69040c382220b5418b80531a4221c43fd838d0872030c45288db106e0d7c765886119f1030e1c680c308de220c45c885f1095030e1c684d90ada11f42408153058e040c12c82711ca6184405c805599d2183c67880c300aa01cc45540c3907220c442380c3109d1fee088855f0ad615b42ab843f101a17fc3fd48718006231404588368ff71f5c2d48053099e136423e84810ff6040c1388e5302e6088c47688e9129e252a2f6c2fb08d5054e2f68dad08d636040a947fb89b215b416381250abe15940938c808dbb014c18984d7098e24ca16acf67035611ec240896705aa044c6e086010ada0a1474e84d9058a316c7af815101e2313a16ac96711ae3d9c0d580530626135c26385db172e10ac088887905aa1b742ff87d7024a1fec4768123112d1b7616c86dc85ab3bdc7bb8611111e0c5c2d48053003e227c3078cf10c2e3e9416a81cb05d609644a788711be6229a16ac05318d60b5445a487990f220da7d2c01f1dee16a402982af129e03f44534f5b9b82044a741c0530626131c24081a91751040e26c84c71d06040a674c35f00a5258e47a8ce9120d24262b6828509b2131c0f78c5a91cb24247ad819511c92236074888c862f03a418b4857810a215a499c5db172d2126424896311de254c49948c9917e232441b895311b5231e07580e9118d24267ad8908911b037c44641e183c2389a714c4f11c5105ce26784d9024e05ca449c893118e0374446489381b6039c4494fa38a2a350a7d0c643105d3e7e2398c048a6f13cc29b84de9c2b16142b18e149cbb104c7284b6f9e9a2dbc0e44e4d8b9a3b4429584de991b004400781bd191932461b5839a83cb14940f244f78ab6397440d4169992213dc0b48019064507ee0fd8e4c9f37064c3cf4f998b2a1f5a3b6c76d088a1d9a7cbcf5517a93e5617a874697031fd414c877495632ac45c08abf051a2e3a60accaf182a26827c9cc071f1711b460242058a160812506ca0d17662e1c1008a149d5700dc7554c0986b20d7c6044ab197020a2c1448ab09df73bec0c44d878836348c2b78d86818336b4279839d018231d20fdc1fb1f152fae5c78ba303fa286a5a0c36706be2faa1f7cb4107dd2ed62398bb4946b13cc75383a6902703a451a434190120b0c1a088129cc7006c6948e629e033954611893518ea37c47804d238aa6156420d4ca98f761ec43eb87cd19521f520b1ce5502c624d212fc25f082d28d607280df1469085663a8215074e00ac6914a9f81d22a7a10acf25042a0e9a1e3c07d03920f1a7c7c78d0d8e1f124cdc0e901ca2932410c99b10422caa56dc47315b53e2e0ff8a0a9f13069463e4f838442207a7c0c2990f2d1d9e3b387c4968311bc2368b409eff386c20d4e4d9c9a283a491c02912453df60778e149edb039451b4f4185fe301a5a1c45f070636ec289856b1c76137a4a1c94319310fbe5f88473168507ae17981eb07dd1f0e66d8c990f851b5e7a087f685bf0bec71b856305bd17062e0850b03621b5a7b1c4ef0a61))))) (q (q (q (ReplayFast.packedGroup 6 0x15b6001882c8ad7000c5af4565800638e2137c00304dd157e0018cde8aaf000c76b4549800637b228dc003197914660018cd28a0b000c72040b1800602c2281c0031bf1137e0018dda8417000c10544d9800618ea26bc0031a11084600182108083000c02044cf800621aa1cbc003072d131e001858a897b000c25e44a78006333a244c0031b21121e0018c528903000c722447f80062d8a1dbc003076d0ce600183388773000c1dc42178006085a135c00304d509e6001827888fb000c71f447b8006395a1efc0031c250e8e00183a28167000c05943d38006137a1c3c0030ae10d462d08518868713ac2748734866f13cc650431786060cda173c4cd09aa14c216ac51507250b2e0098019070e1d8a14dcda71b421fe2149c7f50d8e1e62143c4ef0a6909ee27a81b7047209ec6c9425f8a12140c3ac423789da3092114c94f16e107c62ad85b483d72ca411341e98ce63bea0ebc50b03d5065e73785388173091c05c41918b9a2d0a0bfc08103d1013e157804e82e713d428241538a3605fa0a8c51b1e4d041e0eb8edc820724c414040f78b1e0a4a061c4cb0cc102e617a829a80d30f7c46040558b9a23ca029c5630685013e12c82ca804b13ac2a4401f86b22782003cd2312a1000e2638557004a000c00f810d021e041402780070bba3dac16a852f000e212c029847b08e22122027c0250006041400f804f0a5e041a027c003021a013a00fc003020a007c0038003004a014c18984d908f6131c240847f087a04340878f6700aa2ea40b780310052031c1f48d1d0035007e00181050006007c26c84c7021e07cc027856d0aae15ac012855f101a014c189847b090201545d4816f005a031c21f8d25189203dc11480d510c61f2a02ac4d9098e07cc0a9846f1095013e2b685570ad600942af880d103e10fa00fc10d000700942af84cf0006015400f80071ed6042421d810b1dda01a43478ba50bf21f5c42584470efd007e02a80030172042c6c580691d46007c027406980d23e1c3734055800615b423d80550206001c0848351107a0a14061872910aa1a3c38b410380aa13642b6847b098e02e40f98351107a0a1442b80c28173042400140558216000a00fc52f103e121a001c0b90226009402a80530626157c26784d70ad615b423d8ef702060a0c21b80030bb617c44b587d71ee23c4c22387868007135c012856b086e015477b856d02060a0c00f847d09020bac43986f1000614bc36e400380a6237c4b68907135e000c33f83610cb63eaa081c01f00aa3bdc01280b907a63ddc30881030bb60b9c7b941038abe133c2fc806900a6180c46f896d00060d8412f401f80aa3bdc05c80530396007c081852f1e6e237c4b68f13000619fc1b089628207001c26b80250ad610dc0298313098e2e5a00fc0070396015477b80b9004a01a42af84d70ad615b42b2847d0aae10dc1718f771e2e3a1c3088317003e106c21f8d2f071a040a083c96b08de237a05cc56d0aae15ac012855f101a044402a80b9074205cc21f40b9804a235a02ac055004a157c2b584d90ada155c05c8351000e1c14406843e817302e42b680550c4902e602a80250abe15ac26c856d0aae203408380b906a1041e02a856d10f901560a88481020e11ec0b78259050e23dc02a811110e2135c012856b086e1fec2ed843f071a36b44638f8312b606444528df310dd0646748887e82a31fec2ed80690c06041c02a8025099e157c2b6828319860baa083c0550222135c012856b086e1fec2ed80530626155c0e582e3133a21c421f838d1b5a231c7c1810392b6340411b4055822221c426384cf004a1fec2ed853500d2014c189855f09ae136423d847f1ef207c447186031e72215412c81031eee372447b8031005204846c08eaf020e0fa418b838d00a9040e2af80250ad6131c26787fb0bb614d40888565190203dc42a82d909ae10dc21f838d020502e60038705087d00960cb8024809f3a8c423402582a20094027856d098e155c2978489021a043c73b8d8b0bba02e47b5827f108102e605c895b094e09644458d250e32064446f892b00062f12244c02502a23a8c2b6828300d23d544954151804a013c24481730a5e21440a84173898e155c0b941518912044c012804f0a5e12246c5856d08f612046e081508913013c0128f771dee02e4029831308f611f42978f711eea2062027c04f032f04247bd404f804a065c0038f6b0ada122434c827f0df2043463d82d5003e224c02746f9804a065c0038f6b0ada122434c862584fe30420cbc699091201a40128053062634143128603032e30ec230843e890f014c189856d08f609fc5c58c5b10c23d943d9419780d2014c189856d08f611f475182810d1e1dcc3ba87710ede3dbc2518487000619fc4948197110d1a6601284890f3a11ec2408f5b00d206ac2b6855710d1122626784c70912176c298448980d2189430180530626135c2638461172d08de41b88351062000c15a41738a5e1772027ce9d02e621e2012c025020a009408688710d32136426381f308f6120423f8f6719d21be4463823702de05ac12c80c70062062c00d8d250c1e00d42448cf1071a013c4278743107d08de26c84c703e611ec41e88e501861ca411b46f9804a1a640868ce910e2136426381f308f63a340a9883d0df2030c39480e9046d054e26c84c703de) (q (ReplayFast.packedGroup 6 0x2cd4067812508de2f02067c0ef01ce007459a88990c4e19440418067025e033c72e80af1236210c7a4840b10ce0e1a077c01d166a226431386510106065a073c01d166a2264313865101de007459a808311322e1c0738b6d0c560c0c32e8317054609641bd810d0a810a8e07980cd05450c5e0668d4e8607189c328801d032e2cd2073c01d166a226431386510106039c0cbce2314d1039e00e8b351132189c328808301ce09d4077ce6d1741039e0738ab9051a2e84075c0f31165039e00e8b3501da22cc067cba101ce04d200ec01d1572033c5e0811f176603ac1478b8681d7033c5e0811f023a03bc075814519c503ae0668d8501de07e4075801d1572033c5e08b01023a285408f80cd06a610145dc836b06d22efc5e18d03115a18ac5328bad174206647c48b6d1422089a077c0cf1782007455c811f176603341458ba1030235b42e28ce109a103ae0678bc11602007455c80ad105e18fc0758bbf023a2854321862d0076340c03583d9066903ae07580cd1b0903ae00e8ab9019e2f0458080ad105e190c351811d142a00ec066835306da0dac5db8bb906060c5c006849312c204ec0c240cf803a2ae4580846d177e028c20180ad105e190c316863f0c2e0cd4084838d137e101c08d8a151d8204141d480ef07d1033658080cd071a065c0c580eb019e2ae400e8b35073e0ccc4df439f803a2cd43c2883286670e840868bbf14d202441b182b4819f03341c68197019e2cd41998cf1106626fc1aac3a106c90cce0cb80cd071a033c59a80eb031618fc1df828b17822ecc0938a1501062f0c1b3860e819f02b407583350c7e033c145840306650cd66788617021226fc6b88a150236101a199c3551765033619a8197005200c41998b3501ce03344df839f1782100459a8039142a11c45df83e9075222da1cfc39f06662cd419a818b0852048c5df8ab906c63b121cfc333166a03344df8089032e039c0c58cd7142a2cd4014803118de2dfc32983a919e20fa41eb8832819b0ccc59a8197052e0334086839f022229a45d7825d1dd62c640418127142903360cb8333166a03341cf8ab8819b2f041998b35066a03340958401885211c45df4333832e007455c83330801101e5d9801d157200e42554333832e007414b8109137e0ccc5e0811f16310f5e1eb8bbe8667007455c810514d21c6401d80dd08b2097431883f1016a189c1994335866a2cd43948b010072065c5dc8335166a007455c80ad080e190c31f861701ba128c0408a1502362ecc255c6dd0e31128e0c5879f1785101e00e8ab901ba0a2c0678bb3080e0d5608f8bc0866b2ee419a89bf01122f0c0cb80e70316342a19ac3551572065c5808335073f039c088810d175e29a412e8eeb01061cd450a81cb024218e45d943559772065c088810d175e29a412e840507e10cd65dc819703160cd44df839f166a007455c80dd06aa2efc4b783570c0e189c58083c108010d560cb839f166a007455c80dd066a26fc5dc839d176e2c0405683550102100650a811b09b50d561aa818b18ee190c6f3439f866a26fc1c68bb9032e062c0738401177e0e745db8355073d10065dc8357073f01cc5804335871a2ee40cb83a1074a2efc5db8335166a039c048839e866b2ee41818197003a2ae406e8401073e340c08e8bc1066a2c02200cbb90e060eac08e8bc0873f062c73d41979742100459a819706cb11cc5df4197894600c41cd8ba10946100459a83a9032e062c68b85131c2e1cd449c8b01142a259431580e90c250d865288513073d065e5e1836506c20d6c5df8bb717722944182819689472f0c251836506c20d6c5df8bb709562ee2251c18b1742100459a89bf0112335c0748b34889f03a440744018216007455c81a916da00a4018802d18aa2e1c5d7810514d2197c08485408667113c76040ef94d20d4c1b6836b176e2ee40728303076210041998ddf0d4101be03084a3062d007608b8115142a041453480ef176604645808bc1015600ec09c810b175e0ac407c864d0c9e18d43168459174200741d783b1177e2ee41b58c55198a3b8c0fb82c309a1007601d896500de00741008f05170e096476147358112020c4df893914291ca608489be8e33042c5d747178062062c1a483011a6d1c1601c8c92873f246c04f839f06da3acc02084ef1ae515463da87e50fda1f7423b855081af0b7470480d68df302240408a048643276c23789a081af0b7469a8cc909fe173435e820b05ba34d403181bb1b72323c664838d039617346a486730ab6158c1db85270a1e0c842928e0d1b66347c63a80d7054a27fc7aa8bdd17b227145c6819316c117a62f48e2889e313c42fe8f428de3165439c41e181ea351204ec09d03c104fe626813f18fa3c2a36ec2b111611a660ff8f8c8d1f16fc61c45fb8bf616742d9416582ca209a33fc2e9095119862d084bc8507043c141462f9c6e0bec2b182e10581178e67e8e4f0c5d0ed60418091076915161f9892f193512de25b85e30a8918ee0fb84d08c4b14941e94087837a37fa002c087075a0012308c12b025a0bf403e45f98f260b3c39344eb89d63cd22eecf470f35176e168873082e70bc43c9416982e635220acc827194616ec0ac8f8502d1000e0018c8c8a6f000c29b45b5800638520f2c00303c9163e0018e4c878f000c1e3458b80063df22b8c0031e45) (ReplayFast.packedGroup 6 0x2b4a12dcb3108da2cba113c51107a5080e6838c1283d310e41f441d5980a0eb46004197888a31620bcc3f30b96168447041499b7610fa06ec46900da0ba42f4400380da018c2e4851d00da0de413784f5000603742d28c4081bb01b41ee85c9091214741bc826f03d211a428b831e80db03742fe806c81bb3b8406e406d81ba11a468d8077079217241db84f3199a1474290821f078e05240368179071636b20bccf4d04fe043c5b7406d843e01b406e83dd08d2346c1c882a505d6316c0bc8e9b02360fba0bcc0dd199a11a468d80770b92147429083c909e60f1c00c83b7121e26ec2d18ee1069a17ac01780d5156101b606e84691a3601dc1e485c9076e13cc66683910a3a148466e84631e5635642fe82ed121e0f1c7a6814900da0bac62d82a50faa1d1c3b486ed1f021e540bc8b8880db01b40cb40dd83aa080c12d820301ba11a428e82270f1617f4796422788d20a6411384690a3a18bc38e87930e8217f427685c306ea06c46aa85f70f2a0bb436c4203840607543ea82278bfa12e2101c227040617f466e420388d2089c14c8469044e0374101829b0f99080e3a285fd0bd2355416482030f690a6e1ba84690a3a17f42f48d550bee0b24176829b0d121aec36f87dd04061d2214dc24b08ae1de415942278faa0756234829b04960a742ba81d51d360bb4110872283ab089c14d829d0aea092c2e784eb08d20e4410f85610b4a07541778e5918a1089e14d829d0aea092c27584690b7e34fc28f82fd1bfa01ec11385530b4614bc61f8ccb079e0f2c1e183690ba2313424786fb0aa236547ab87cc853b0a6c23483910f6e1cb416787330dea311422b87511a7e147c2b087df1b761bac3f3429b8b9e087c38e846907221e5c3c580dd1ade1bf433584250f22118c28f82ed0e8206c46ce87950a0e35f2103c52b07a503762348391053a087c06e8463040e1e5c2128790840f0a6c23480dd1d3615842318391040e1edc39687df059e1bac75087e6840f0a6c06e822d0aea089c1258469053613ac06e8e9b0ac2118c1c881d5040e0bbc62841d59d420752113c4690cca118c28e807b044e1374272801712210a6e23480dd08c60a741c88814852b24e408d811281bb0a7410f8e5901b9081e167872281bb0bf4176829d043e11a41c880dd0ea61d443a0871109d615d47c840dd81ba0a743ea40dd88d20e4406e8457190a1c0414d40dd81ba0a7410f8207186a1e42103c21f08d20e44212879681bb0a7410f84690722037410387330dea1acc62282a2840f1e643dc87e908ae1a2c68a40dd85da0a7410f84690722037410387330fa9081e10f86f5188a115c6ce879081bb1ea406e87990f161e5c3ca871d0f2613ac1ba8d6f08f2141c0d88cac81bb092c22b81b50d0e1a14642866b0d9e19dc38082a70b32141c24b81790a9a0a540cf8499040e03741ad808518ee0b3433e82591d510b3622b8c850e022e0427585d6854f1fcc6d387f08547115c58e429d845a1bba14cc5fd1bf90a0e2c286b1070d09be27f81b907a509b6171815b1b3a13ea12dc799043f087c71b856305f6199428e8f2b08d20de41ee83c909e630bc78382c0843f169c21f42198ed60a643ef41d58ea21d243a2874b088632d20cbc28304fd05fe1c1845f0ec505de3ea81558ed20b343c7413b8b9613d4001856a825f3e7c5a640ef8d721c2c22940ed80b23a5a067c1d30cbd033618c80be80d7193407e401d84c22192006cb01001a28540768bbf003a2cd406789bf01120334678806b1572036c0568833071a10a45dc871b1bcd03b600e84731669033e00e8b3506ca003450a80cf00d62ae42028bb9074210a2067c01d166a0d940068a1501da24e406786430d460d842148bb717720e141d48eb51c7903b600e83551669033e0358ab9003a033c59a40cd80d62ae400e8b350c7e0334067cc5d1601033631f80cf176601ac55c828f170e033400e8b35001a285448d8403080a2f045dc83c51c7a086410f8365074610a2067c06b1572003450a801d166a049c58083bf1781033600e8b35137e0224329806b1cea2ae2035c00d142a048c5e0801d08de2cd2006cb0101da2ae400e8b3501b6020c0bb801d01da2ae459a80db010604d406780ed157202b401d80f9036a23ac0778259003a2cd406d812f05da020c32886530caa195c313863d0cb619ec0358c5d0a1a166c1f6824b019a166c286800d0cf1033600e8b3501b607e40668919122e0a345c38c8b030216ac334813b16da1b3437281550aee0a72077c01d166a03b455c80db010605dc06680ef025e03b455c8d511742033c0bf850d015a0bb401d88eb01f20ddc0da81f9019a246448b828d170e322c64485ab0cce2db434182a708ae13840ea82c904b607bc38a417f803a2cd40768ab901b62dfa0bbc6171d7103b600e8b3501d204bc0928bc101de02bc48d8c7b0b0a043c08689bf01da191c1368f490a8211ec638817e81db03bc08689bf021e31ec0978125178202bc076801d166a246c5d08e6d16fe194c1d88cf117720354752840d082a09bc2a0412f803a03bc033812f0252033c5d98201170e07e40668e5108ce06042e284d081df007459a808314d22dac534801d1d5a2cd2073c0831c4500361ff83a902ea05dc63b800d06a60cbc18083491771033e00e8b351132033c55c80db0c4e194470c40cf803a))) (q (ReplayFast.packedGroup 6 0x1734015807f0146027c1f180a5070a10c41c383110b3a167c448827f069e39446268ec7058a0b5c54f81c502d6120c0c387cb07820a341df89bc851b0f144c589b1051a27021e2c40506b20b944c243c1830e0f041e1c7110e621c8422a872a87832a7c1e181d107820efc5cf828d17090f0e1e1840506b22a845e28aba87872e445e3828d15850f0655b83bf86ce372a1c2c46b0bda344a188c24d0b9a141477182c4861b06940d0827e85a706ac469408b9a8e1354266824d05ee352413f808b061a14c2045c88b1a8e071c0e2801b1b56137444880c9049a16142e6808b024a045c06a8e4708f634a41888e7f073a10fa045c891020a0034126827f070a224412c82af00a2022c08683be8117022c0e882d3164e186463c8eb8877f27144c6828d13650c360528e2686130c34184836e855b0ab466c8ef2877312443e743af884a1f2a1d5c39d1bad0ea601d8974874f0ebc1d58a22874727d457d439f81ea22ca1c7c59f18990e1676385aa86f702a4734436589e60e9a113c5c9044d0a6614c8b4916950d863738d6b174e08aa1adc081129d07d627a81f483ab0754514435789a23d021aacbb516590d36178824b0b2a12da1a0c2eb18b6014219ac4310ec50c6e28586050b22355a042c31b010a37da18dca0f011625da18ac3f906210ba62c285b2828f156c0a340c38462030a16fc56909bd098e2bc8262859b0b8c1744279811e003210fc359059908562b485b483cf0b7c10f40d785ae035a0edc1ed1109063600c84d6827f11941a040c39c7a0852057c4d30185026e55681d3131901ce1c78bfa80a301440c680af04f23c54039811d144101ce0288081027d01460578ac900e629e405480d9017e02bc564809b17e60d8c0398a7901b218dc63b831b015e2b240398a7901b2026c5f983630c6e31dc6938051001a06745fc409b815e2b240398a790152036404d8ebd168d026e04d831517de0dac0578ac900e629e406c80a307d20e3413c83ff0846354c1a48bed06021c5c19a8d368137026c51080af159201cc53c83a903ce076c5f784051ac9076e0578ac900e629e41dd8f151acd026e04d80af1e2a076a04dc09b062a2fba19ac31b01ea00ca18ac0af1592101413c409b80e629e40578ac91ace0f140578ac900e629e405480d907fe32ac5f680bf0c6e1a6c04d811d1a4d026e04d836b1daa0fa4180838d062909e605781db959201cc6b38a7880a30424028400586ae0012039c105168e2c340578ac9021a27340448b7304f22d1c0ed8b0d021a273469381e7015e2b2406d83ff080a2fbc1dd836b0692005c19a80a518ce0fa45e78bf9071a067c0394335939a02240578ac901b600346308bcf0c8e15040f6873c84f32d1c0ed8b0d021a273469380af159224fc19a83ff080a2fbc6b083bb06d6167c1a48017061a09e42dd4335811202bc5b98ac883b70cd45a3418d968e02240ed89cc815f06345a380af066b11bc5fb418d961a02bc5fb81151442041453c80ab01ca02fc31a8109139a00ec315864d1d82111407d40af823202ba09fc109139902be5a38335015e349c0f3818d024a2c345f4812301e203a4510803b0d322ebc0d580a519de2fe41b5834d115a18ac6a0844f172606645ba813f05550d360fc820119aa2e4a0c6cb4701d20cd45e781350caa29945fc40af815e2d1c19a818c815f02bc20984651a4e35341cd40af822602bc2058413127e2d1c19a827903190cd60418123144106365e7841117de0d645a380e9031a335a0f3c36717f1076e49f8091011e020c5f98baf14420cd449c81db03ce0ee411c8e3c866b02441d08bf286372f3c0c6c19f17f105ee28a82170a65012e09e818f010a012c33782330cba198c0c684a502f5012e0cc804a80a32fe43168bf3139a0234373805116ea3a4c5648b0d00720c6c5f6836917de0f0408a8a20863718847664051939a2fcc37381ab06360cd4028431b97de06ac18d8a79066b09d46a8431b97e6273404680e50f3e3e6c5c98b0d0c4218b44e68c6d0782072c77e8a2080a31a6c310808d14f20d4c1b48bed01ca0e3c368831b00a2120c0e58c5f18c6064c5c94333908a379218cc19d011e1a9a170cceb08f90b6e6f383d1080a35d2148c7891861091e2ed8776846f04c4096809700f903763e680b985c202e4223858505b63b1c12682d71af60b141768595035e0374621843d0f620dd411b82470e4508de38982370eb903762ca80dd11a21aec223848d1a2a0a42170c0b905b6161471487d685231d6c614873681730b8478680b8848f10f461487b081731a9418c8f550fae1da43e98f990e8e3e5479882470e12398433b80b905223c643e8431985c20bec369431786f2131a174c013001e015c70e429b821a0a12133c6e7022505d6059811281ef0a6c59c846d1675037621e87b080ab037433f82e909fa1f5c7cc83171c421af421e843b03760b5c02a8d4905da0af412285e50e161c243868f550d5619dc30587cd0f5e1ec43a387d30f76099c07b82910a160ed4213817519ad0c5e33f80dd06071e3c36387d284cb0bc43c740dd85d210ec2fe80dd04ca1b84374843d0f9a1da43e585c31eae1ebc36f86b708421f3a177c58509650b361b18367181d0ace23b84e31de10a9e2378bca854702cc065429d88e62eea14dc46f08e62f5a14cc46f08e6300a137caa708e6) (q (ReplayFast.packedGroup 6 0xa1c032810d127235cc77a80351026237442c801d020205140ba8199958228ec5548aa304c238120bac813129e055e555847315390516546894f152d040640980b301d62b5c4a78adc81d704044a780eb148504065748afd03320b92075c94f06322b92059c0ad0202193432786131b5206741f78a56803b2374020801d01272b842398b12803b02b4080864d0c2e18d43298e75168a294c00e8b1e80832a942398ad0802f06742564011924614940d5858f08663b9a007c03f1d02002c77382c3023e3b9c21885cb0889002e02a8f85007e17fc2e585af0b6216a40bb81450022005c00a80b307be002c0078ea7098a0f5c77a882702ea10e46c28329023e06946688454801f172c7c286e702e9002e0078f851246172c00585250a561b9c24383d300820e0c1a3823900fa04a2005c055001e00540bb8f8512463a9c00580eb05fe13445f18be706c6024c0ce8e8f1b96120c7338c4b08720caa075c5cb0aae12040324011828a248c01f80eb0a2a155c0ab801103d20e4c03241e983d6055c07581450452364c28a803f050e38441118171034a269c0f442299f0a248c633826683d703ac28a8f85007e172c61f81eb0a561b9c105869108660f420f5c5ff02ae00440a280eb0aae1454491803f1d4e2434143806502e207a42b781eb024e10da0f4c14b034a3b0c6a880f50225055e0a280eb0a2a3e1401f85cb04ae14141fc830f00360f4c2958c3f00ea30ac11286231ca503ae02a814502ee3e1401f85ff0b9616bc2d885a905fe13445f18be706c607a45d18093033a03ac12b8505097a0fe42b88abf01be055c243890d050e0c9477a822917bd055e2898f8918562e3c5f08495095903ae5f38be31f0a248c00c801101d6055c289850f00fa35b41a58a1b171e07ec5f083ad13d5055e243828700ca0c940b881da81d700445f38ba3033a2f8c04983631f0a248c0e584f5121a14640f781570a1e01f41cf80eb189a33bc40981fb046507a602a85ff05fe05dc268803f17c63e1437381e8828b015401f8e811a8a03c47c286e702ee17fc2e58145041b0bfc2688be303d311cc59f414589ba1334105820d025100fe22785230a523e1421e892308a616c42d785cb088615c41e9852f0bfe07a41fd83f9007e05040a281bf192e378c17f84d117be2f9c55f8b8f160e2f8424a80ad05b500fe043801b1dea070c01f8827192e0bfc22ac4d103b507a67c289231b7607a2227c5291f0a248c227445380aa05dc227c19103d11116058811288873e144918439186a0fa221ecf8507060df449183e8861f0c3c1fd8586887701543f4442780aa1fd2002c0050d263e82211c37718661bf437a85d30d1d108602a8cf6882b015472c44138a2a08f4299440d80aa17743fb434180aa0d02149c0550525102e02a87e083a3308c2dc41cf839e07444db81cd134507460e981d116c9073e5b88ba3039e271a1e1c3c30e49101e3f182f10f21100656d8b0881bb3944094405580aa03743b484f10fad03762ef80dd00aa165c3b4429d98fe081212dc25b08de0a721f7c0ab0d1a02fa06ec43b01ba0c0a1f6c1a71bdd07ce31281f287c70bec6b143b3886a24ba03cc38300f10ec62828280875f301c2378b4c874f0f5c04343a38c06169479c42a19a320e9c51283b117f905ce0b987ea82b3352421986f681730a841d14055875e16042fd805508761f3202ac159017201543914159875e09640ac87ce817315fc23b80b903660ebc25482c90fae0ecc7ab849a876718042c0895081730ecc05c878e87670ebc35283b282b310f402a860102b1014e029849c875f0ebc3e943b388761e4a0f3c1e700d90ebe1d783e308ce0eca1f1c3e30b520c0a1f1c43b01b90f860b886f281db01d407643d98cea3b4c13143d7802a003c3b143d1825630f423f43cf93a211b44e743cb94f611b453e43c78b4215121e2c2fd0e8d07ee0fd8bea878309342a743bf807a083411c84d887570dac6f542e187ba0b821c2c2e3048509a6070869900023aea0fec58504d20e1a025c1fd00950e063118602853b0a745984311818e044a03cc55f00f20cd2186c0771cc50a864fa8aed040227da146cf59086d06ee1ea846d0bb105262768c2681e703646984099849a00ac17382c48117093416980991b6e3b44634402b80563984790824d058a022c6c640c992e226ac4b9408b8192022c015824d1dca037430140c98b0a00ac0648edb099a13541558533049a06a41428df11b7a3e1c0e281c70c06031c21e801b07d20cac1c040c99b6a07040dd80f3004e03241c58ee281e7093429480c901e60a140a482c5005a06ec0e283ab1751052612680c901e603d42e683dd1a92140c089402b80560a84064c0c9112100ae0a48439005505963a687110eaa1d4c3a784e7197100ae015829f0b0a33ec126830d1a1e0b4c0a48dad1b6a07042dd85ff04fe05840b284a9030f12840c387c70f7a1f243df853b0f81061e0c387d90fc61f846cd8ca6830f0f0c0c387550fee130c3f541878f861c1c30481870e9a357c3a9418785ea11543f987e50fda366c2bd86f0829300ac14f8e1b006200a4254814907d1027e73287d9088e1f8a015c4a9049a1614707802b0cc210fa015c02b1c1e12a4773843e80570934015803306da0f84245838508623b1c16282d7048607141888920805716a4126858504b2) (ReplayFast.packedGroup 6 0x1daa049c5a5011a01ac04985630bd60b02049c72500a20b4404c876a811b158c16e83e280d71694205405d8b72002c2d940578b8a0b0c16084d5038e09541a2404784ee014201fcbb1161e2f4c30e89d0806b11cc466400f9b4a3c12005c03500160b8c035800f0b9616bc1d98431087209ac058811300ba015c6cf82831cd613d4023803f03dd01ae2ff800b006a003c2d785b10a8a172c1d984811d3215c40964035801e002c2e585af006a10c40fe80b10872044c281803508c2003c2e58035086202c42d7800b087207f408989390a0a0ce41d9803f008e10542e581fd0672083428a85cb03fa09ac12c842b0b52089448a845b08be124c2db8d5310b2266c46e806b0802075c78280b50c6e00ec6d48a1e808f1494295856c807f133426a856d1d0100d6005803f04e2003c2d885af0b963ac425e857100820b2c0968035025500fe00580410b6216bc2e58eb1097a15c41658439001e04b4095803f0529010616c8ee6807f09d401ac5ff05fe086c10e80750296005e2e58c1d0505004e0e18046801f002c0078017036e135416b84dd037a06e401a82ff053e23fc76c81af0266172c2d78297021610e40bf83c7066a14141358013048a08b426880410fba00fc3a44041808200fc3d8875712861d82020c7b1103a250c3ff403f8a0e1664764403588c21d8a00bc00f09ba1354266800b053e042c08280171d620b2c14281410ec605ac5d481c3123a35ac14340178b6216bc00585cb078e15c408481050216003c12c842b0862047c08e8339006a3a04104803f082a012c4d68017051e282c5778a5d006e02d2002ca1b157e2f840028be2807f105401f4035801611842e585af086209ac19c811d023e117c1e3829f1b0a042c00784d50a5e2be46a18012801f002c14f85cb0b5e0ecc01a800f08c2116c22f8431023e047419c850504d607f4671824f0302343c009c4d1021207b40e783c2801f002c2d783b3002616bc00583b3006a003c21b40358b96149410340138b96146a007c5b10b5e002c08585cb020a0fcc2b88ee7053e09642158d8502120d4c2628415001e004a00bca37152621dc4c3400f88da003c5624013958e272c5fa8a7717562fc4046819d01e5002e005810b0016040400981ad1f0a248c1f983fb1e920ae42d885af0b960a8c2b7868107f20abc21582dd071610c421a84390222146c191848b02e200d424988591216204c2d4825b03ae010400b8b5708da2d4a020c25b032a21644858813002e05140208ec5181500d60b885cb05462164491838b1216204c7c282af085634bc6b6817510b2242c12d897919ad004e2d885af0202172c0058505056e1b8c2b886f7021604a400985250a561592009c5cb0202169c0058505056e0aec37b84330a3610e42d88f8504a60b7444a882706562164088810f0b5e1b8c2b8810b025209544918dbb055e10ac2d4890b0126004c01a807506920c9448a80b302ae05d64098b250c0e18f432480fd03262a2a0abc90b10b2204c0a283c319ae0d5411781c88167242c42c881303ca07340ab80b302ea335a0f2c813163e2a740598ad681270cac215801b00fa0c540fc834f0926242c42c88130b5207240eb81e51216204c2d4894f1666024c5a9899f032a0d7202ac05507450c9602a838082cb01540b2418780aa061a0bbc05502ed0c6e02a8ca88633015436b430f80aa2052175c05518b5013e02a804e85cb01542de42db80aa20aa16ac05519e509de02a860284cf01543f7425780aa1cba124c0550f3108ce02a87c6845301543fb422380aa0baa0f5c055087d07a602a87d483cb242c0a2c8591026253c04980fd0c9a184c0ca814483af073400b8b6708e62c6a0e6cb1f08e62dea0e4c90b10b2204c1aa81c915522ba44d28b79007202ca0e4c1951a79040602a800b05d607246dd843902020764740819992463e141f4410180aa002c17581c90b96141427a85ff048a10e46dd82c9052e042c08881cd088210cc08080eb07a6053427b850f062601543d8819903ca1d7c0eb8822833301543a087a50f4609940cc41e59b4213a437e86fb0d5219d413b82490ef5073602a82eb09ea10e46dd85cb086e248c7c284d307d23a9c16a847f16f907262ff805500160bac21a8101021610c41fc83fb010e172c28d82ff053209943eb41998f6213a4302831b0afa1d92080c5cb090103ae0f28f3e80d729342398a748097037c7b6403f97c6271c5838a1b150a2afa00ecdb3047a0722008c037150500162028004801f11b406f8403161230644e4400b807e002c008800f1d4e3a041578f85124610ac7738e090586049408f801d0a26143c7c4841f024e0d3c08688dd055e204c02580eb043e01aa075c0eb01fa185c3298101166605162398bbc8203063c62b8e75156503ae57f818f15e901ae075861300d503ae57f82e515c1012e40988dd1d020b1470482af0b52012c1b3814502ea31dc6e586430906399c74a8193020203aa0c9cadf148105d60ce819315d9051605680fd0c9a190435681451036120c257819d0326379c5c141458c9e19346d48d410c2606745ae404b9026237470482af0b5205d41b38dcb0906399c74a804b01fa0514327404b93d22a445498a8d151e07340254175833a064c5574145902616a477a882710b605d401d819902030e946b9401d9d0210ac2d48487121a)))) (q (q (ReplayFast.packedGroup 6 0x2b3a022c41500a1010e2948ab48053118428880291c6a0112014c06b01860e44021802900da01fc3878e511cf901fe0bb8f55054e2cda014c02900db0f6c022402980520fcc022c3911cc100a6090804305fa01ac0618391085610dc265810f02220114014870f1cc100a603f802904463d540e5824118e601b4058846f138637ec53740b193322804414832c80db2b642378b02808b030c021810f1496044421b837d09ba048417e806d0a2201ac1c8842b008a17c449782231eaa072c07b852f1bae0fa44808f3f06a60dac2d58e3314b603543038613014e192430f80b1016e11bc56c40b798d60ea407d40b1960631ac4e14045822210dc1be812100860bf403680c3072210ac2d285eb1cfe0a346eb83e901aa00c40538243070a072c7aa8e0106422c0c37c8dce80870bf41c885c9054a36f47c385850e1e3ac4058827300863d242b88cef016e17ac4ef828c80870e4428882a504e609c47c3870f059601b41a482591b7a030c2e4812b025a18444098e3d0ac2011402185f1093a03ac28d8d6d0716067410f825b121625e474840b187220a94758870f00da03f4058406d827601b2058c0c3072236f4096856102560a94758870f1f0e0b2c30888d9008a044c0588c6704ea064c39e412d88ba3cf430840fd9ca205a2061c1c702160e4407e856f020a030c2a7817681871584082856f0722153c28885f1018604241c8812c81fb030c16583910a22172421b83890212041407e85f1050605dc096c2a51eaa2f2c5358bc902ae14bc5a08117173a046c55d8bcd0f4e1a9a07ec5630bd6153c0e740c38722144434a40a3803e04b4082810b07223ce42b1854f054a3d545e9846d17a1007e0968109020a042c04b81eb0856007c07e817d160e2afc02589c70806306200fc0c3025a028c085809703d63b9c0828acb14fa2f9410381770b52007c75882811b3e0dac5ff40fd825a030c04b81eb059610ac084805502623b5407e8b11159a1c144e940c3812e07ac096810502163e4c061817d9dce09dc0bb800b1cf9030e5f2846d17c5025e21c812d0262025c1c68055020a042409b8183094225245878a7d13a2081c2d481fd17fe079c60183ab1c1e343c0be80c283fb01542508acb161e02b41044183826201ec1e483bd0306081c13b8f8a83070154624831f184639542cf849e818713cc06181831a1d03060608a3482eb07ac6d682bc80ab05d420c813100aa17d4603846d180a10a41de8e2b057905d66e28d23083204b42d485a10cc207f40f5810b020a042410c8137027233ec0ba8be714e62afc1b3837a82eb00cc1b583690676383471882bc806700cc6cf8174843304b40828acb14fa08361ff8d668413037c6f38359080a1aba103c277180d07f66918dc51a560b1a0f3c0e50665079618d83b90e45075e7c787cd0fae329414941d384460bac5f241d19736301c1008a30839f05dc02841cd87ba0dfa0e4c3051d6e07420e3c10b1dcd070e28a83be80a7158c029408f811e09a20e0c6150f59051e2b1814682930dd428585e70e0e1ad4216854b0a8e05220dfc2ed0c7506ee2d08f7e835b142460f419d8bb206ec2378a4e832709fc207846f03262654410416981e236f41528f87124a00ca05fce51022501be07280bf0c621a7c066835f00dd03fe07f8a0681fb34ec6004021806e3ec4010804c8123038475e406b80d63442046c19b012209dc2d381e700d60bec7908dd31e72110407e808d0fce10943ec408d811a1ef43a4876b0846102a046c08d084a1dcc3e284230ea103f604882771e3e374c39e4091855e06b4048810b023e046c0848117020a0f0477382a51eaa2c1450c89c5157a3b3c04080ad01f2193c3108dd503d5024604c8f55033a066c0d68099054a2cf404887d7054a2cf458282af01fa06fc2238bda81fb0a9459e8b05055e03f430b865302d22f6c0928e75157905a6327862d02d2048450c844d12c905a63268641157a112c62e40918112024404189c517b228641d08e3d02d224e20dfc127024a286455e8083007602b407c864d0c9e19043168c5d08a225920decd9b0ba106e61dd841108d506b60cd819d1b1a1f5c1528f951f2d067603582fb19fd066e0cd869703d5066e7868e211b1e1a5c34082f70b8a066c2b785a71b7627e40f487cb0fae1e043d88f4b0f75066e2b1855b05ee14540e082a90bc613bc65882bf094e0b7c34e822a807f00fc5f2419584c20fc20c9cb2b04ea07b44cb8b1b03a61c8a0bac8fd05d505c607881a50555005e0df81c3002d055e48e839d059607aa0a5c24119d90516250895e82030e8408940ff88e628ba079c1d301fd02ce29f8d76816313d41d38226805f00bc0138350806b00d44a240938a163d3a03ec6b50c1212d2035c09300d6168c2ce85a50ac6169c17d81e71e42368c16082c7054a071c2d682371ca238bc675811500fa3a1435f807f053203dc12d82890ece1db40cd8a6115e62e6419782b51645026616c8098812717bc049806b0b3a16942b185a703ce3c8416087830592175437a86b30f9a1b24400409380d61674046c425084d01ae2d1859d0b4a158c2a9806b0fba1f7c2ba808d0e4a024c3a482f9059234e437d867505b208643b5858d04c63c3c3ed409380d6169404687250b3a1f7c2ba85a30fba154c04982c91a721bf437d86cf1d121f6c27783d905b2) (q (ReplayFast.packedGroup 6 0xe340328021000209dc1f383e51cc20ffc0448137020a020c56a8117022a0202044c00304ee2d640748089073a30341af83ff011e2b540688e0f0316335a047c00304ee35a458b40839ace2a1a040cc071462360c0ff81d103460032037c00306ad00a6152802880cb000c3eb844d0f7500f600184488043397c0018021000209dc01e8109021a2b8c52a80ab1cfe32445288b51169e01bc5ad404d80060af201ec00304ee268409b810b020a011c4c98983007a26341f8825904ba09840c9403d815604dc08b811513a625f476782b101f2193431a8009138a05c44d98daf0402096415687468043000c0008277026600841908001007a000c099800104ee39fc0018111008e00041cd81eb1dce05dc7c38e7c807b000c0888277029500a67aa8bda804304cc08683208003000c13b8021000200a4086803d1342214c4ec8993009a0e5421c846b07fe317431e86511cea32bc1708278807b000c014810f008e09dc0008021007a0ffc032403d821a00f406d8089009a0e346ad403d95c6037c026803901c60e340c2863f169a33c40938c151d9500a60018001004209dc01e808107fe116c0f5838d0106011c0888d67130600a4524408387fe020c1d08d6712b9020e16481128103000c032c1b508d500f60018001004209dc730820d14a900a610788328003000c0008277005228fc0868003000209dc0148a9b00422a9c4c680e9007a01360da81ea807b02241c68c828053000c01e802904ee048c092804d021e279c5408a49007603a404d404d800609dc0918021024a011c08980dd0006048c60a812508b602340268b1113a60a4c0748003026a053c3eb8653113a352a026c00309a2339420a403d800609dc010812515c62d3452a810f008e0ac4046878e8053000c13b80210052043452a4029800609dc0918125021a279c4ae808301d229446488c09009a335c544819f14e10006001802104ee00040148123140e27f407080ab01fe00f4528839b19220e845158a2d146603342428b21090628246998278807b000c13b81230042281c4fe897d011e171a014c00304ee000405d8021154e27cc54d80ab0052116c01e898d022602241648080807b228c01e80951c7a10e40328433090100a60018277000227cc0938acd153602ac0108aa7088200a471e81110336011c158879b0f261e34077850906ee1aac1da80908053000c13b80bb00422a9c67a8a9b00522632047c039015633c431986171d4a3e7407c81cb04b20abc1a04029811231bc3298cf11bea07aa000c0030002011c01481110006008413b808f15c62d344d080ab01ca023426881f91f6239cc315408f80060084033812904ee03840478b11132600dc04dc08d09a207e47c6408f8006038413b80670042305401d80ab011e274c4ec8699001a27740da846b03720ffc06889d7011a1344037823d06da2752047c0ab011e116c040408f800602340eb402980060004023802104ee04945538a9b010602ac088898d0052020422d81ea8103000c220846b0856373c1878817100216540d64029871a217a000c0030176008413b82c9022600040928aa71536020c73c8abd000609dc5538eeb04b23a1c1cd826e8003000c05d80210592044c0338277025202045718b110106038471186530cae18cc3388029160a097400481e3011e0004575800d1f1a07e404e402980060084094827702e200a457b800d141a063c11a40818006019c0108277007602045a6808301c239e45ea8171005228347c64081800602ac01d8067004209dc15880f90c9a185c31a865308b201340738b3c809b000c13b8171005207dc5068746805303c476d4021800609dc09c811f023a046408581050212011c0148acd13e628fc54d898d00760ac4055808111aa240c006864d0c9e18d4316862108b201340108abd0352026a014c0030216011c0848105023a047c09c82770052279c5408a4913060ac4056808111aa240c006864f0c5a18841458eab004229c40d28a628053000c08580470212047408f827701b2067401489fd1d9e0ac41f7419d833a06d622d8e60833b000c0858047021204dc13b846b07fe0fc4412825904ba098431f8cf103d60e346b881939352299c4e241858dba037c326864101c5057e082810b1d62153a09dc0030f9103de2e584ef02be0f4a052c45f027500a600182771451000e0f480a50052000c0f540a5814a03da080c7bb0f9a1da439184230e8d03de04687bb00521f343c783771cc2144468682ed0fa615d412583c504421c8c28681b50dda1da407b8d7f0f9d03de2df82b28187077c08940a59a2617fc28885c905fa030c0c288030b1202941f285bb18ce0e2c08081d901ed061601481ea8307042c162417d9dc207aa0b4c0d702d205f42058ddd045105f644e824682d337a421d40d781ae07aa0b0c7cf1afe10520abc4390f61052e099810112a904b62068db10e610486223812d0e0e3254090807d0f623ca420a412d84ca12ea090c707192a01f43d882c91e360baa058c2e3036e13d411c81ef02c23574166814b0b4202c40c2873b0c96049c0908dc68163161419f8d0f1b3e02c207ec71f0e4e325412b40f789e60e541e940eb9b661312061c5110bfe16742f9405585fe134402a40b789a20bfc1d740b18b720e3c716407f84ee14c2036cd450b7501ae68382030806) (ReplayFast.packedGroup 6 0x3240e0800f11f500462328001026e04e40f5811900060424008803b066e3be41b28c75083900ee00080450b750046232800103d604742208003020a042c0848139026e04cc00883d50a5e383c1ce847509161b0c304803d0076011c048403d826e07ac008811908ca000470785a113de04cc22083d508ea1b04610839d0916148c2978003020a042c0848053007a0bac2ad85b1156231940ed40538216042478d81ed1c960124025c5e71b32097a01ec2eb125a050c0ed403b81b6068413e81ed01ce00de3c081bc804708f474f401188ca00042d0813702720ffc0f584f30232047400181050216042420e8f0101820d9414884c906160a0c008801f8122038c073812100910046264878910b2122c2d4801f0daa0fb42828e8f0046278c4bf8a7f14da29ec0cf801080472014030401f85d6321c50d89c700962f7c5f3835b16e1000e082810b021204e40cd874701ae382404680231b1a0b0440482c31af23d4c01e84d50136007c08e8119006e01b40298f0903120e2c6d681fb00061ec201bc2c10ab6382415783ff00ae06240f58301071a13e40b7803b143629cc4e38b07171e2dc401b80ab00d500ee01d8a95131e291457880cf15cd00ee01d8a3913c625fc52f8a59015a00dc035c13d1b8500ee01d89a3032a262201dc0ab1206193432786410c4220946b889ec803f042c0cd8023007a026c16085630ab6035c2e682af020a042409c801f0b16045409f81eb071a012417289d114fa2c3c0418be48047042c046819b020a042409c811f022e046c03581eb071a008c2d08d868047035c157808f00ea00ec54c89fb1322291c6b8861f0c6a008a01dc03b147a26044f280ad1b9a240a01dc08312f6039401d83ee810702ac481864d0c9e18d431084591ae2217450b838b142501d656389cb143a2c2c53b80a900722da46b8406b8236047c032cd1b03d500f608582c10ab620246c680d703361d1c0f584f91b3601243c086db0ba1007e08582c309aa0b042b18f531af238240cd8109026208dc029830d0079002e2b383eb027202046cf829f0016066c28a84f30b0639240768f290612042c0828cc7136a05ac0a0822b19760edc1e9811501460dc407180e71b36019400f80ee80cb175c37a86b3009a10b2023c08103ee3a7c62a81a506d6188c7d1400d82121b9c0d580f50a5e16c42d7800b017a0e1c70581e10ae20ce4128800d067a00f618f81ea801b14bc05e852b0a4a023c01e813105da01bc05d820b193e00343d8403d842211fc687821700ea327c60d830706dd007e048812105a900363e68375071a0034041801f09762504090870b01fa152c1248f450465007e09d806500d603bc02780cd0dfe12fc09181b3096232b2006c19b0e8e035c00680f102760194261804e801b0e346cc870b0e0e03f43048149036210ec3df80b30981001e000803d000e0344053800d047a011a006c01f1cfe000401e800701a2029c1cd80d30b4202dc1578747013216ec76181991a8a032c687838d1c3e105c11889011d7e0c8400680391d9637646f040a78b4235342dd403d807a066c00f8e7f000203ec06b80a710220e7424580de814f00f404c801f1cfe029c00040fb807a026400f8e7f000210e4053c1990b7500f601e801f016e007c73f800119ce07e40238239024a03ec053832081f70e841cb40a7803e28c473f80371b063ec41c686291bae185c0f5842b0256035405380fb1d7d0496000801f1cfe339c02385bb0a5a05ec0e183950642375c6a28259187a39445ac884d150d000e00181688247000c096407f800601fa05bc003016d01560018054812f000c04b40ff800605d207cc00303c903c600187ea81df000c20640e780061082071c00302e5027e001809e81c3000c0b240df8006061a06ec0030605036e00181be819b000c1a140bb80060d1a057c0030635026e0018318812b000c336409180061342047c0030941022600188c28107000c16d4081800609da037c00305fd01b6001846a80d7000c3cd4065800608a2027c0030e61012600187d6808f14540008f591006387c21b81ea805313cc209401f800600a40858001026e007c17382c31c3e3be421b8539020a3e4c01085bb0356351462784d105d221b428a822b0b4204540a2401f8006000409b81391c3e041401485bb02160084160804503d610dc26e828d0a4e0fa41b58c470c4600c40368927008e08ac08a801f000601ac2034047800204dc09c8e1f005216ec0858021058201141f4836b188e00f403740458006042408584f307ca383c1ce84130dce00cc0d4848b08a900a6001810b021200a40008ee31e76387c1468539022e339c76f80210b7612840c181eb0a6e392428a80088053000c0008e1f005210dc0578ef906d6045c0038105089201ac0418ad48053000c1768001026600a406b819b0e8e35ac0f8818305ce1f5c1ea850b009a30da014c003026e0bfc28a80290a6213cc0f540298476383c0f540218ab6158c2d9400980060bfc26881d28003000c010827700ca00040048b17007207ac024800304ee2c5c2158029011a09640af80b716b23814543810f04f60112004c065004200040408e61071a0ffc0018277182e39fc09c810b020a011c5438b1701ca23ec055861f0c3618d4320864900123c14071890317b6096456a804f1d0e1b2c67740818006))) (q (ReplayFast.packedGroup 6 0xa7479840078336001403680d7000e093416c802b1a8e3a0404582d31da2028402f80bf0255001e002808f01ae04040f4400582ae00240f484e9071a172c000800b02ee368437a8c21000a001c28a807b187e02946dd845f0086152403c400b801207a427480010102002c37a8c210022001a005cd5f02c2175a003c0490016001c64c87ca8017164c21787fc800b012400282650b2500260f484e90092066c3a38cbf0e0e18242eb85d101660b2429e8ee71ec23c743dd844105ae0dcc2e08722800f0bc43c640018026026400580070012000400982ef08b610e43d8801707aa01243dd87d106621f2a00bc00b0002004c012829f0012001c0f482ef0856005c013831318ea00a408f811d020a042c0108539124e0a141738361029a059c75a81dd012207543e0402984b21eac4ec8039005209cc4ab80e5016900a602881130622191c17381f50829005e0f4810902221eac028878f059e0ac43918017025d009e00580010916004c012829f0012001c21c87b105de10ac013811f023a041408580210a72249c142810706c23ad40488c0500e6274a013c2590f56244c4ec80391c0a255c08780c70c8e014407480f30e7d009600585bb0001008e08681110501005e75a806e8027004c176800b000e002422081e908721ec42748f1d1ce20122009c00903d2004c16481771dd23c7421c87470f6221d402440138016001c004845b088200040f480130d7a066c3a385c508721ec46d086f5004a005c7128d0f099a051c16340179842005c011804e804b002c6518000804706c427485bf012a183409d401799b61f0c3ee401380a20d04088810f0216072c004842b00261eac4ec89571bf620ec5018b548027002c00085bb001210e40cc400b80120e0c6dd845f19360fec009807b12220bb400540138012009c048800b8012009c05283410026117c0f48c070016042c028801701dd002e004845f075d002601187d3001205f4057400982fa00246738049004a066c005802f068212041ca891e804b1d1c0f4817d001201340148025005a0bcc3c7402d9e3a3664383860902aa1752012c17d0a1607a4004804d005200941778d7f0122012c38386091b7d00960f480910f1e009439140298b42035c04c8d1f1e3a165417a8d9b1b11008e2d4808d01b9005e164844b000630d40528f610e4a0b3c3c84013804e36ec1fc85610ade117c1c18c9b014a144c2e5808900de253400b84e508fa03dc0a9822502fe318c0118012804f36ec2ac845f070602940cd8ee70322010471d811109de023468e83e109660cd44548efe8047044414d401b82123122008cdbb0ab2158402e400f87ba009c0168513104e0a1c121809d119e057406280c2801b035c0ac8c9a801714542798807005100260368006800b1df43ad86590f41000e002811f023607ac68d804d0012001408f81eb022e000c082810b02120e3400584151e3601ba005c9cb161629dc5f88ac701b20cca004c005023e046c0f58d1b000e13cc1c681370272002408b8003020a042c0848e0f07ca0e54291800b0b423c0c037400b8316001c297808f00162fd453b8ac7010a22ea005c0331e120a0401d806e8013001408d811f00ca0002002c1eb000a02047708000800b0024002800300163ccc68d811500a9002e09b813900120e34002800302160424005800d00aa024408a800f01820a841e78dd101fe289a007c3e501fe2f94019803e801b1684279838d0216042428a8d930a6a383c1f289ef02a2202c08a804d0019002e00481090216000c002838d000e14bc0078115017a034c0058011009a00ea008c38d000a000c082810901220f3c1e5804d1806079c587400b8b4204e4082810b021216144f88d85063a0cfc67d89270016090c02d815b0035002e076800b0505003e00385a100aa06ec007841a80130014001810b021204dc099800907aa0f740008007011e14bc23a86c30046025c00880d48047039c04880e31b26005620a807c80232524267803e8013001408480090102000428983c918923d8c72a4009800a000c0848139026e002408a8011002a0f24624831f126a167c4654015817a13cc0038ceb0a4a0f4c108847f0732343c11e8c1b06dd004627985350a2a024404b4009826e001405e838d0006041408581090262346c003808f001213140068585042a162c2b083b0801b074c17589cb143a2eac0ff8d828013001468d808f000e04c409b80bd000604140858109001a00446c280eb004627c40044011871a00c42c1831d020600ec4888139002a05b40c08010807707e46c982eb1396360c50e4011848602440e58a7d161e2f4c5bb82131729003600686e7099e0c241fe4005821204e409b811d03d613cc002806d0a260f741bc8c49079a395449a8c2f06d232dc03f81ab039100160f584f3023a000c0858109027204dc23280010022156470d8e1f000a14bc70783e5073a011c6f881a9006602440ed400588ca00040088e1f1c3607ac08e8003000a024474f800f80160782002c01108120fdc1fa8137027211940008e1f1c36159c0f584f302320474001810b02120014019836f0732003c04381f2801f119400081eb0272042408581370022386c00181190812047400280330b0600c43118e1f09e60e34220810502660bac0778259124e002c1c585350a0230dc74780e10172) (q (ReplayFast.packedGroup 4 0x1e00280010102000c058826d0b42233c620400583d201243c78d970699000e00280490002020400187b103d2027c0038f57192a32cc6168cdb0ae615ec3e887cf0b3e2202003c0050f99000e0f48003000e0014004c04902421f32001c0070092099400180050f9a01244688f570d76065c3dd400386f2000404080051b5a0f74279800900c609047928003001619140b1800f1ca9002e0028009000636b411f83dd000e0124005806f11da322401a83b68017019c004806300020204687831f024e0024031831f0882001400183dd1b5a001c02488ed0d8a1c2c3358035076e23b411681af040a1d1a004c001010236b400384f31dde01bc004807700e23bf41c582430aaa3c2401881a7076e007441389bb0032035419381cd1892008c1758ab08013001c0378001010236b4777837907ba19140058d0f001230bc2ae801b076e04a44dd80d4801713cc2d58f2f104e395472140099b5a3bbc28984f31a1e396c0348c490716090c02c855500620edc0c6801c800f01242798007062e0014000808101ae00243a3850b088236b42e683b7038a0de428986731a1e01a42f0838b0b1e1c1c0d38609104e228401b81e8801336b411685cd076e06bc1bc84f3062e0f7428983c91a3614843a3806719820e2c0188f0903920734160859505da) (ReplayFast.packedGroup 3 0x387cd03d200240018005001a01240008081088e12ec383807d0e460b44788876880130014024819b1f29001e0028003000e0bb437140078006001421c87b1001a0124000808103361d1c22d8c9b0dee0dc40bc80070b2a095c2768c2708ee099a003c0010102000c002845b0dee19842b9804903361d1c21c88750f6100160018005001630d40f480050092001c004844709760054383400983d217e402480090f261d2c0498726800b00040408003000a0f1c3e680010102000c00283c703d2002c02484bb0f1e1c1c2a186091abe03e2005c0010102000c00283c7003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22812 : (runProg 6 (evenMask 217) (s22812,get4 s22812 0) p22812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u79 := (R (R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96) u106 106)
  have u27 := (R (R (R (R (R Z5433 u32 32) u42 42) u91 91) u96 96) u106 106)
  have u48 := (R (R (R (R (R Z5610 u32 32) u42 42) u96 96) u106 106) u112 112)
  have good : Claims4 f s22812 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5714 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,Z6935,Z1146,Z1146⟩,⟨(R u44 Z2194 44),(R Z7781 u64 64),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u4 Z335 4),Z6146,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R Z7144 u64 64),Z1337,Z1337⟩,(R u121 (R u117 Z2551 117) 121),Z3589⟩,⟨⟨(R Z624 u14 14),Z6428,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1659,(R (R Z7342 u64 64) u77 77),Z1659,Z1659⟩,Z2806,Z3879⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6745,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u117 Z1909 117),Z7568,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2973 121),(R (R Z5376 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5787 u42 42) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,(R Z7000 u64 64),Z1176,Z1176⟩,Z2241,Z3376⟩,⟨⟨(R u68 Z377 68),(R Z6230 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1436,Z7192,Z1436,Z1436⟩,(R Z2663 u116 116),Z3644⟩,⟨⟨(R u79 Z748 79),Z6502,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,Z7412,Z1750,Z1750⟩,(R u117 Z2848 117),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z6792 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u110 Z1965 110),(R Z7642 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u121 Z3028 121),(R (R Z5542 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5990,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1224 120),(R Z7053 u77 77),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2401,Z3425⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z6298,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R Z1496 u77 77),Z7249,(R Z1496 u77 77),(R Z1496 u77 77)⟩,(R u53 Z2735 53),Z3758⟩,⟨⟨(R u65 Z843 65),Z6570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z7447,Z1802,Z1802⟩,(R u57 Z2917 57),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z6832,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z7686 u64 64),Z2013,Z2013⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z6066,Z270,Z270⟩,⟨Z1305,Z7104,Z1305,Z1305⟩,(R u79 Z2443 79),Z3495⟩,⟨⟨(R u4 Z557 4),Z6350,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1536 78),(R (R Z7305 u77 77) u116 116),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2753,Z3833⟩,⟨⟨Z901,Z6664,Z901,Z901⟩,⟨(R u4 Z1834 4),Z7501,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2937 121),(R (R Z5276 u42 42) u106 106)⟩,⟨⟨Z1114,Z6889,Z1114,Z1114⟩,⟨(R u120 Z2062 120),Z7734,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R Z3232 u64 64),(R (R Z5623 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1156,(R Z6958 u64 64),Z1156,Z1156⟩,⟨Z2226,(R Z7802 u64 64),Z2226,Z2226⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R Z6166 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1346 27),(R (R Z7172 u64 64) u116 116),(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2585,Z3595⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6450,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u65 Z1694 65),(R Z7356 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2820 53),Z3883⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6755,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1917 117),Z7578,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2979 121),Z5403⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,(R Z7008 u64 64),Z1180,Z1180⟩,(R u44 (R Z2266 u42 42) 44),Z3384⟩,⟨⟨(R u1 Z389 1),(R Z6242 u77 77),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1444 u91 91),Z7207,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2681,Z3675⟩,⟨⟨(R u79 (R Z752 u77 77) 79),(R Z6526 u116 116),(R u79 (R Z752 u77 77) 79),(R u79 (R Z752 u77 77) 79)⟩,⟨(R (R Z1763 u66 66) u106 106),Z7423,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u120 Z2899 120),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z6805 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,Z7646,Z1977,Z1977⟩,Z3052,Z5564⟩⟩,⟨⟨⟨Z228,Z6006,Z228,Z228⟩,⟨(R u57 Z1242 57),(R (R Z7067 u64 64) u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u48 Z2406 48),Z3441⟩,⟨⟨(R u78 Z478 78),Z6310,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1500,(R Z7256 u64 64),Z1500,Z1500⟩,(R u117 Z2739 117),Z3778⟩,⟨⟨(R u65 Z854 65),Z6592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u67 67),Z7455,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u57 Z2922 57),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1070,Z6842,Z1070,Z1070⟩,⟨Z2024,Z7691,Z2024,Z2024⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z6080,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1315,(R Z7117 u64 64),Z1315,Z1315⟩,(R u79 Z2447 79),Z3539⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z6366,(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u78 Z1546 78),(R Z7312 u77 77),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2761 53),Z3854⟩,⟨⟨(R Z911 u66 66),(R Z6702 u116 116),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1848 68),Z7509,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2941 121),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1119,(R Z6901 u77 77),Z1119,Z1119⟩,⟨(R Z2078 u112 112),(R Z7740 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3237,(R (R Z5630 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5756 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z6976,Z1161,Z1161⟩,⟨Z2233,(R Z7822 u64 64),Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u4 Z352 4),Z6186,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1363 27),(R Z7176 u77 77),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2611,Z3602⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6466,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1706,(R (R Z7369 u64 64) u77 77),Z1706,Z1706⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z6776 u77 77),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),Z7590,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3010 57),(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5958,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z7035 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u110 Z2322 110),Z3412⟩,⟨⟨(R u65 Z421 65),(R Z6262 u77 77),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z7217,Z1450,Z1450⟩,(R u53 Z2721 53),Z3726⟩,⟨⟨(R u79 (R Z757 u77 77) 79),Z6542,(R u79 (R Z757 u77 77) 79),(R u79 (R Z757 u77 77) 79)⟩,⟨Z1782,Z7431,Z1782,Z1782⟩,(R u120 (R Z2906 u116 116) 120),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z6811,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,Z7657,Z1995,Z1995⟩,Z3091,(R (R (R (R Z5588 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z6026 u64 64),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1271 121),Z7079,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2413,Z3469⟩,⟨⟨(R u79 Z526 79),Z6322,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1518,(R Z7281 u116 116),Z1518,Z1518⟩,(R u117 Z2743 117),Z3795⟩,⟨⟨(R Z885 u2 2),Z6618,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1817 u67 67),(R Z7473 u64 64),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u57 Z2929 57),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z1090,Z6853,Z1090,Z1090⟩,⟨Z2028,Z7699,Z2028,Z2028⟩,(R (R Z3179 u46 46) u64 64),(R (R (R (R Z5612 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u79 Z316 79),Z6114,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1325,(R Z7127 u64 64),Z1325,Z1325⟩,(R u48 Z2463 48),Z3548⟩,⟨⟨(R u68 Z580 68),Z6390,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1566 27),(R Z7323 u77 77),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 (R u117 Z2781 117) 120),Z3866⟩,⟨⟨(R Z916 u66 66),Z6718,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1871,Z7522,Z1871,Z1871⟩,(R u121 Z2945 121),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z1125,(R Z6915 u116 116),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z7756,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3258,(R (R Z5644 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5774 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R Z6991 u64 64),Z1167,Z1167⟩,⟨(R Z2237 u108 108),(R (R Z7842 u64 64) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3359⟩,⟨⟨(R u68 Z366 68),Z6210,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1398 27),(R Z7185 u77 77),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2639,Z3635⟩,⟨⟨(R u79 Z738 79),(R Z6491 u64 64),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1736 u2 2) u42 42),Z7398,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u117 Z2844 117),Z5082⟩,⟨⟨(R u4 Z986 4),Z6782,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u110 Z1955 110),Z7615,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5974,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 Z1212 120),Z7044,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u110 (R u78 Z2383 78) 110),Z3418⟩,⟨⟨(R Z436 u77 77),(R Z6282 u77 77),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1475,(R Z7237 u64 64),Z1475,Z1475⟩,(R u53 Z2726 53),Z3738⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6560,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1790 u3 3),Z7438,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u120 (R Z2910 u116 116) 120),(R (R Z5151 u42 42) u106 106)⟩,⟨⟨(R u117 Z1056 117),Z6823,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2007,(R Z7672 u64 64),Z2007,Z2007⟩,(R (R Z3102 u108 108) u116 116),(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6044,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1288,Z7086,Z1288,Z1288⟩,Z2439,Z3488⟩,⟨⟨(R u4 Z548 4),Z6340,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),(R Z7296 u77 77),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2748 117),Z3803⟩,⟨⟨Z894,Z6642,Z894,Z894⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z7487 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u121 Z2933 121),Z5263⟩,⟨⟨Z1104,(R Z6873 u64 64),Z1104,Z1104⟩,⟨(R u48 Z2032 48),(R Z7722 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3183 u46 46),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,Z6130,Z323,Z323⟩,⟨Z1330,(R Z7136 u64 64),Z1330,Z1330⟩,(R u57 (R u53 Z2518 53) 57),Z3577⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6406,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1594,(R Z7333 u77 77),Z1594,Z1594⟩,(R u117 Z2785 117),Z3875⟩,⟨⟨(R u27 Z935 27),Z6722,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1900 117),(R Z7544 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2950 57),(R (R Z5353 u42 42) u106 106)⟩,⟨⟨Z1129,(R Z6923 u77 77),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R Z7768 u64 64) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3263,(R (R Z5669 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5715 u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1151,Z6940,Z1151,Z1151⟩,⟨(R u44 Z2196 44),Z7784,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u4 Z339 4),Z6158,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1338,Z7160,Z1338,Z1338⟩,Z2560,Z3591⟩,⟨⟨(R u78 Z689 78),Z6438,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),(R Z7350 u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2817 53),Z3880⟩,⟨⟨(R Z966 u67 67),(R Z6747 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u117 Z1911 117),Z7571,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2974 121),(R (R Z5379 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5788 u42 42) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,Z7002,Z1177,Z1177⟩,(R u48 (R u44 Z2247 44) 48),Z3378⟩,⟨⟨(R u68 Z378 68),(R Z6232 u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7194,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2668,Z3647⟩,⟨⟨(R u79 Z749 79),Z6510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u66 66) u106 106),Z7420,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u120 Z2893 120),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6797,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z7643,Z1966,Z1966⟩,(R u121 Z3036 121),(R (R Z5549 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5994,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1229 u96 96),(R Z7054 u77 77),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u48 Z2402 48),Z3427⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z6300,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R Z1497 u77 77),Z7250,(R Z1497 u77 77),(R Z1497 u77 77)⟩,(R u53 Z2736 53),Z3759⟩,⟨⟨(R u65 Z845 65),Z6578,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z7450,Z1803,Z1803⟩,(R u57 Z2918 57),Z5227⟩,⟨⟨(R u117 Z1065 117),Z6836,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,(R (R Z7687 u64 64) u116 116),Z2016,Z2016⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6070,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1310,(R Z7106 u64 64),Z1310,Z1310⟩,Z2444,Z3501⟩,⟨⟨(R u4 Z560 4),Z6354,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1543 78),(R (R Z7306 u64 64) u77 77),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2758 53),Z3835⟩,⟨⟨Z903,(R Z6666 u116 116),Z903,Z903⟩,⟨(R u44 (R u4 Z1836 4) 44),Z7502,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u121 Z2938 121),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z1116,Z6892,Z1116,Z1116⟩,⟨(R u120 Z2066 120),Z7735,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3233 u64 64),(R (R Z5624 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1157,Z6961,Z1157,Z1157⟩,⟨Z2228,(R Z7806 u116 116),Z2228,Z2228⟩,Z3337⟩,⟨⟨(R u4 Z346 4),(R Z6170 u77 77),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1347 27),(R Z7173 u77 77),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R Z2607 u116 116),Z3596⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6454,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u65 Z1698 65),(R Z7359 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2821 53),Z3884⟩,⟨⟨Z970,Z6757,Z970,Z970⟩,⟨Z1919,(R Z7586 u116 116),Z1919,Z1919⟩,(R u121 Z2981 121),(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,(R Z7015 u64 64),Z1181,Z1181⟩,Z2295,Z3385⟩,⟨⟨(R u1 Z392 1),(R Z6246 u77 77),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u91 91) u96 96),Z7209,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2690,Z3684⟩,⟨⟨(R u79 (R Z753 u77 77) 79),(R Z6530 u64 64),(R u79 (R Z753 u77 77) 79),(R u79 (R Z753 u77 77) 79)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7424,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u120 Z2900 120),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z6806,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1982,Z7649,Z1982,Z1982⟩,(R u44 Z3072 44),Z5565⟩⟩,⟨⟨⟨Z244,Z6018,Z244,Z244⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7071,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u48 Z2407 48),Z3443⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6314,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1505,Z7262,Z1505,Z1505⟩,(R u117 Z2740 117),Z3780⟩,⟨⟨Z859,(R Z6594 u116 116),Z859,Z859⟩,⟨(R Z1814 u67 67),Z7458,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2926 57),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z1076,Z6845,Z1076,Z1076⟩,⟨Z2025,Z7694,Z2025,Z2025⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z6090,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1316,Z7118,Z1316,Z1316⟩,(R Z2448 u112 112),Z3540⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z6370,(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R Z1548 u96 96),(R (R Z7319 u64 64) u77 77),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2762 53),Z3859⟩,⟨⟨(R Z913 u66 66),(R Z6706 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1851 68),(R Z7510 u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2942 121),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z1121,Z6903,Z1121,Z1121⟩,⟨Z2083,(R Z7746 u116 116),Z2083,Z2083⟩,Z3244,(R (R Z5631 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5758 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1163,Z6979,Z1163,Z1163⟩,⟨Z2234,(R Z7831 u64 64),Z2234,Z2234⟩,Z3353⟩,⟨⟨(R u4 Z353 4),Z6190,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1364 27),(R Z7178 u77 77),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2613,Z3603⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z6470,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1712,(R (R Z7386 u77 77) u116 116),Z1712,Z1712⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z5063 u42 42) u106 106)⟩,⟨⟨(R u4 Z980 4),(R (R Z6778 u64 64) u77 77),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),(R Z7596 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3011 57),(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5962,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1205 u56 56),(R (R Z7036 u64 64) u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u110 Z2323 110),Z3413⟩,⟨⟨(R u65 Z422 65),(R Z6266 u77 77),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,(R Z7225 u116 116),Z1469,Z1469⟩,(R u53 Z2722 53),Z3733⟩,⟨⟨Z758,Z6546,Z758,Z758⟩,⟨(R Z1787 u3 3),(R Z7432 u116 116),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u120 (R Z2907 u116 116) 120),Z5135⟩,⟨⟨(R u53 Z1032 53),(R Z6817 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,(R Z7659 u64 64),Z1998,Z1998⟩,(R (R Z3099 u108 108) u116 116),(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R Z6028 u64 64),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨(R u121 Z1279 121),(R Z7080 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2415,Z3470⟩,⟨⟨(R u79 Z532 79),Z6326,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7282 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 Z2744 117),Z3797⟩,⟨⟨(R Z887 u2 2),(R Z6622 u116 116),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1818,(R Z7477 u116 116),Z1818,Z1818⟩,(R u121 Z2930 121),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨Z1093,(R Z6855 u64 64),Z1093,Z1093⟩,⟨Z2029,Z7702,Z2029,Z2029⟩,(R Z3180 u64 64),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨Z317,Z6118,Z317,Z317⟩,⟨Z1326,Z7128,Z1326,Z1326⟩,(R u48 (R u44 Z2472 44) 48),Z3550⟩,⟨⟨(R u68 Z586 68),(R Z6394 u116 116),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z7329 u77 77),Z1568,Z1568⟩,(R u120 (R u117 Z2782 117) 120),Z3868⟩,⟨⟨Z917,Z6719,Z917,Z917⟩,⟨(R u53 Z1874 53),Z7528,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2946,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z1126,(R Z6916 u64 64),Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z7758 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3259,(R (R Z5645 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5781 u42 42) u106 106),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1169,Z6992,Z1169,Z1169⟩,(R Z2238 u108 108),Z3372⟩,⟨⟨(R u68 Z367 68),Z6212,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1404 27),(R (R Z7187 u64 64) u77 77),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2658,Z3637⟩,⟨⟨(R u79 Z739 79),(R Z6492 u64 64),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7399,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u117 Z2845 117),Z5083⟩,⟨⟨(R u4 Z987 4),Z6783,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z7631 u64 64),Z1957,Z1957⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5978,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u120 Z1215 120),Z7045,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u110 (R u78 Z2384 78) 110),Z3420⟩,⟨⟨Z440,(R Z6284 u77 77),Z440,Z440⟩,⟨Z1478,Z7238,Z1478,Z1478⟩,(R u53 Z2728 53),Z3739⟩,⟨⟨Z811,(R Z6562 u116 116),Z811,Z811⟩,⟨Z1796,Z7441,Z1796,Z1796⟩,(R u120 (R Z2911 u116 116) 120),(R (R Z5152 u42 42) u106 106)⟩,⟨⟨(R u117 Z1058 117),Z6826,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2008,Z7675,Z2008,Z2008⟩,(R (R Z3103 u108 108) u116 116),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨Z264,Z6054,Z264,Z264⟩,⟨Z1299,Z7095,Z1299,Z1299⟩,(R u79 Z2440 79),Z3489⟩,⟨⟨(R u4 Z551 4),(R Z6342 u116 116),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,(R Z7297 u77 77),Z1533,Z1533⟩,(R u117 Z2749 117),Z3806⟩,⟨⟨Z895,(R Z6646 u116 116),Z895,Z895⟩,⟨(R u4 Z1828 4),(R (R Z7488 u64 64) u116 116),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2934 121),(R (R Z5268 u42 42) u106 106)⟩,⟨⟨Z1105,(R Z6882 u64 64),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z7731 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u110 Z3200 110),(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z6134,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1331,Z7139,Z1331,Z1331⟩,(R u121 (R u117 Z2538 117) 121),Z3583⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6410,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),(R Z7334 u77 77),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2786 117),Z3876⟩,⟨⟨(R Z940 u3 3),Z6728,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 Z1903 117),(R Z7555 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57),(R (R Z5363 u42 42) u106 106)⟩,⟨⟨Z1134,(R Z6929 u77 77),Z1134,Z1134⟩,⟨(R u121 Z2128 121),(R Z7775 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3291,Z5699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5717,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1153,Z6943,Z1153,Z1153⟩,⟨(R u44 Z2198 44),(R Z7786 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3319⟩,⟨⟨(R u4 Z340 4),Z6160,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,(R Z7162 u64 64),Z1339,Z1339⟩,Z2576,Z3593⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z6442 u116 116),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u65 Z1689 65),(R (R Z7352 u64 64) u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2818 53),Z3881⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6749,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u117 Z1913 117),(R Z7576 u116 116),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2976 121),Z5387⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5795,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1178,Z7003,Z1178,Z1178⟩,(R u48 (R u44 Z2248 44) 48),Z3380⟩,⟨⟨(R u68 Z379 68),(R Z6234 u77 77),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7200 u116 116),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2669,Z3649⟩,⟨⟨(R u79 Z750 79),Z6512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u66 66),(R Z7421 u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u120 Z2894 120),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z6798,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 Z1968 110),Z7644,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z3037 121),(R (R Z5550 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5998,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z7059 u77 77),Z1235,Z1235⟩,(R u48 Z2403 48),Z3428⟩,⟨⟨(R u78 Z467 78),Z6302,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1498 u77 77),Z7251,(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u117 Z2737 117),Z3762⟩,⟨⟨(R u65 Z849 65),Z6580,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z7451 u116 116),Z1805,Z1805⟩,(R u57 Z2920 57),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z6838 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,Z7688,Z2021,Z2021⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6074,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1311,Z7108,Z1311,Z1311⟩,(R u79 Z2445 79),Z3505⟩,⟨⟨(R u44 (R u4 Z561 4) 44),Z6358,(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1544,(R Z7308 u77 77),Z1544,Z1544⟩,(R u53 Z2759 53),Z3837⟩,⟨⟨Z905,(R Z6668 u116 116),Z905,Z905⟩,⟨(R u4 Z1837 4),Z7503,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2939 121),(R (R Z5330 u42 42) u106 106)⟩,⟨⟨Z1117,Z6898,Z1117,Z1117⟩,⟨(R u120 Z2068 120),Z7738,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3234 u64 64),(R (R Z5627 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5731,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1158,(R Z6970 u64 64),Z1158,Z1158⟩,⟨Z2230,(R Z7816 u64 64),Z2230,Z2230⟩,Z3341⟩,⟨⟨(R u4 Z347 4),Z6174,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1349 27),(R Z7174 u77 77),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R Z2608 u116 116),Z3599⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6456,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1700 65),(R (R Z7361 u64 64) u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2822 53),Z3885⟩,⟨⟨(R u4 Z973 4),(R Z6763 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z7587 u64 64),Z1924,Z1924⟩,(R u57 Z3001 57),(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5856,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R Z7021 u64 64),Z1182,Z1182⟩,(R Z2316 u46 46),Z3386⟩,⟨⟨(R u1 Z398 1),(R Z6254 u77 77),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1446 u96 96),(R Z7214 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2691 u56 56),Z3696⟩,⟨⟨(R u79 (R Z754 u77 77) 79),Z6536,(R u79 (R Z754 u77 77) 79),(R u79 (R Z754 u77 77) 79)⟩,⟨Z1765,Z7426,Z1765,Z1765⟩,(R u120 Z2901 120),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R Z1018 u116 116),Z6808,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1984,(R Z7650 u116 116),Z1984,Z1984⟩,(R Z3074 u64 64),Z5575⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6020,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 Z1268 121),Z7072,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u48 Z2409 48),Z3445⟩,⟨⟨Z493,Z6316,Z493,Z493⟩,⟨Z1507,(R Z7264 u64 64),Z1507,Z1507⟩,(R u117 Z2741 117),Z3787⟩,⟨⟨Z864,Z6602,Z864,Z864⟩,⟨(R Z1815 u67 67),(R Z7460 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 Z2927 57),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z6847 u64 64),Z1087,Z1087⟩,⟨Z2026,(R Z7695 u116 116),Z2026,Z2026⟩,(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),(R Z6098 u64 64),(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1317,Z7119,Z1317,Z1317⟩,(R u48 (R u44 Z2459 44) 48),Z3546⟩,⟨⟨(R u68 Z574 68),Z6374,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z7320 u77 77),Z1553,Z1553⟩,(R u53 Z2763 53),Z3860⟩,⟨⟨(R Z914 u66 66),(R (R Z6710 u64 64) u116 116),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1857 68),(R Z7511 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2943 121),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z1123,Z6908,Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R Z7747 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3247,(R (R Z5638 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5759 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,(R Z6981 u64 64),Z1164,Z1164⟩,⟨Z2235,(R (R Z7832 u64 64) u116 116),Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u68 Z361 68),Z6202,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1367 27),(R Z7179 u77 77),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2623,Z3613⟩,⟨⟨(R u79 Z736 79),(R Z6486 u116 116),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1734 u2 2) u42 42),(R (R Z7387 u64 64) u77 77),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),Z6779,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1952 110),Z7602,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5966 u77 77),Z175,Z175⟩,⟨(R (R Z1207 u32 32) u56 56),Z7038,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u110 Z2326 110),Z3415⟩,⟨⟨(R u65 Z427 65),(R Z6270 u77 77),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,Z7228,Z1473,Z1473⟩,(R u53 Z2724 53),Z3735⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6548,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1788 u3 3),(R Z7433 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 (R Z2908 u116 116) 120),Z5137⟩,⟨⟨(R u53 Z1038 53),Z6819,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z7661,Z2001,Z2001⟩,(R Z3100 u116 116),(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z6038 u77 77),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u121 Z1280 121),(R Z7081 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2418,Z3471⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6328,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z7291 u64 64),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u117 Z2745 117),Z3799⟩,⟨⟨(R Z888 u2 2),(R Z6626 u64 64),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1822 4),(R Z7478 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2931 121),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z1094,(R Z6862 u64 64),Z1094,Z1094⟩,⟨Z2030,(R Z7704 u64 64),Z2030,Z2030⟩,(R (R Z3181 u46 46) u64 64),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u79 Z321 79),Z6122,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1328,Z7131,Z1328,Z1328⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3566⟩,⟨⟨(R u68 Z589 68),(R Z6398 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1571 27),(R (R Z7330 u77 77) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u120 (R u117 Z2783 117) 120),Z3873⟩,⟨⟨(R u27 Z922 27),Z6720,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u53 Z1879 53),(R Z7530 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2947 57),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1127,(R Z6919 u77 77),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z7766 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3260,(R (R Z5650 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5782 u42 42) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1172,Z6998,Z1172,Z1172⟩,(R Z2239 u108 108),Z3373⟩,⟨⟨(R u68 Z372 68),Z6222,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1420 u32 32),Z7188,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2660 u116 116),Z3641⟩,⟨⟨(R u79 Z740 79),Z6494,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1739,Z7401,Z1739,Z1739⟩,(R u117 Z2846 117),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z6787,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 Z1961 110),Z7633,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z3026 121),(R (R Z5532 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5982,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1218 120),Z7050,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u110 (R u78 Z2394 78) 110),Z3422⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z6290 u64 64) u77 77),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1484,(R Z7247 u64 64),Z1484,Z1484⟩,(R u53 Z2729 53),Z3741⟩,⟨⟨(R u1 Z814 1),(R Z6566 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z7443 u64 64),Z1797,Z1797⟩,(R u57 Z2914 57),(R (R Z5154 u42 42) u106 106)⟩,⟨⟨(R u117 Z1059 117),(R Z6827 u116 116),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R Z7676 u116 116),Z2010,Z2010⟩,(R (R Z3104 u108 108) u116 116),(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6058,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1300,Z7097,Z1300,Z1300⟩,Z2441,Z3491⟩,⟨⟨(R u4 Z554 4),(R Z6344 u116 116),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1534 78),(R Z7299 u77 77),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2751 117),Z3823⟩,⟨⟨Z897,(R Z6650 u64 64),Z897,Z897⟩,⟨(R u4 Z1831 4),Z7489,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2935 121),(R (R Z5272 u42 42) u106 106)⟩,⟨⟨Z1108,(R (R Z6883 u64 64) u116 116),Z1108,Z1108⟩,⟨(R u120 Z2059 120),(R (R Z7732 u64 64) u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3206,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6138,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1335,Z7142,Z1335,Z1335⟩,(R u121 (R u117 Z2544 117) 121),Z3585⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z6418,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u79 Z1599 79),(R Z7335 u77 77),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u117 Z2788 117),Z3877⟩,⟨⟨Z950,(R Z6730 u64 64),Z950,Z950⟩,⟨(R u117 Z1905 117),(R Z7556 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2953 57),(R (R Z5373 u42 42) u106 106)⟩,⟨⟨Z1135,(R (R Z6931 u64 64) u77 77),Z1135,Z1135⟩,⟨(R Z2131 u106 106),Z7776,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u120 Z3292 120),(R (R Z5708 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1155,(R Z6945 u64 64),Z1155,Z1155⟩,⟨Z2207,(R Z7795 u64 64),Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u4 Z341 4),(R Z6162 u116 116),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,(R Z7171 u64 64),Z1340,Z1340⟩,Z2582,Z3594⟩,⟨⟨(R u78 Z692 78),(R Z6446 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),(R Z7353 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2819 53),Z3882⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6754,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 Z1914 117),(R Z7577 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2977 121),Z5391⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5802,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,Z7006,Z1179,Z1179⟩,(R u48 (R u44 Z2259 44) 48),Z3382⟩,⟨⟨Z387,(R Z6238 u77 77),Z387,Z387⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7201 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2670,Z3651⟩,⟨⟨(R u79 Z751 79),Z6524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7422 u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u120 Z2895 120),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6803,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z7645,Z1973,Z1973⟩,(R u121 Z3039 121),Z5558⟩⟩,⟨⟨⟨(R Z225 u77 77),Z6002,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7065 u77 77),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u48 Z2404 48),Z3430⟩,⟨⟨(R u78 Z472 78),Z6306,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1499 u77 77),Z7254,(R Z1499 u77 77),(R Z1499 u77 77)⟩,(R u117 Z2738 117),Z3776⟩,⟨⟨(R u65 Z851 65),Z6590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R Z7452 u64 64),Z1808,Z1808⟩,(R u57 Z2921 57),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u117 Z1069 117),Z6839,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,Z7690,Z2022,Z2022⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,Z6078,Z281,Z281⟩,⟨Z1312,Z7109,Z1312,Z1312⟩,(R u79 Z2446 79),Z3538⟩,⟨⟨(R u4 Z563 4),Z6362,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1545 78),(R Z7311 u77 77),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2760 53),Z3840⟩,⟨⟨Z908,(R Z6670 u64 64),Z908,Z908⟩,⟨(R u44 (R u4 Z1838 4) 44),Z7506,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u121 Z2940 121),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z1118,(R Z6900 u64 64),Z1118,Z1118⟩,⟨(R u120 Z2072 120),(R Z7739 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3235 u64 64),(R (R Z5629 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5755 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z6972,Z1160,Z1160⟩,⟨Z2232,(R Z7821 u116 116),Z2232,Z2232⟩,Z3351⟩,⟨⟨(R u4 Z351 4),Z6176,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1358 27),(R Z7175 u77 77),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2610 u116 116),Z3601⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z6462,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1703 65),(R Z7367 u77 77),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u117 Z2833 117) 120),Z3886⟩,⟨⟨(R u4 Z976 4),(R Z6770 u77 77),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z7588,Z1937,Z1937⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5954,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1183,(R Z7026 u64 64),Z1183,Z1183⟩,(R Z2319 u46 46),Z3390⟩,⟨⟨(R u65 Z415 65),(R Z6258 u77 77),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z7215,Z1447,Z1447⟩,(R Z2692 u56 56),Z3725⟩,⟨⟨(R u79 (R Z755 u77 77) 79),Z6538,(R u79 (R Z755 u77 77) 79),(R u79 (R Z755 u77 77) 79)⟩,⟨Z1770,Z7428,Z1770,Z1770⟩,(R u120 Z2905 120),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1023,Z6809,Z1023,Z1023⟩,⟨Z1986,(R Z7651 u64 64),Z1986,Z1986⟩,Z3085,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z6022 u116 116),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u121 Z1270 121),Z7076,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2412,Z3446⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6318,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1509,(R Z7277 u64 64),Z1509,Z1509⟩,(R u117 Z2742 117),Z3789⟩,⟨⟨Z882,Z6606,Z882,Z882⟩,⟨(R Z1816 u67 67),(R Z7467 u64 64),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u57 Z2928 57),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z1088,Z6850,Z1088,Z1088⟩,⟨Z2027,(R Z7696 u64 64),Z2027,Z2027⟩,Z3158,(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u15 15),Z6110,(R (R Z307 u3 3) u15 15),(R (R Z307 u3 3) u15 15)⟩,⟨Z1322,Z7125,Z1322,Z1322⟩,(R u48 (R u44 Z2461 44) 48),Z3547⟩,⟨⟨(R u68 Z577 68),Z6378,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1564 27),(R Z7322 u77 77),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u120 (R u117 Z2780 117) 120),Z3861⟩,⟨⟨(R Z915 u66 66),Z6716,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7520 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u121 Z2944 121),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z1124,Z6910,Z1124,Z1124⟩,⟨(R u57 Z2100 57),(R Z7753 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3256,(R (R Z5641 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5760 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,Z6989,Z1165,Z1165⟩,⟨(R Z2236 u108 108),(R Z7841 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3357⟩,⟨⟨(R u68 Z365 68),Z6206,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z7180 u77 77),Z1394,Z1394⟩,Z2635,Z3620⟩,⟨⟨(R u79 Z737 79),(R Z6489 u64 64),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1735 u2 2),(R (R Z7396 u64 64) u77 77),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2843 117),(R (R Z5078 u42 42) u106 106)⟩,⟨⟨(R u4 Z984 4),Z6781,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z7604 u64 64),Z1954,Z1954⟩,(R u57 Z3013 57),(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5970,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1208 u32 32) u56 56),Z7043,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R Z2347 u77 77),Z3417⟩,⟨⟨(R u65 Z428 65),(R Z6272 u77 77),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,(R Z7236 u116 116),Z1474,Z1474⟩,(R u53 Z2725 53),Z3737⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6558,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1789 u3 3),Z7434,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u120 Z2909 120),(R (R Z5148 u42 42) u106 106)⟩,⟨⟨(R u117 Z1053 117),Z6820,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2004,(R Z7666 u64 64),Z2004,Z2004⟩,(R Z3101 u108 108),(R (R Z5595 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6042,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1282 u91 91),Z7083,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2438,Z3472⟩,⟨⟨Z546,Z6338,Z546,Z546⟩,⟨Z1531,(R Z7293 u77 77),Z1531,Z1531⟩,(R u117 Z2747 117),Z3801⟩,⟨⟨Z891,Z6630,Z891,Z891⟩,⟨(R u4 Z1825 4),(R Z7486 u116 116),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2932 121),(R (R Z5258 u42 42) u106 106)⟩,⟨⟨Z1103,(R Z6868 u64 64),Z1103,Z1103⟩,⟨Z2031,Z7720,Z2031,Z2031⟩,(R (R Z3182 u46 46) u64 64),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u79 Z322 79),Z6126,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1329,Z7134,Z1329,Z1329⟩,(R u57 (R u53 Z2512 53) 57),Z3575⟩,⟨⟨Z619,Z6402,Z619,Z619⟩,⟨(R u79 Z1593 79),(R (R Z7331 u64 64) u77 77),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u117 Z2784 117),Z3874⟩,⟨⟨(R u27 Z928 27),Z6721,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 Z1885 53),Z7536,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2948 57),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z1128,(R Z6920 u77 77),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z7767 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3261,(R (R Z5652 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5786 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1174,(R Z6999 u116 116),Z1174,Z1174⟩,(R Z2240 u108 108),Z3375⟩,⟨⟨(R u68 Z373 68),(R Z6226 u116 116),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1435,Z7191,Z1435,Z1435⟩,(R Z2661 u116 116),Z3642⟩,⟨⟨(R u79 Z741 79),Z6498,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1744,(R Z7409 u116 116),Z1744,Z1744⟩,(R u117 Z2847 117),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z6791 u116 116),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z7641 u116 116),Z1963,Z1963⟩,(R u121 Z3027 121),Z5534⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5986,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1221 120),(R Z7052 u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R (R u110 (R Z2395 u106 106) 110) u112 112),Z3424⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z6294,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1495,Z7248,Z1495,Z1495⟩,(R u53 Z2732 53),Z3756⟩,⟨⟨(R u65 Z840 65),(R Z6568 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z7444,Z1799,Z1799⟩,(R u57 Z2916 57),Z5202⟩,⟨⟨(R u117 Z1062 117),(R Z6828 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2012,(R Z7677 u64 64),Z2012,Z2012⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6062,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,Z7098,Z1302,Z1302⟩,(R u79 Z2442 79),Z3493⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z6346 u64 64),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1535,(R Z7300 u77 77),Z1535,Z1535⟩,(R u117 Z2752 117),Z3830⟩,⟨⟨Z899,Z6662,Z899,Z899⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z7499 u116 116),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u121 Z2936 121),(R (R Z5275 u42 42) u106 106)⟩,⟨⟨Z1113,Z6888,Z1113,Z1113⟩,⟨Z2060,Z7733,Z2060,Z2060⟩,Z3211,(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z6142,Z334,Z334⟩,⟨Z1336,(R Z7143 u116 116),Z1336,Z1336⟩,(R u121 (R u117 Z2550 117) 121),Z3586⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z6426,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7341 u77 77) u116 116),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2789 117),Z3878⟩,⟨⟨Z956,Z6739,Z956,Z956⟩,⟨(R u117 Z1907 117),Z7567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2955 57),(R (R Z5374 u42 42) u106 106)⟩,⟨⟨Z1137,Z6934,Z1137,Z1137⟩,⟨Z2189,Z7779,Z2189,Z2189⟩,(R u120 Z3295 120),(R (R Z5712 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22812 ok22812)
