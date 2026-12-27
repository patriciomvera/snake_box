import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28734 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644087836) (lf 7231970436092025864214) (lf 155653)) (node (lf 88255274378863047984037892) (lf 963872580610506780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 8486529196882861523002) (lf 127008023109831) (lf 127008023109831)) (node (lf 1949928) (lf 7969669056758351577100) (lf 1949928) (lf 1949928))) (node (node (lf 1006739467) (lf 123156980359214) (lf 8117306070738196004896) (lf 1006739467)) (node (lf 33538124849165) (lf 117653515960350) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855776862350) (lf 1117012568717344854) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104664395965) (lf 882782499087351820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 981896877879017548) (lf 7969840213335401267248) (lf 10403094675)) (node (lf 33538930286613) (lf 1026915279751774252) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454455960) (lf 1022425977131155478) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244337) (lf 828740403070435342) (lf 3244337) (lf 3244337))) (node (node (lf 102264984453258) (lf 136354743754852) (lf 118760007254104) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 123159127375924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 747678908312502292) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 113258757996574) (lf 6493974574551758274586) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123159127375900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 138552155996236) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 125353251864628) (lf 7969822190140798730272) (lf 42334217805837)) (node (lf 792728653582860428) (lf 136351924568094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1022398488668962828) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 6493920524759159963662) (lf 3260681) (lf 3260681))) (node (node (lf 83572884127876) (lf 123159127826510) (lf 972874282844225584) (lf 83572884127876)) (node (lf 105015777091751) (lf 136350985257004) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398294605) (lf 124804905287706) (lf 51133398294605) (lf 51133398294605)) (node (lf 3506491) (lf 891790797853736974) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 119852807471132) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 126458870415412) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108608659625) (lf 1044959921273897028) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506547) (lf 7231970434992514236436) (lf 3506547) (lf 3506547)))) (node (node (node (lf 122887) (lf 16912523294) (lf 8117360110635189665818) (lf 122887)) (node (lf 7046766629) (lf 123159932780572) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1035941170838667342) (lf 14698504331) (lf 14698504331)) (node (lf 7852433461) (lf 7969741114352389636108) (lf 7852433461) (lf 7852433461))) (node (node (lf 81605370651179753903570950) (lf 918836583665713157) (lf 990879885260718112) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 136353266909214) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641372183) (lf 1130488178395004942) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 5903651735997144842254) (lf 3227927) (lf 3227927))) (node (node (lf 963853893275631750) (lf 126450682986501) (lf 891813887597920312) (lf 963853893275631750)) (node (lf 1515577) (lf 7600977388355065577518) (lf 1515577) (lf 1515577)) (node (lf 52232909873183) (lf 124805307940896) (lf 52232909873183) (lf 52232909873183)) (node (lf 3490127) (lf 6789095454835348815892) (lf 3490127) (lf 3490127))) (node (node (lf 52229017165851) (lf 1035922479140667420) (lf 52229017165851) (lf 52229017165851)) (node (lf 466977) (lf 8043744286519220420662) (lf 466977) (lf 466977)) (node (lf 909355) (lf 6789041407241773760524) (lf 909355) (lf 909355)) (node (lf 16912539653) (lf 972858889681436692) (lf 16912539653) (lf 16912539653)))) (node (node (node (lf 1187975) (lf 981879285692973100) (lf 104463940173850) (lf 1187975)) (node (lf 3959808043) (lf 963864884028997662) (lf 3959808043) (lf 3959808043)) (node (lf 120960038027460) (lf 981902372551442516) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1026922978548154426) (lf 7231952430489609371686) (lf 5435957261)) (node (lf 11879702673) (lf 1026940568519524382) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 3260709) (lf 720654011073822734) (lf 3260709) (lf 3260709))) (node (node (lf 10805780631) (lf 1035947769988956250) (lf 7969885255928744820796) (lf 10805780631)) (node (lf 1414163272302936090) (lf 138555109523502) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1892579) (lf 124807321878576) (lf 1892579) (lf 1892579)) (node (lf 3227993) (lf 7969714097152671875092) (lf 3227993) (lf 3227993))) (node (node (lf 15033704600) (lf 112155286732828) (lf 15033704600) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 1135020368277913658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 855765302456254476) (lf 7315693613) (lf 7315693613)) (node (lf 113258623778844) (lf 7231844335302459260950) (lf 113258623778844) (lf 113258623778844))))) (node (node (node (node (lf 286739) (lf 16912523292) (lf 8117414151631694954518) (lf 286739)) (node (lf 774711505958748292) (lf 138550947823644) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489772093574) (lf 138555109621818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1900720) (lf 6125012663782550487052) (lf 1900720) (lf 1900720))) (node (node (lf 10403029131) (lf 138550142418949) (lf 7231871362397781671968) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 126450682724382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 138553499238486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1139548161054572732) (lf 891789698342109196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013723795) (lf 1026932874152804428) (lf 990896383438061616) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1135009372221947948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765570287955625000986) (lf 137998776385558) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3473717) (lf 7969840194643703595022) (lf 3473717) (lf 3473717))) (node (node (lf 981886983751221386) (lf 136354877718533) (lf 107758448410692) (lf 981886983751221386)) (node (lf 4094124061) (lf 119852807913524) (lf 4094124061) (lf 4094124061)) (node (lf 131407277777063) (lf 1130524465366270012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506535) (lf 7231916391796985692180) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1597603) (lf 117656804573214) (lf 7231844337501482516506) (lf 1597603)) (node (lf 6715398561535624495238) (lf 117653516222492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 720652911562194956) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098436) (lf 16911859717) (lf 846764696245076000) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 963882476215304222) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1022418279878557708) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 7231790287708884205582) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 136353266909189) (lf 846777890384609336) (lf 1237015)) (node (lf 135802102669463) (lf 1135024765384966188) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890977997) (lf 1022418281220735008) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522881) (lf 5682272796012252938260) (lf 3522881) (lf 3522881))) (node (node (lf 51129505521677) (lf 16643244060) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015844192430) (lf 138553900974132) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638241449) (lf 124807858077766) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 846758100114833428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171591) (lf 94561490010117) (lf 7231952423892539605018) (lf 1171591)) (node (lf 11879653543) (lf 126458870415388) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1008923978100293710) (lf 44535388921869) (lf 44535388921869)) (node (lf 138555110105316) (lf 7231916387398939181068) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 783705509597364358) (lf 102260219002885) (lf 7231916400593078714404) (lf 783705509597364358)) (node (lf 105015105872015) (lf 15033073694) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1022420479036063758) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375389) (lf 855768601125404686) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 16912523348) (lf 990893079400251448) (lf 1253401)) (node (lf 136901614297257) (lf 927837186387722286) (lf 136901614297257) (lf 136901614297257)) (node (lf 6376054815) (lf 1022420480512458788) (lf 6376054815) (lf 6376054815)) (node (lf 3260753) (lf 693635711844433940) (lf 3260753) (lf 3260753))) (node (node (lf 17044242358287) (lf 837765192095219740) (lf 17044242358287) (lf 17044242358287)) (node (lf 4765294659) (lf 136354475720758) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164704931299370) (lf 639588118269378572) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 94560953008133) (lf 6789095455934860443670) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1187973) (lf 1035922481221517356) (lf 990876586591518746) (lf 1187973)) (node (lf 11611234443) (lf 1035922479140667422) (lf 11611234443) (lf 11611234443)) (node (lf 120960037978252) (lf 123159932780628) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905641238745) (lf 846753701128798220) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956877) (lf 136351924568069) (lf 7969840207837843128358) (lf 9731956877)) (node (lf 1466419) (lf 125359358771230) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 124807321649172) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211559) (lf 6936723447322287325198) (lf 3211559) (lf 3211559))) (node (node (lf 12416393365) (lf 138553095921754) (lf 1044938474622943292) (lf 12416393365)) (node (lf 105016045559979) (lf 136351924568116) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 96763667791920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 6125057704176870785044) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 119852807651356) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 136351924781114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927759) (lf 8117234002149041668108) (lf 7449927759) (lf 7449927759)) (node (lf 117656670355484) (lf 6936714444521079078934) (lf 117656670355484) (lf 117656670355484))))) (node (node (node (node (lf 1204357) (lf 94567060045854) (lf 104463671623702) (lf 1204357)) (node (lf 1026915284316102788) (lf 981896874993221660) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5436416069) (lf 8486430127586663841868) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 855768600991186956) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 112159112134708) (lf 6936768493214165762080) (lf 11476787339)) (node (lf 97318390292621) (lf 1026920777309929502) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 138553499271258) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 1044912086343876620) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 138552155930629) (lf 7969876242132420296752) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 8043708252224643252268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439131) (lf 1130506870898262042) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424567) (lf 891817189354029070) (lf 3424567) (lf 3424567))) (node (node (lf 33537319477275) (lf 16913465349) (lf 108857960038470) (lf 33537319477275)) (node (lf 4094074925) (lf 981902372551442484) (lf 4094074925) (lf 4094074925)) (node (lf 135805189808295) (lf 124809066823768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506539) (lf 6936804515414115024916) (lf 3506539) (lf 3506539)))) (node (node (node (lf 172037) (lf 15033491486) (lf 720660609083113498) (lf 172037)) (node (lf 8486322024707295297670) (lf 16643686428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 1135026966555738188) (lf 13893214411) (lf 13893214411)) (node (lf 2056371) (lf 6493992581253686394892) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 927841587856785462) (lf 104464342712352) (lf 774698310208405636)) (node (lf 11142328842871013457934) (lf 136353132675102) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102762974726248130400632852) (lf 1022435872064864268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211535) (lf 5903633721598635327502) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 138552290631758) (lf 882809992917844024) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1026943871886327852) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160135155916) (lf 124807321747488) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260743) (lf 6936651393026784149524) (lf 3260743) (lf 3260743))) (node (node (lf 51131384569877) (lf 837764092583575580) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094107697) (lf 8412634131997808754742) (lf 4094107697) (lf 4094107697)) (node (lf 16712016041) (lf 127558583386192) (lf 16712016041) (lf 16712016041)) (node (lf 3383707) (lf 990896381559013396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139269) (lf 837764092583575557) (lf 855787293628661786) (lf 139269)) (node (lf 12416524453) (lf 138553766739996) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1008926177123582030) (lf 51132458639373) (lf 51132458639373)) (node (lf 974903) (lf 8117360102938608271372) (lf 974903) (lf 974903))) (node (node (lf 927837190347636870) (lf 963872583899070522) (lf 7231970443788607258660) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 16912121886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 1022435872199081998) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408159) (lf 8117261024846317568014) (lf 3408159) (lf 3408159))) (node (node (lf 5972893719) (lf 1026938371710943318) (lf 972881985733853244) (lf 5972893719)) (node (lf 136351858475160) (lf 8486430111093989425198) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709823844512) (lf 124805576261668) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473749) (lf 6051252713483388846100) (lf 3473749) (lf 3473749))) (node (node (lf 10551960966121102983190) (lf 963865983540641820) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 13624729795) (lf 1135032462637563958) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 5534689831825006821388) (lf 1958059) (lf 1958059)) (node (lf 3489890309) (lf 7305604289999667413014) (lf 3489890309) (lf 3489890309)))) (node (node (node (lf 1253521) (lf 138550008913964) (lf 990876586725834778) (lf 1253521)) (node (lf 12550758563) (lf 927837185984806942) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 125359358771284) (lf 52232238784527) (lf 52232238784527)) (node (lf 1121531563521933528) (lf 8560136003903971360780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456909) (lf 138550948438074) (lf 891803991993270310) (lf 11879456909)) (node (lf 12550856883) (lf 1035953265466703902) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 1022435872601735188) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375405) (lf 855780695753490446) (lf 3375405) (lf 3375405))) (node (node (lf 14564139161) (lf 126458870415365) (lf 972885284402954308) (lf 14564139161)) (node (lf 103916399583387) (lf 963882476215304244) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 1022424879901212728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 855774099086278676) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 16911859740) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1135024766324490298) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 6051207673089068548108) (lf 7449731119) (lf 7449731119)) (node (lf 15033475100) (lf 855780696290361366) (lf 15033475100) (lf 15033475100))))) (node (node (node (node (lf 1204359) (lf 102263641554974) (lf 82469680971798) (lf 1204359)) (node (lf 56628003266595) (lf 138552155930652) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 123158993207372) (lf 7047094345) (lf 7047094345)) (node (lf 13651122103079349665842) (lf 8117261023746805940236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7453250302387237781643) (lf 119855693643828) (lf 792721501656055840) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 102260219002910) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 138553767755876) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 990868890144440332) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 963883578881130574) (lf 972874282441506864) (lf 46732801187861)) (node (lf 11437512781245968695318) (lf 981879282807242796) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020867820175514) (lf 137999044706330) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3359035) (lf 7305793436785970806798) (lf 3359035) (lf 3359035))) (node (node (lf 51129237069845) (lf 112155286552604) (lf 120952588042320) (lf 51129237069845)) (node (lf 139100906021037) (lf 138552827101236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 124807723745348) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 7969822183543728963604) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1220741) (lf 126452897726494) (lf 747682206847385626) (lf 1220741)) (node (lf 3825541159) (lf 1026938369496236060) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 138555109769292) (lf 13893198019) (lf 13893198019)) (node (lf 9224480056518695862450) (lf 738667311011233804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171471) (lf 1026920779524898870) (lf 8117450185926272122912) (lf 1171471)) (node (lf 97318524510351) (lf 981897974504865822) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 137998105296908) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 7231799294908138962958) (lf 3277077) (lf 3277077))) (node (node (lf 118207768879251) (lf 119855693643860) (lf 7969876246530466807864) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 1135032461966475308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295948) (lf 124805307826208) (lf 138553499295948) (lf 138553499295948)) (node (lf 3457357) (lf 675621314274443284) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663780156267462668) (lf 963864884028997660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499761) (lf 981884780365381686) (lf 499761) (lf 499761)) (node (lf 893003) (lf 127558583386206) (lf 893003) (lf 893003)) (node (lf 3506559) (lf 891794096388620308) (lf 3506559) (lf 3506559)))) (node (node (node (lf 598041) (lf 94563637493765) (lf 846761398649716762) (lf 598041)) (node (lf 15637881001) (lf 94561490010142) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 136354475917390) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 7231952416195958210572) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473615) (lf 981886982408585274) (lf 7231916401692590342182) (lf 3288473615)) (node (lf 3288719405) (lf 1035945568885194782) (lf 3288719405) (lf 3288719405)) (node (lf 1108004270019068054) (lf 137998239514638) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211553) (lf 6493974567954688507918) (lf 3211553) (lf 3211553))) (node (node (lf 3825475609) (lf 123159933132890) (lf 8117450201319434911804) (lf 3825475609)) (node (lf 1531963) (lf 138550142730286) (lf 1531963) (lf 1531963)) (node (lf 123709823844512) (lf 1022424878693253158) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473751) (lf 6936696429023057936404) (lf 3473751) (lf 3473751))) (node (node (lf 2214846493) (lf 1035923578652311580) (lf 2214846493) (lf 2214846493)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 6124985642184786214924) (lf 2056363) (lf 2056363)) (node (lf 102258473926661) (lf 6493974572352735019030) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 1646745) (lf 927837189676056622) (lf 6789140497428692369440) (lf 1646745)) (node (lf 24741897609229) (lf 138550142418974) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 136354743484500) (lf 131405532684431) (lf 131405532684431)) (node (lf 1121530463204868280) (lf 990896381022142476) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1543675923) (lf 112155823800325) (lf 828759094768107568) (lf 1543675923)) (node (lf 12550824083) (lf 138553900974110) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 1022405086409916438) (lf 136904298930377) (lf 136904298930377)) (node (lf 3359023) (lf 6936804512115580141582) (lf 3359023) (lf 3359023))) (node (node (lf 50031738724379) (lf 16644833415) (lf 972886383914582086) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 138552155930676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099005867797004484) (lf 124806918553656) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424613) (lf 8560027921910960783380) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 1035927976698888220) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1135026965347778618) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 855766401967898636) (lf 16040911055) (lf 16040911055)) (node (lf 125353386082332) (lf 6936804516513626652694) (lf 125353386082332) (lf 125353386082332)))))) (node (node (node (node (node (lf 155659) (lf 16643227655) (lf 7305757412386998288406) (lf 155659)) (node (lf 88255274414891845003001860) (lf 123157785034780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 1117018064396517434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15973810352) (lf 8117243009348296425484) (lf 15973810352) (lf 15973810352))) (node (node (lf 1812045835) (lf 1026916381478387758) (lf 6494001599448057430048) (lf 1812045835)) (node (lf 59926403915789) (lf 119852807651358) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071970524325265550) (lf 1135026967226826838) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139105000128732) (lf 891789697402585100) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12013707411) (lf 123158993608780) (lf 8117414165925346115632) (lf 12013707411)) (node (lf 31339638464533) (lf 136350984994860) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1022435872735952918) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 855787292823355406) (lf 3309873) (lf 3309873))) (node (node (lf 119857170497674) (lf 138553766739973) (lf 120959030509660) (lf 119857170497674)) (node (lf 1548349) (lf 136353266909236) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 124807186874428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 6789194534027151147028) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 8926167070) (lf 6789122479731647971354) (lf 1597579)) (node (lf 100617059360931) (lf 1035941170838618140) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270277) (lf 8043744298613848326220) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 6936696424625011425292) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 126450682724357) (lf 8117396142730743578656) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 138550947823646) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 981902380672499858) (lf 1022401787203895308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293449) (lf 6789068429939049660430) (lf 3293449) (lf 3293449))) (node (node (lf 83572884127876) (lf 123159127842894) (lf 990888681353740336) (lf 83572884127876)) (node (lf 105015777091735) (lf 138550008512556) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398294557) (lf 137999044821018) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522875) (lf 990869989521752078) (lf 3522875) (lf 3522875))) (node (node (lf 33537319477269) (lf 15032631324) (lf 33537319477269) (lf 33537319477269)) (node (lf 16912982188) (lf 16644833332) (lf 16912982188) (lf 16912982188)) (node (lf 16712016103) (lf 124807857963078) (lf 16712016103) (lf 16712016103)) (node (lf 3539315) (lf 846758099175309332) (lf 3539315) (lf 3539315)))) (node (node (node (lf 188423) (lf 16911679495) (lf 792718203121172506) (lf 188423)) (node (lf 3825606697) (lf 136354072313884) (lf 3825606697) (lf 3825606697)) (node (lf 8043708269824413548682) (lf 136353266958414) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980582645) (lf 747674510265991180) (lf 16980582645) (lf 16980582645))) (node (node (lf 81605370723237347941498886) (lf 918836587491065914) (lf 6789149506826970382372) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 138552290164766) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 1022405085873045518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 6493947546356924235790) (lf 3277079) (lf 3277079))) (node (node (lf 7896026202252887867526) (lf 16643686405) (lf 990893079265935416) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 918829987132964910) (lf 3825655861) (lf 3825655861)) (node (lf 6376087583) (lf 137999447474208) (lf 6376087583) (lf 6376087583)) (node (lf 3178833) (lf 6936669407425293664276) (lf 3178833) (lf 3178833))) (node (node (lf 18144022421519) (lf 136350984929308) (lf 18144022421519) (lf 18144022421519)) (node (lf 401441) (lf 8412679167994082541622) (lf 401441) (lf 401441)) (node (lf 811083) (lf 6936615359831718608908) (lf 811083) (lf 811083)) (node (lf 16912523271) (lf 990873288190951444) (lf 16912523271) (lf 16912523271)))) (node (node (node (lf 1253511) (lf 123156846125100) (lf 8117450182627737239578) (lf 1253511)) (node (lf 11745468587) (lf 981879282806915102) (lf 11745468587) (lf 11745468587)) (node (lf 112713499443340) (lf 123159664312404) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577650871) (lf 828739303558807564) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 1026922978682372154) (lf 828753597209968678) (lf 3288604689)) (node (lf 11879686313) (lf 1035947767908483102) (lf 11879686313) (lf 11879686313)) (node (lf 1549287205854937160) (lf 1022413882368851988) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3309861) (lf 8117288046444081840142) (lf 3309861) (lf 3309861))) (node (node (lf 12416393367) (lf 136354072313861) (lf 8117459208518689669180) (lf 12416393367)) (node (lf 11584825526706189451290) (lf 138550679355444) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779)) (node (lf 3277145) (lf 8117288049742616723476) (lf 3277145) (lf 3277145))) (node (node (lf 15033704592) (lf 113254932578332) (lf 15033704592) (lf 15033704592)) (node (lf 125907840311491) (lf 981886979388637242) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005)) (node (lf 5637373957) (lf 7305631311597431685142) (lf 5637373957) (lf 5637373957))))) (node (node (node (node (lf 548883) (lf 16911663111) (lf 846759199626461206) (lf 548883)) (node (lf 8412490009117514285188) (lf 927853678659469340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 927853679062138956) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 6493947545257412608012) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 138550143131694) (lf 747685504442744864) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 16643424286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513254010252525584) (lf 1117018066275565654) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974943) (lf 972854491232206860) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 1035940073407561804) (lf 104465416568880) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 918828887621337132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955624935450) (lf 1022405086678351898) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3506485) (lf 8117414147233648443406) (lf 3506485) (lf 3506485))) (node (node (lf 981886983751221386) (lf 138553900974085) (lf 972885277960503364) (lf 981886983751221386)) (node (lf 33539064504365) (lf 15033073716) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288199) (lf 138001326522428) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309929) (lf 792714903646765076) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 119855693643806) (lf 720660608143589402) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 119852807913500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1117010369022967884) (lf 5302231115) (lf 5302231115)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603))) (node (node (lf 112709673787531) (lf 16912523316) (lf 8117414157129253093408) (lf 112709673787531)) (node (lf 26941189349415) (lf 981896874993221662) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 1022420478901846028) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293453) (lf 8117234003248553295886) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 136353267359822) (lf 7969840217733447778360) (lf 47830836387863)) (node (lf 105015642841255) (lf 1008926174841880620) (lf 105015642841255) (lf 105015642841255)) (node (lf 139103322218715) (lf 1130504672277626912) (lf 139103322218715) (lf 139103322218715)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 51131384602653) (lf 16911679516) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819316918) (lf 16913465396) (lf 12819316918) (lf 12819316918)) (node (lf 136904835899593) (lf 124809065988176) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 882809990501924884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 94567060111404) (lf 828746999200677914) (lf 1237127)) (node (lf 12416524455) (lf 16644833308) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 8412679181188222074958) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023543) (lf 7305703363693911605260) (lf 2023543) (lf 2023543))) (node (node (lf 927820697673220230) (lf 102263507550266) (lf 792723700679311396) (lf 927820697673220230)) (node (lf 131403384938639) (lf 125351037141022) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1022424877082640398) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440925) (lf 7231817309306648477710) (lf 3440925) (lf 3440925))) (node (node (lf 1677910037) (lf 981902375437156438) (lf 882809993186279484) (lf 1677910037)) (node (lf 136901614297241) (lf 7896134300734210031662) (lf 136901614297241) (lf 136901614297241)) (node (lf 6375989279) (lf 1130506871569350692) (lf 6375989279) (lf 6375989279)) (node (lf 3342673) (lf 7969687075554907602964) (lf 3342673) (lf 3342673))) (node (node (lf 52228882915351) (lf 918829986595848220) (lf 52228882915351) (lf 52228882915351)) (node (lf 13356277955) (lf 138553498976310) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 7969633027961332547596) (lf 1958115) (lf 1958115)) (node (lf 94566925828124) (lf 6936669408524805292054) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1253509) (lf 136350984929285) (lf 84668704227354) (lf 1253509)) (node (lf 11745452195) (lf 136350984929310) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1035947767908483156) (lf 1695823) (lf 1695823)) (node (lf 136905641238713) (lf 7969840193544191967244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715087) (lf 136351925182522) (lf 846767995719483430) (lf 10805715087)) (node (lf 3691421747) (lf 126458870415390) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854838808) (lf 1022424877485293588) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227943) (lf 855775198195269646) (lf 3227943) (lf 3227943))) (node (node (lf 14563877013) (lf 138553095938138) (lf 8117540273311982485564) (lf 14563877013)) (node (lf 105016045559963) (lf 138550947823668) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 1022420481854636088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440987) (lf 6493992585651732906004) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 15032811548) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 138550948036666) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 666609716973174796) (lf 7449927727) (lf 7449927727)) (node (lf 117656804573212) (lf 6936723451720333836310) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1335429) (lf 95666571690014) (lf 990896381693231126) (lf 1335429)) (node (lf 1368103) (lf 123158993141788) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1135020369485873228) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 5637570565) (lf 855780696961450016) (lf 13624270987)) (node (lf 103915460059301) (lf 136351656099870) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 1117018066544001114) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 8117540246923703418892) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 138552156397644) (lf 8117450194722365145136) (lf 1220629)) (node (lf 1499191) (lf 8486430109994477797420) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 124807321698330) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473719) (lf 104463134752782) (lf 3473719) (lf 3473719))) (node (node (lf 51129505521691) (lf 16913465477) (lf 972886377472131142) (lf 51129505521691)) (node (lf 4094074909) (lf 123159664312372) (lf 4094074909) (lf 4094074909)) (node (lf 9076870068535266394310) (lf 15235268702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539307) (lf 855785094202720276) (lf 3539307) (lf 3539307)))) (node (node (node (lf 303109) (lf 125353251864606) (lf 8117306067439661121562) (lf 303109)) (node (lf 1384489) (lf 16912121884) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 136354475901004) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 6789140486433576091660) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 100064484294710) (lf 990896382364319776) (lf 918813498284261508)) (node (lf 11142328842871013425166) (lf 138552155930654) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 102762974708232082422267924) (lf 1130522263121756172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3244303) (lf 6789077437138304417806) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 117653516222469) (lf 104465953325112) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 136354475638828) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499295962) (lf 138001461280800) (lf 138553499295962) (lf 138553499295962)) (node (lf 3342663) (lf 855766402504769556) (lf 3342663) (lf 3342663))) (node (node (lf 51131384569869) (lf 918828887084204060) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094107681) (lf 8043708257722201391158) (lf 4094107681) (lf 4094107681)) (node (lf 9150634525732254580904) (lf 1022438076188426328) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408255) (lf 104463537520660) (lf 3408255) (lf 3408255)))) (node (node (node (lf 204805) (lf 918828887084204037) (lf 846761397710192666) (lf 204805)) (node (lf 15637749925) (lf 136354877718556) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 8412697195586731589710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798679) (lf 792710506539778060) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 981886979388424197) (lf 846766896207855652) (lf 1187857)) (node (lf 8781505959783715651726) (lf 981902372551442462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 1022438071222370318) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490079) (lf 693632414249074702) (lf 3490079) (lf 3490079))) (node (node (lf 2214797333) (lf 136353803845637) (lf 990896384243367996) (lf 2214797333)) (node (lf 1116994424628641944) (lf 1135020367472607278) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709823844512) (lf 1022435873675477028) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490133) (lf 6125039689778361270292) (lf 3490133) (lf 3490133))) (node (node (lf 10551960966121102983182) (lf 981880382318559260) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14161600707) (lf 1117019163639726134) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 5682263784414951669772) (lf 1859787) (lf 1859787)) (node (lf 8925904924) (lf 693636811356061718) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 1384593) (lf 95666437521454) (lf 8560280126788628873242) (lf 1384593)) (node (lf 12550758539) (lf 123156979630110) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 126458870415444) (lf 52232104501263) (lf 52232104501263)) (node (lf 1121531563521933496) (lf 882809989965053964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 138550948454458) (lf 91265773994022) (lf 11879587985)) (node (lf 12282388643) (lf 136354743484446) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509721) (lf 1022438071625023508) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440941) (lf 7231916388498450808846) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 126458870669414) (lf 990899682912469060) (lf 1269787)) (node (lf 105015911276699) (lf 123158993141812) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705812644037) (lf 1022425979412856888) (lf 134705812644037) (lf 134705812644037)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 918834384642424860) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1008926175781404730) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958119) (lf 6493929530858903093260) (lf 1958119) (lf 1958119)) (node (lf 15033491484) (lf 7231916392896497319958) (lf 15033491484) (lf 15033491484))))) (node (node (node (node (lf 1335431) (lf 112159112134686) (lf 972859989193064470) (lf 1335431)) (node (lf 56628540203047) (lf 113255335444508) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1026932871938080844) (lf 7047159881) (lf 7047159881)) (node (lf 2023669) (lf 693631314737446924) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 119852807651335) (lf 6936804522011184791584) (lf 1155085)) (node (lf 103915728511117) (lf 963872580610506782) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 136354878718054) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 5534689832924518449166) (lf 3178761) (lf 3178761))) (node (node (lf 83417800140907063963435012) (lf 963883579015348302) (lf 990888681219424304) (lf 83417800140907063963435012)) (node (lf 105015777091763) (lf 123156845723692) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 1130522264061280282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 882783597659455502) (lf 3391803) (lf 3391803))) (node (node (lf 33537051025421) (lf 113254932398108) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685099180) (lf 123159932780596) (lf 12685099180) (lf 12685099180)) (node (lf 1621353597059530792) (lf 1022435875822960708) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3391859) (lf 8117396136133673811988) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1351813) (lf 16643244037) (lf 6789194537325686030362) (lf 1351813)) (node (lf 7046766631) (lf 1035945568885194780) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 963883575726997582) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 6936723446222775697420) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 136351656747062) (lf 891800693458386976) (lf 25840603750411)) (node (lf 105015240155303) (lf 123159127375902) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721031) (lf 1022398488803180558) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 7305586271203111387150) (lf 3326229) (lf 3326229))) (node (node (lf 118209782161559) (lf 15033475156) (lf 8117450199120411656248) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1135033561478119468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 1022435873407041568) (lf 6376087639) (lf 6376087639)) (node (lf 3490125) (lf 5903651739295679725588) (lf 3490125) (lf 3490125))) (node (node (lf 85837127663781805736230924) (lf 981879282806915100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 123157516812342) (lf 499745) (lf 499745)) (node (lf 892971) (lf 5534662810227242549260) (lf 892971) (lf 892971)) (node (lf 3539327) (lf 990873288056635412) (lf 3539327) (lf 3539327)))) (node (node (node (lf 598057) (lf 94566926155820) (lf 882809990904578074) (lf 598057)) (node (lf 1400875) (lf 837764092583575582) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 138553499172942) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 7305739392490930634764) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957263) (lf 123157785649210) (lf 792724800190939174) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 136353803845662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 1022399588717477908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 6936696425724523053070) (lf 3244321) (lf 3244321))) (node (node (lf 5972959257) (lf 1026940568519524357) (lf 882808887366418492) (lf 5972959257)) (node (lf 32439015923739) (lf 8486466139891008454702) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 3490135) (lf 855771900062990356) (lf 3490135) (lf 3490135))) (node (node (lf 10625473221738958618640) (lf 136351119163420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 8486421110491804434490) (lf 55531042021443) (lf 55531042021443)) (node (lf 1663147) (lf 6493920523659648335884) (lf 1663147) (lf 1663147)) (node (lf 102263507337244) (lf 6789122477532624715798) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1646761) (lf 95666437783598) (lf 6936714450018637217824) (lf 1646761)) (node (lf 33538393350181) (lf 112155286732830) (lf 33538393350181) (lf 33538393350181)) (node (lf 130855776895174) (lf 138553900974164) (lf 130855776895174) (lf 130855776895174)) (node (lf 2072827) (lf 104463000649740) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 112159112200268) (lf 855787295105056816) (lf 1812111379)) (node (lf 31339638579237) (lf 16913465374) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930329) (lf 1022420479572934678) (lf 136904298930329) (lf 136904298930329)) (node (lf 3440943) (lf 855785093800067086) (lf 3440943) (lf 3440943))) (node (node (lf 50031738740763) (lf 16913268869) (lf 108864402604102) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 113255335444532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099005867797004452) (lf 138001058086968) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457381) (lf 6936723450620822208532) (lf 3457381) (lf 3457381))) (node (node (lf 55528894308389) (lf 138550679355420) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1035951072080609338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 7231799293808627335180) (lf 16040911023) (lf 16040911023)) (node (lf 126450682527749) (lf 855785094336938006) (lf 126450682527749) (lf 126450682527749)))))) (node (node (node (node (node (lf 286731) (lf 16644104220) (lf 846759198686937110) (lf 286731)) (node (lf 88255274414894044227608580) (lf 1035930175722176540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 1117019163908161594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973810352) (lf 675616916227932172) (lf 15973810352) (lf 15973810352))) (node (node (lf 1812062219) (lf 136351119163397) (lf 6789149504627947126816) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 15032811550) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1513254010252525640) (lf 1026943874704900182) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139105000128700) (lf 7969885229540465754124) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14161191059) (lf 123158993625164) (lf 846773493277622320) (lf 14161191059)) (node (lf 33538661720085) (lf 138550008250412) (lf 33538661720085) (lf 33538661720085)) (node (lf 52233044189211) (lf 1022438071759241238) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375413) (lf 7305757407988951777294) (lf 3375413) (lf 3375413))) (node (node (lf 119859250946194) (lf 138553767010404) (lf 891820483728162884) (lf 119859250946194)) (node (lf 4094124085) (lf 138552290164788) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563297027211302) (lf 1022435875286089788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 6936768486617095995412) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 9060384798) (lf 6936696432321592819738) (lf 1335443)) (node (lf 127005875298467) (lf 136353266909212) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 1008923977966075980) (lf 15638012101) (lf 15638012101)) (node (lf 2056439) (lf 855771899526119436) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 16643424261) (lf 828750298675085344) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 927853678659469342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133264076869) (lf 1022405085738827788) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326217) (lf 6936642382528994508814) (lf 3326217) (lf 3326217))) (node (node (lf 10000416900) (lf 1026933971449659397) (lf 855787295641927736) (lf 10000416900)) (node (lf 135802505339063) (lf 8043744281021662281772) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398229021) (lf 1022407286104293408) (lf 51133398229021) (lf 51133398229021)) (node (lf 3350935) (lf 972855591146553358) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 125351036698652) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 16913268788) (lf 105015911309487) (lf 105015911309487)) (node (lf 16712016101) (lf 1022435875957178438) (lf 16712016101) (lf 16712016101)) (node (lf 3252619) (lf 7969840197942238478356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 16912539678) (lf 6936804518712649908250) (lf 319495)) (node (lf 7046897705) (lf 138553095569436) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 138552290213966) (lf 1679437) (lf 1679437)) (node (lf 16712114405) (lf 6789194529629104635916) (lf 16712114405) (lf 16712114405))) (node (node (lf 113811198713999) (lf 918836587625283642) (lf 6936768495413189017636) (lf 113811198713999)) (node (lf 96218744414351) (lf 117653516222494) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1130491476929937422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 6789095451536813932558) (lf 3293463) (lf 3293463))) (node (node (lf 963870386017198214) (lf 16644087892) (lf 101161378644024) (lf 963870386017198214)) (node (lf 3825639465) (lf 7896125293534955274286) (lf 3825639465) (lf 3825639465)) (node (lf 6376054863) (lf 1044959918857977888) (lf 6376054863) (lf 6376054863)) (node (lf 3211601) (lf 855768601528057876) (lf 3211601) (lf 3211601))) (node (node (lf 52229017165847) (lf 138550008184860) (lf 52229017165847) (lf 52229017165847)) (node (lf 1441184869865881632) (lf 8486466144289054965814) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811051) (lf 855762003921321996) (lf 811051) (lf 811051)) (node (lf 8925724700) (lf 5903651740395191353366) (lf 8925724700) (lf 8925724700)))) (node (node (node (lf 1384583) (lf 1026915279751708677) (lf 882790195668746266) (lf 1384583)) (node (lf 11611234467) (lf 123156845395998) (lf 11611234467) (lf 11611234467)) (node (lf 120960038027404) (lf 136353803845716) (lf 120960038027404) (lf 120960038027404)) (node (lf 136905775456473) (lf 855787292689137676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436088337) (lf 1035930175722176517) (lf 855787294433968166) (lf 5436088337)) (node (lf 11879686289) (lf 136354072313886) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 1022418280415428628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326245) (lf 720654012013346830) (lf 3326245) (lf 3326245))) (node (node (lf 14563877015) (lf 136354072666202) (lf 891816086621175868) (lf 14563877015)) (node (lf 1414162721943142426) (lf 123157785034804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859747) (lf 124806381568048) (lf 1859747) (lf 1859747)) (node (lf 3342681) (lf 720657310548230164) (lf 3342681) (lf 3342681))) (node (node (lf 123156108083344) (lf 5637570588) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 123157785247802) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999)) (node (lf 8926167068) (lf 8117288050842128351254) (lf 8926167068) (lf 8926167068))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912539676) (lf 8560136009401529499670) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 112155823800348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 7896134317226884448332) (lf 5436416071) (lf 5436416071)) (node (lf 958515) (lf 6789095450437302304780) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 138550143148078) (lf 747685505382268960) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 918834384642424862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513254010252492816) (lf 138555109851222) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 210014640652382) (lf 990868890010124300) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013756563) (lf 136353132675077) (lf 7305793455477668479024) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 7896125292435443646508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765561280206010400794) (lf 1130491477735243802) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522869) (lf 846754801579950094) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 138553901228134) (lf 990899676470018116) (lf 18143888236565)) (node (lf 33539064504349) (lf 16643686452) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108608413863) (lf 124807724646468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 8117360107336654782484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 119855827861534) (lf 7969714100451206758426) (lf 1089541)) (node (lf 8486322021408760414342) (lf 15033073692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 1135024767532449868) (lf 6107537483) (lf 6107537483)) (node (lf 2056419) (lf 8117288045344570212364) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835723) (lf 16912539700) (lf 846764697184600096) (lf 112711552835723)) (node (lf 26941189316623) (lf 123158993141790) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 124807321583628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326221) (lf 666610816484802574) (lf 3326221) (lf 3326221))) (node (node (lf 47830836371475) (lf 138552290164741) (lf 8117414170323392626744) (lf 47830836371475)) (node (lf 105015642841239) (lf 8412697176895033917484) (lf 105015642841239) (lf 105015642841239)) (node (lf 139103053766861) (lf 1022420480244023328) (lf 139103053766861) (lf 139103053766861)) (node (lf 3342661) (lf 6493929535256949604372) (lf 3342661) (lf 3342661))) (node (node (lf 33537050976269) (lf 783720896249823260) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819316910) (lf 918834385179476022) (lf 12819316910) (lf 12819316910)) (node (lf 136904835899561) (lf 124809334456400) (lf 136904835899561) (lf 136904835899561)) (node (lf 3416479) (lf 104463537405972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 819749693805658117) (lf 8117396139432208695322) (lf 1368199)) (node (lf 15637749927) (lf 16913268764) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8486466157483194499150) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 792710505600253964) (lf 974951) (lf 974951))) (node (node (lf 7600842263877932630150) (lf 102263641767994) (lf 6936804524210208047140) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 126450682986526) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804250415303) (lf 1022425976594284558) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490077) (lf 693632413309550606) (lf 3490077) (lf 3490077))) (node (node (lf 2214797335) (lf 123159664697430) (lf 891817192441036860) (lf 2214797335)) (node (lf 101717040758936) (lf 8043708253324154880046) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709890961569) (lf 124807321780260) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375445) (lf 8117261028144852451348) (lf 3375445) (lf 3375445))) (node (node (lf 52228882915343) (lf 927837185984806940) (lf 52228882915343) (lf 52228882915343)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 8117206980551277395980) (lf 2056431) (lf 2056431)) (node (lf 95666437472284) (lf 855768601662275606) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1384581) (lf 136350985658412) (lf 8117540254620284813338) (lf 1384581)) (node (lf 12550791339) (lf 138550008184862) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 136354072313940) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905641107641) (lf 8117414146134136815628) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11879456911) (lf 136351925198906) (lf 104464745365542) (lf 11879456911)) (node (lf 3959857203) (lf 16644833310) (lf 3959857203) (lf 3959857203)) (node (lf 1549287205720621080) (lf 1022425976996937748) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260711) (lf 747675609777618958) (lf 3260711) (lf 3260711))) (node (node (lf 12416458905) (lf 125359359041636) (lf 972880879913992252) (lf 12416458905)) (node (lf 103916399648939) (lf 927853678659469364) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076773038304280612) (lf 1130506872911527992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 6789140490831622602772) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 125351036878876) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 8043744288718243676218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909391) (lf 5682272791614206427148) (lf 909391) (lf 909391)) (node (lf 119852807454725) (lf 747680007824130070) (lf 119852807454725) (lf 119852807454725))))) (node (node (node (node (lf 1597573) (lf 8925904926) (lf 104463671738390) (lf 1597573)) (node (lf 30239724216359) (lf 1026932871938015260) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 963882476215369804) (lf 7047028805) (lf 7047028805)) (node (lf 811059) (lf 693631313797922828) (lf 811059) (lf 811059))) (node (node (lf 11476885643) (lf 8926167092) (lf 792721500716531744) (lf 11476885643)) (node (lf 103915460059277) (lf 138550679355422) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 138555109883994) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 972854491634925580) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 113258623828046) (lf 882802290296651824) (lf 46731190542357)) (node (lf 31339772698647) (lf 1135020367338389548) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241098) (lf 138001461231642) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178809) (lf 990896381156360206) (lf 3178809) (lf 3178809))) (node (node (lf 15944730714125) (lf 94560953024540) (lf 990900775981645894) (lf 15944730714125)) (node (lf 4094009373) (lf 1026938369496236084) (lf 4094009373) (lf 4094009373)) (node (lf 9076870068535266394278) (lf 16845881438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 126450682544133) (lf 855775199000576026) (lf 565253)) (node (lf 2751782949) (lf 981902372551442460) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 138553499156556) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 6936714439023520940044) (lf 1859763) (lf 1859763))) (node (node (lf 918828891447050372) (lf 963870384741597238) (lf 104464342827040) (lf 918828891447050372)) (node (lf 97318524510375) (lf 113255335444510) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726246480931749908) (lf 1022438071088152588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260687) (lf 6936651389728249266190) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546404981246148614) (lf 117656670355540) (lf 990896383974932536) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 138553498894380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520908) (lf 1022424878290599968) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375437) (lf 7305586274501646270484) (lf 3375437) (lf 3375437))) (node (node (lf 85837127663781805736280084) (lf 927836086473162780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 1117005969499996214) (lf 499769) (lf 499769)) (node (lf 909421) (lf 124809066037336) (lf 909421) (lf 909421)) (node (lf 3441023) (lf 8117450179329202356244) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598021) (lf 918828890909671468) (lf 7969840201240773361690) (lf 598021)) (node (lf 12416589993) (lf 138553900974108) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1117012568180473934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 6936804511016068513804) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 981886982274367546) (lf 104464611262500) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 123159664312350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068102) (lf 78071970119694) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522847) (lf 6051252710184853962766) (lf 3522847) (lf 3522847))) (node (node (lf 3825410069) (lf 138552827101189) (lf 104466221875260) (lf 3825410069)) (node (lf 1116994424628641944) (lf 981880382318870574) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101296800) (lf 1022418281623388198) (lf 15101296800) (lf 15101296800)) (node (lf 3539285) (lf 6493974571253223391252) (lf 3539285) (lf 3539285))) (node (node (lf 10551960966121102950414) (lf 123156979630108) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 14161633475) (lf 138555109589046) (lf 14161633475) (lf 14161633475)) (node (lf 1859755) (lf 5903624713299868942348) (lf 1859755) (lf 1859755)) (node (lf 9060122652) (lf 8117261029244364079126) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1646737) (lf 837765197128482862) (lf 6125057710773940551712) (lf 1646737)) (node (lf 1417261) (lf 1035923578652311582) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 16644833364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1121531563521802424) (lf 104463000535052) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 792721505079378060) (lf 927853678659469317) (lf 6936804530807277813808) (lf 792721505079378060)) (node (lf 12282388627) (lf 138553766739998) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 124804502634516) (lf 136903762043081) (lf 136903762043081)) (node (lf 3457325) (lf 792711605111881742) (lf 3457325) (lf 3457325))) (node (node (lf 32437673631771) (lf 126458870685798) (lf 107764890976324) (lf 32437673631771)) (node (lf 105015911211163) (lf 1035940071326974004) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705812644005) (lf 124806918438968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 100061195714588) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 8486484160886587736122) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958095) (lf 6789077436038792790028) (lf 1958095) (lf 1958095)) (node (lf 125351036682245) (lf 792716003158392854) (lf 125351036682245) (lf 125351036682245))))) (node (node (node (node (lf 1597575) (lf 112159246352414) (lf 990874387702579222) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 963883575726948380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1035940071327039564) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 6125039685380314759180) (lf 2056437) (lf 2056437))) (node (node (lf 42333143965709) (lf 15033475124) (lf 855785095008026656) (lf 42333143965709)) (node (lf 103915460010125) (lf 123157785034782) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 138553901973606) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 5682263785514463297550) (lf 3211529) (lf 3211529))) (node (node (lf 83418980732527781374738436) (lf 981897977390645326) (lf 96763332132912) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 1026915279752036396) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 1022438072027676698) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440955) (lf 882783598598979598) (lf 3440955) (lf 3440955))) (node (node (lf 51129237069837) (lf 5637390364) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198956) (lf 136354072313908) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638257893) (lf 1022438074846249028) (lf 15638257893) (lf 15638257893)) (node (lf 3424627) (lf 828743701605318676) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1613957) (lf 16644087838) (lf 6936768489915630878746) (lf 1613957)) (node (lf 3288670245) (lf 136353803845660) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 981897974504915022) (lf 13893197963) (lf 13893197963)) (node (lf 7852564565) (lf 855775198061051916) (lf 7852564565) (lf 7852564565))) (node (node (lf 43433863667727) (lf 138550679355397) (lf 990879885126402080) (lf 43433863667727)) (node (lf 97318524477583) (lf 1026933971449659422) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 1022399588314824718) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 8117243010447808053262) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 15033491540) (lf 882806688343162936) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 136351119212590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938719) (lf 1022438072430329888) (lf 52232909938719) (lf 52232909938719)) (node (lf 3539277) (lf 6125012668180596998164) (lf 3539277) (lf 3539277))) (node (node (lf 18144022454295) (lf 123156845395996) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825606689) (lf 136351656345654) (lf 3825606689) (lf 3825606689)) (node (lf 909411) (lf 5903597691702104670220) (lf 909411) (lf 909411)) (node (lf 94566925828103) (lf 81370169344020) (lf 94566925828103) (lf 94566925828103)))) (node (node (node (lf 79791760605869320014184452) (lf 963864887183458348) (lf 104463940059162) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 927836086473162782) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 1135033563759820878) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 828739302619283468) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 123157785665594) (lf 6936804525309719674918) (lf 2214731789)) (node (lf 11879702701) (lf 138552827101214) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270018969750) (lf 1022401787740766228) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195173) (lf 855771899660337166) (lf 3195173) (lf 3195173))) (node (node (lf 5973155865) (lf 1026940570734198874) (lf 8560172059089269456956) (lf 5973155865)) (node (lf 1414163272303001642) (lf 136354475655214) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 843875) (lf 1130504673351368752) (lf 843875) (lf 843875)) (node (lf 3178841) (lf 7231844334202947633172) (lf 3178841) (lf 3178841))) (node (node (lf 10805772432) (lf 138550142418972) (lf 10805772432) (lf 10805772432)) (node (lf 46734412161093) (lf 1008919578711539770) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126030763894587562) (lf 6789068428839538032652) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 112159112134684) (lf 6936696430122569564182) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 7379454317793767374980) (lf 981880385204600878) (lf 855774099891585056) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 113254932578334) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 16913465428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056411) (lf 882782498147827724) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 963882479503720524) (lf 7305757426680649449520) (lf 1812127763)) (node (lf 29140480991253) (lf 837764092583641132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 1130506870629826582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3457327) (lf 7305739393590442262542) (lf 3457327) (lf 3457327))) (node (node (lf 120409073868947) (lf 16913268871) (lf 12751454288) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 963883575726948404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099004218327990436) (lf 138001461510204) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506533) (lf 855775198597922836) (lf 3506533) (lf 3506533))) (node (node (lf 55528894341157) (lf 918836583665713180) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 136354475753530) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040714415) (lf 7305586270103599759372) (lf 16040714415) (lf 16040714415)) (node (lf 126452763508764) (lf 828744801116946454) (lf 126452763508764) (lf 126452763508764)))))) (node (node (node (node (node (lf 548875) (lf 16911663109) (lf 7969840199041750106134) (lf 548875)) (node (lf 125905424130211) (lf 136351924568092) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 1135033562417643578) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1949872) (lf 5903651734897633214476) (lf 1949872) (lf 1949872))) (node (node (lf 9597722763) (lf 136351119876142) (lf 6936723457217891975200) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 125351036878878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 136354475982934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104999932092) (lf 8117459182130410602508) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10403111059) (lf 1026932871938015237) (lf 972881984928546864) (lf 10403111059)) (node (lf 93089501971846011145191444) (lf 8043618180232095678508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765570287955625001034) (lf 124804636852246) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424565) (lf 846754800640425998) (lf 3424565) (lf 3424565))) (node (node (lf 119859250946186) (lf 138553767026788) (lf 891820484667686980) (lf 119859250946186)) (node (lf 4094124077) (lf 117653516222516) (lf 4094124077) (lf 4094124077)) (node (lf 131407277777095) (lf 1022438074309378108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 855780696156143636) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 117656670355486) (lf 855771900465643546) (lf 1597587)) (node (lf 127005875364007) (lf 138552290164764) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 8412679180088710447180) (lf 15638143177) (lf 15638143177)) (node (lf 2023651) (lf 7231844329804901122060) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 16644087860) (lf 855787294031314976) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 112155823800350) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51133264076821) (lf 1022407284762116108) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195149) (lf 855765302590472206) (lf 3195149) (lf 3195149))) (node (node (lf 10201768068) (lf 1026933973664432206) (lf 7231970454783723536440) (lf 10201768068)) (node (lf 101717107859607) (lf 8486466138791496826924) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995575837) (lf 1022413883174158368) (lf 51132995575837) (lf 51132995575837)) (node (lf 3440961) (lf 990869989656068110) (lf 3440961) (lf 3440961))) (node (node (lf 33537319477261) (lf 126450682544156) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015844192430) (lf 136354743484468) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638241481) (lf 1022438074980466758) (lf 15638241481) (lf 15638241481)) (node (lf 3449251) (lf 8117414150532183326740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 783720902088310828) (lf 855785094605373466) (lf 581639)) (node (lf 11342766245) (lf 125359358771228) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 8043744299713359953998) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980549861) (lf 6936768482219049484300) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198697611) (lf 927843786880041018) (lf 855780697229885476) (lf 113811198697611)) (node (lf 105015105904783) (lf 119852807913502) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038389123694614) (lf 1022413881966198798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326231) (lf 6936669404126758780942) (lf 3326231) (lf 3326231))) (node (node (lf 963870385950048390) (lf 16912121861) (lf 8117540271112959230008) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 1135019267960963118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232641437727) (lf 1022418281489170468) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244369) (lf 7231817312605183361044) (lf 3244369) (lf 3244369))) (node (node (lf 52229017165839) (lf 95661001654300) (lf 52229017165839) (lf 52229017165839)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 614443) (lf 7231763265011608305676) (lf 614443) (lf 614443)) (node (lf 9059942428) (lf 6493947550754970746902) (lf 9059942428) (lf 9059942428)))) (node (node (node (lf 1646727) (lf 1026915281966759980) (lf 8117459189826991996954) (lf 1646727)) (node (lf 12550774955) (lf 1026915279751708702) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 138552827101268) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775456441) (lf 7231970430594467725324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 1035930175722176519) (lf 846767994779959334) (lf 5436219409)) (node (lf 797232803100295312) (lf 138553095569438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1549287205854937112) (lf 1022420479438716948) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3162407) (lf 6936714440123032567822) (lf 3162407) (lf 3162407))) (node (node (lf 10805780629) (lf 138553095569413) (lf 103360401899580) (lf 10805780629)) (node (lf 105016045559987) (lf 1035930175722176564) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 1022435874480783408) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 8560009907512451268628) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 117653515960348) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1035930175722389562) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909415) (lf 7969660049559096819724) (lf 909415) (lf 909415)) (node (lf 9060384796) (lf 720658410059857942) (lf 9060384796) (lf 9060384796))))) (node (node (node (node (lf 1138821) (lf 94566925828126) (lf 882809990636142614) (lf 1138821)) (node (lf 1026915284114751620) (lf 963882476215304220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 8043708269816829296716) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 6936669403027247153164) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 102263507337268) (lf 6789194540624220913696) (lf 10403045515)) (node (lf 103915728511147) (lf 123157516566558) (lf 103915728511147) (lf 103915728511147)) (node (lf 1513254010118275088) (lf 136354476015706) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3162371) (lf 76972122832908) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 136353133142092) (lf 882802289357127728) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 7896134299634698403884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765570287405265141786) (lf 1022420479841370138) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 882809990099271694) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 138553901244518) (lf 990900775847329862) (lf 18143888236557)) (node (lf 33539064438813) (lf 16912121908) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 15235268688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 792714904586289172) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106501) (lf 15033475102) (lf 8117288053041151606810) (lf 106501)) (node (lf 8486322024707362447494) (lf 126450682986524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107553867) (lf 1117012568046256204) (lf 6107553867) (lf 6107553867)) (node (lf 2056403) (lf 720652912501719052) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 918834388467810358) (lf 882809991307231264) (lf 112711552868493)) (node (lf 11142328842871013457958) (lf 1035940071326973982) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762089264516544363790356) (lf 1022424876948422668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162383) (lf 5682272792713718054926) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 138552290615374) (lf 846777891324133432) (lf 47832447049751)) (node (lf 105015642742935) (lf 1117012565898772524) (lf 105015642742935) (lf 105015642742935)) (node (lf 139103322218701) (lf 1130506871300915232) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227975) (lf 6789077440436839301140) (lf 3227975) (lf 3227975))) (node (node (lf 51129237020685) (lf 94561490010140) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819284142) (lf 7896125297933001785398) (lf 12819284142) (lf 12819284142)) (node (lf 16712016073) (lf 15234482256) (lf 16712016073) (lf 16712016073)) (node (lf 3359103) (lf 972881983049498644) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 819749699107340332) (lf 828747000140202010) (lf 1630343)) (node (lf 11879653541) (lf 136354743484444) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 1135024767666667598) (lf 51132727140365) (lf 51132727140365)) (node (lf 974935) (lf 7969786150348663422988) (lf 974935) (lf 974935))) (node (node (lf 927837190414786694) (lf 963872580610506759) (lf 7231952429390097743908) (lf 927837190414786694)) (node (lf 8781505959783715651750) (lf 16643686430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 124804099866638) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522845) (lf 7969687072256372719630) (lf 3522845) (lf 3522845))) (node (node (lf 3825410071) (lf 123159664713814) (lf 104466221760572) (lf 3825410071)) (node (lf 136351858475176) (lf 1008919577906233390) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101296856) (lf 1022424878559035428) (lf 15101296856) (lf 15101296856)) (node (lf 3424597) (lf 693635712783958036) (lf 3424597) (lf 3424597))) (node (node (lf 52228882882575) (lf 95663149137948) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161584323) (lf 1117018064128081974) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 639588119208902668) (lf 1958091) (lf 1958091)) (node (lf 95666571690012) (lf 7231817313704694988822) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1646725) (lf 138550008184837) (lf 972862188216320026) (lf 1646725)) (node (lf 11745452171) (lf 95661001654302) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 138553095569492) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835801273) (lf 846753702068322316) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715085) (lf 138550947823621) (lf 104464745480230) (lf 10805715085)) (node (lf 3959873587) (lf 16913268766) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509769) (lf 124804502519828) (lf 123709622509769) (lf 123709622509769)) (node (lf 3309863) (lf 6936768483318561112078) (lf 3309863) (lf 3309863))) (node (node (lf 14563942553) (lf 125359359058020) (lf 990895278423507004) (lf 14563942553)) (node (lf 103916399648923) (lf 112155823800372) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678058756990325784612) (lf 124807321944120) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490139) (lf 6936714443421567451156) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 16643424284) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 8486466146488078221370) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909359) (lf 5903633720499123699724) (lf 909359) (lf 909359)) (node (lf 119855693643804) (lf 6936768487716607623190) (lf 119855693643804) (lf 119855693643804))))) (node (node (node (node (lf 1138823) (lf 102263507337246) (lf 891795195900248086) (lf 1138823)) (node (lf 56628003282983) (lf 136353132675100) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 981896874993287244) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 7969687071156861091852) (lf 679987) (lf 679987))) (node (node (lf 13624369291) (lf 119852807651333) (lf 8117360113933724549152) (lf 13624369291)) (node (lf 103915728511141) (lf 927843783054671902) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 136354744500324) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 8560262104693537964044) (lf 3547567) (lf 3547567))) (node (node (lf 46732801155093) (lf 963883575726948357) (lf 891809489551409200) (lf 46732801155093)) (node (lf 11437512781245968695334) (lf 963864884029325356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126020867820241050) (lf 1022424877887946778) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3309881) (lf 104463134867470) (lf 3309881) (lf 3309881))) (node (node (lf 33537051025429) (lf 95660598870044) (lf 118753564754000) (lf 33537051025429)) (node (lf 33538661785629) (lf 136353803845684) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 828743700665794580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 126452763508766) (lf 8117315074638915878938) (lf 1155205)) (node (lf 3288670247) (lf 123159664312348) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1135033563625603148) (lf 13758980235) (lf 13758980235)) (node (lf 1728691) (lf 8117306059743079727116) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401540) (lf 981884780365135877) (lf 882793493264105504) (lf 918828891648401540)) (node (lf 105015240155307) (lf 963883575726948382) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400518164) (lf 124803965763596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195157) (lf 855766402102116366) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279848181766) (lf 119852807913477) (lf 104465953439800) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 1117018063456993324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944780) (lf 1022425977802244128) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440973) (lf 8117243013746342936596) (lf 3440973) (lf 3440973))) (node (node (lf 85837127663781805736280076) (lf 94563637493788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094042145) (lf 1135020368009478198) (lf 4094042145) (lf 4094042145)) (node (lf 893027) (lf 124809334472796) (lf 893027) (lf 893027)) (node (lf 3473791) (lf 8117459186528457113620) (lf 3473791) (lf 3473791)))) (node (node (node (lf 598033) (lf 927836090164428844) (lf 8117414153830718210074) (lf 598033)) (node (lf 15637815465) (lf 16913465372) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 1135026966689955918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986667575) (lf 855785093665849356) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731791) (lf 981886979388424199) (lf 6936768496512700645414) (lf 2214731791)) (node (lf 1450033) (lf 1026938369496236062) (lf 1450033) (lf 1450033)) (node (lf 972895731106496662) (lf 124804099981326) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178785) (lf 6125039686479826386958) (lf 3178785) (lf 3178785))) (node (node (lf 5972893717) (lf 138552827502678) (lf 882808886426894396) (lf 5972893717)) (node (lf 136351858360472) (lf 123156979941422) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101264032) (lf 124807321796646) (lf 15101264032) (lf 15101264032)) (node (lf 3424599) (lf 6789122476433113088020) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 1026916379263352860) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 918836584202731578) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056395) (lf 6051198665889813790732) (lf 2056395) (lf 2056395)) (node (lf 100064484048924) (lf 693636812295585814) (lf 100064484048924) (lf 100064484048924)))) (node (node (node (lf 1384601) (lf 918829990421299246) (lf 6493992592248802672672) (lf 1384601)) (node (lf 26941055131685) (lf 136351119163422) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 16913268820) (lf 113813078204559) (lf 113813078204559)) (node (lf 1121531562716496056) (lf 972881982512627724) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1204243) (lf 927853682350473292) (lf 855785096081768496) (lf 1204243)) (node (lf 12550824099) (lf 136354877718558) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 1022401787874983958) (lf 136903762043033) (lf 136903762043033)) (node (lf 3522861) (lf 792711606051405838) (lf 3522861) (lf 3522861))) (node (node (lf 50029859676187) (lf 16644833413) (lf 108864402489414) (lf 50029859676187)) (node (lf 102816351084699) (lf 136353132675124) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474179749) (lf 1022435875017654328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 738671709057744916) (lf 3375461) (lf 3375461))) (node (node (lf 8338730055520019054755) (lf 123157516566556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 1117012566838296634) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958063) (lf 6936651388628737638412) (lf 1958063) (lf 1958063)) (node (lf 125353251864604) (lf 792716004097916950) (lf 125353251864604) (lf 125353251864604))))) (node (node (node (node (lf 1204363) (lf 113258623778846) (lf 6125039693076896153626) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 981897974504865820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 136353132740684) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 15033491508) (lf 7231952427191074488352) (lf 42334217707533)) (node (lf 846773498580123812) (lf 1035930175722176542) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 16913465568) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 5903624714399380570126) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840614172431630340) (lf 981897977524863054) (lf 8117540266714912718896) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 1035922479140995116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1130524463084568602) (lf 1810525) (lf 1810525)) (node (lf 3473723) (lf 8117459183229922230286) (lf 3473723) (lf 3473723))) (node (node (lf 51131384569883) (lf 117653515780124) (lf 51131384569883) (lf 51131384569883)) (node (lf 16912982202) (lf 125359358771252) (lf 16912982202) (lf 16912982202)) (node (lf 136904835916005) (lf 124807723860036) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473779) (lf 855787293226008596) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 16911679493) (lf 855780696558796826) (lf 1105927)) (node (lf 3825541157) (lf 138552827101212) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 123159127425102) (lf 14698504387) (lf 14698504387)) (node (lf 7852564533) (lf 7231871351402665394188) (lf 7852564533) (lf 7852564533))) (node (node (lf 81604190059559036492267526) (lf 138550680002614) (lf 87967239110688) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 1035941170838618142) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 675618015739559950) (lf 3211543) (lf 3211543))) (node (node (lf 819738705199775878) (lf 125353251864660) (lf 891813886658396216) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 1135007173332877358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 1130524463487221792) (lf 6376087631) (lf 6376087631)) (node (lf 3457359) (lf 6493947549655459119124) (lf 3457359) (lf 3457359))) (node (node (lf 18144022454287) (lf 1026915279751708700) (lf 18144022454287) (lf 18144022454287)) (node (lf 466993) (lf 138550679601206) (lf 466993) (lf 466993)) (node (lf 909387) (lf 6493893502061884063756) (lf 909387) (lf 909387)) (node (lf 95666437472263) (lf 8117540251321749930004) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1106053) (lf 981879282806915077) (lf 990896381961666586) (lf 1106053)) (node (lf 3959791659) (lf 94563637493790) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 138555109785678) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 7969822179145682452492) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 1026922976333217797) (lf 855785095410679846) (lf 3288473613)) (node (lf 11879702697) (lf 123159932780574) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 1022405086275698708) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227941) (lf 7231844330904412749838) (lf 3227941) (lf 3227941))) (node (node (lf 10268893333) (lf 1035947767908483077) (lf 891816085681651772) (lf 10268893333)) (node (lf 1414163272303001626) (lf 138553498910766) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1876195) (lf 1130506872374657072) (lf 1876195) (lf 1876195)) (node (lf 3211609) (lf 720657309608706068) (lf 3211609) (lf 3211609))) (node (node (lf 123156108083344) (lf 102258474123292) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 8486430117691059191866) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 6936642381429482881036) (lf 7315693645) (lf 7315693645)) (node (lf 112159246352412) (lf 855771900197208086) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 1138699) (lf 123156980342830) (lf 7231862355198526914592) (lf 1138699)) (node (lf 33538393350157) (lf 5637570590) (lf 33538393350157) (lf 33538393350157)) (node (lf 130855776895118) (lf 1008926177660452950) (lf 130855776895118) (lf 130855776895118)) (node (lf 2056379) (lf 8117450174931155845132) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 981896874993221637) (lf 846773492338098224) (lf 10134659219)) (node (lf 33538930286629) (lf 123156845461548) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 1022424877619511318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3522863) (lf 828740402130911246) (lf 3522863) (lf 3522863))) (node (node (lf 120409073868939) (lf 136354743484421) (lf 990910678028746840) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 981897974504865844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273252903) (lf 1022424880169648188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539301) (lf 7231871355800711905300) (lf 3539301) (lf 3539301))) (node (node (lf 88253503491431971867082756) (lf 102260219002908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 138553499009082) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040927409) (lf 675616915288408076) (lf 16040927409) (lf 16040927409)) (node (lf 16643227653) (lf 855787293360226326) (lf 16643227653) (lf 16643227653)))))))
set_option maxRecDepth 524288 in
private def p28734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c26192150b011d5e6b6866f0b4616c42cc89870ab6357c33e85d70b9a1d5c27d84f1167a49e46bd864f0bae1734024804f131e11f42f3926b8d1a49ac49847458e8a49ee3d586a6a4f3255c6bdd2751af60f046a14b3d967a14ec29f8957189e01f493bc0ed08fd2cf64b58c8300fa1514076847f18ad1d5e33e8c911ada19bc2d185b10b32261c2ad8d5f0c6218942eb85cd0cfe2ffc64e85e70c9a1d5c27b8165191231dc29d84970c7a1a343db87b50f2e1e9c3c3879d0b06186410982ef06762f2a3abc97d00fa03b43ab853f08fe316a3abc97d00fa0b845af82e5166a19342f384e124261a34109821b0f6a2f2c3d3833b066e1d5c0949277167a322293bc4f700fa0b841d6527582de49ce079807c9adb173430049878b9a261c695c5a50c01261e6af85cd1a56261c12a85b10c05357e2e68d5d8b5e18024c3c5cd130e181a64cc66f0aad261e69592750b9a26144c3807d01e618043378c989a5749d493986250c3a19cc2d885af1a5635b41df83c11abe49dc6974d2ba4ea187431286730b6216bc1dc83bb076a3574695927781e626144c3807ca4eb49dc2d29274a4ef189430e867102e219ca6becd33077635f293ac6250c3a49d40b681711933155c64c52758cea13ec64c52738cfe0e7a938c4ed0d4301743508762a3d747ac34f526f891e49b63b091eb8f4a1d1a2ecc5d90b9a47ac03e804905a91b7e3d286dea4d71edc92f9254a4d305c403e41878b821a320c2c187003e0612933c33f066e041c0b181408e471c8c3958770a4cb1e9c3ab47418eea1d028eac1790a4a4752931c72b0e454986389925f8f2e1e1a92ec2d90561496e2008592a49b19fc92652178aba485a92cc0ed0195495e2e986330a3549561fc8580a49b0de43118684a49709541ab523381420f7c22a51bf886211828d1c6a100b91c5e3b98716967b125c2624b039fee0efc7fe4699975649345ce8ba32466468c28f852f249627bc5bb8b8d0ece10b434c87350eee2cf48e78ba70bbe0f7c22a80a11606099c8df4b3da4662e8c9268b9d2346492c3b386990e6a1bc45c6852f16ee10b44f7851f07060e643408b030142178c22a83d907be2e9c2af857d03f20a3416b82d9167a49462fb8606a34749345ce923324a20e644f78b03171a148c92a9123077e0b648c1914923462cf23c7c78f0b9149565d185550a9e03cc929c16f03b9494633f8686a49f10ec91d524da49a27bc919924f086a144c5bb925106d6460c2938b8ca4a3493c92685130cfe1a1c5d5524f97562e8c33f852b0a2a1884341524da49a2eaa913c67f0c6e0bdc17c92270a3949365d192330cfe229c29585190a2e110421a862116ee1a245c6839913de2c0c05a852701423a62925c52f16ee2e3490cc42d2431492613685dca48f1ec43b352458802078a921c5f50c0149062fa91eea47f041c0a344dd87fa11ea26bc4dd0c52135a91ec5f508f548ee2fa85dca47310f421c802aa46748e45cb92331706152c54552398a922a2a919c67f1516150c5ce8ba30876126491985148b0b15742c252378ac217e4200865f0b2d48d621891eea46714ac5d55231849a091c2bd522f8ac21594115522d8d321e342e4476f84920aec17346958d2a1dba915c7ad0ed148a604b817d244f10fc0155225886e10cc01546918d221da2911c0270305488604b83d5021e00aa90fc7850f6948762b1856500551ce63cb8738a43714bc3435219892a1484283503f8abe40fa37fc55f23dd1a5e34b86fe8df7160c37d87858f4e1e1290bc3f90b0948563c387970eb1484e12e82d90d1a4834157521185de0d72907c493098540fe323857a9fe30344067808f01d603b48498ff1037a40fa37ec7970df9483637e87970f6d482e06880cf003e01c40a046a18f2a1a82904c3cb0809481e01d824703d60832902c3230699480e07981e4816300dc14d80b0a4031adc8ffc7ab0db147f624c8516820704140818638a3f717dc058808d04de1772093c039024d078e33081e2a3f318ac31b84d4a3cf163421091e6a3ef15842c785dca3eb013c1e88431080547ce026826304ca08aa8f8cd37081a34e28f7c67f04ce17728f6c4310bb941d611b823d20e9479e02691e6a3d70134125807c824304040b48120a3d310d42ee51e7845a00a420351e582da07728f1c04f084201f28f0c29d23ad477e0808120a3bb0a7c8eb51db86d606028ecc0ef03b9475e01b80b08dbb1eac36e51d586c6474e30b850ca3a307f41cb8692a39f19ec3238684a39b194434651cb8f3a1e9c38e51c981fe04928d7c67d235d471e8d5868c8d27149c1ef863d0142156c2b887790d261cde37987370516171c22a51c580e213f28e1c73b0b921a543c851a1893219f48d0851d087e10128e0c7b10e311a4634887b2a337466c28e428b8bc60a2a8d2c55b0c7e17848d251bf8ab60f7c31e84550ae2026c0fc82a4a37b157c2bc51bb8d821e9435951b98cc618e28dbc25f06c11ca634b8728a36b108c33851b3825e07428d8c67d093246be21d8514a35b19f48d051ab8f6646a63d6871a8517028414551a785da0d728d2c1fd0ae1468e1d2834ea2b30f7c8ac47438d5e1ea43a151a188760d4624c851c869f0d4403b834ea33f0f2c20e864507d51ebe3d887aea33b0e5405081b6a337127c250802a83c715842fd82270b2d07860f0807103c5) (ReplayFast.packedGroup 6 0xf47d590af034239ca445c77b1c460654812477b831a068470747799e763a7c0e68f6483ab12a45db405f83aa00f42ec898500be1c643bc476183fa1d823bcc871007622ac0fe83910746352202fc05f03a91be60fe86f880bf49e402f4767807200dc6748cad034234c202fc88b0b96174c034800f00be2104064880908fe076449780bd19851c6e2a692028de749840fd41d5a4f200f42ec898503aa1c6443887670b321c6c37988bf11561d862f0855b0c7e0e4417583430ada0c24393c77b0f2e1c22379c71b03aa1c642fb8767007a17644c2835b0de60b5c30346f390e217842cc855b115618fc1c8856d0ef21e9c379828704b6097c47882f1074a0e8c1bc471b83aa1c64438803d0bb24a0c4c24719806e00ec37dc2dd04c60a8237cc63f0ab6178416c825d072215b414382b38ef21e9c37941d583aa1be4159803b007a4a2c83f46f980d2003c02f803b108203244bd8ed483f70bac1a1831683ab075415981fa87e7174430342b3911600f42ec8985006e25241ef891308c610c449780bd1081075644587670b4626342f58599007a17644c2855b03aa22fc32a821b0566160c16b82d90f0621c43d6871b250d075601e85d9130a00dc01d88ab03fa21c40ea8f750c0d07560fd81d511560d6c44587670b4626342f5806d00be004c11582d70df20fcc32e8dc70ce91be617482f111e209841c2835d05621b4637e871e87e719bc1f941d5807a17644c2888b00da017c3b385a3002608ac4c685990ab6186c311866b129222ac1ef891303aa22fc10d834305660f0c84241d580da017c3b385a3002608ac01e8037067604a42318469085210c421a851f125e25a424a88410a82141c3b487ad0da24a2c0ea41fb86b6222c036805f0ece168c009822b131a00f42ec8985002a01bc0fd86f90e32181c37d85f5055a24bc202910f08de443238cc88b00d201b416b82e70e4e1c6431f88aa8e4f00e401b803d117e086c7bf8e3f2502422238cc5990ab600e401e865d11561c649458f5d215e49cc17e831b0e4e18e432687a709221d8238cc65d0cea22ac2ad8037007600f46e382e905e223c4130838506ba1c643d887770ad6177c48984630bb60e7c1524dc780d6004402f86390676132c0a0497b83b220223e1d1cb0c311bee84483c321b11be63b3866907e7155c4bd41fb92920d6c44587670b4626342cc803d0bb226142ad909f07e60b5c0fd82b30cba22fa1f9c88b00d200dc007805f007600f430385d10bea0a84066887105b23bca0fdc1fb11550ace2f5865504361bec15941fb80d201b4173827505ae263444585eb00be004c1158037001e00f40fd87c30df2244c1f984631dbe10c406647c380d600f403688bf069a086c1a190e087e726343e18069007200dc016800f00be005401e806f1226118c218892f080a033478c8ea91b8e0fcc0a981a101ba49f237cc63d0ab6177c2b587770ef61ec43cb86f90ea20ac413088f110120bc408c85270c72124425a509f8cd622ac9458039007a3d74181909ea51720240ec8840a5131ec437c5287806e00ec15082a704b6099c1c188f106ba0bb445552858b961802941c1fd11554a060d0880897332e6402e527f85720afc1c04767a4f21d9a93ec05d173202a293cc06b00d20772939c303060a0f12935c5f704da0e9416a4f6780d201b41734d6d88f218023b3cd6d1ed226344558949007a17644c2805f002a01bc40481191ece1d9c92184049ecf202401c803d108207647ae85691ecd3de63018f758ba20a826b6cf6900be004c0368d6d04553da62f986009adb17dc30049878be616523c6c65b09e219c23b3c03900763de47ba857f1ed117662af86450b4a15e21adc9871ada16642d185d9131a19342f3867f11e219f44b48037007a156c2eb84631226177c21689490c7a12541ef85210ad61ddc3d887670f1a1e6428685c906b6186290ac7970ef547fe33f82bf075947ae2f385808d3f1e9434f805c9afb12346bdd1eb00b9357e15d822a9a9749d45f08674986b1d7435ec7a90d792fc627d807c97c305b4939479b8f5a1e6c30c48b188de22c230ec1db0c3a1b025dbcba9023a1eae3af86b78f561ada5d4c41309d92e6693d869c967b03e40994b3b8a7614fc6244b2998a2151463f45d98b9a17643034b15992230d42908c769613059409f46a7a3fe1a9a456c7b50e231e9c388479d87260e5458247878f4e1d863ce86188eaf1e943b046af8f521aba30ec7a50db517666b685a30b6216644c38d5f0c4a19fc30e87570cea1764038816d02c60d2c3c382dd075219fc1cf8d7c8f0f159c1738211115a19fc1ce8d7d057e1e1a456c67f073a2cec60388ad17511e1e2ad862f0c4a175c2e6867f09b211fc3c3867f073a2fc45cc8b29115b0e146bd47878c9a179c456868d0f6e1ecc3cb87ad0f0e1c6c92a8be1162a2edc12f8387242122b62a2855718b517662d885a30c4a187433a85990ab619f431785d70b9a22b417085d900fa478c15f804b131e136c23e85e70c9a2cf49358956915b16c42d185990ab618bc31285d70b9a19fc584807d23c6012c02488f3131e223445684db08fa179c3268261070a0bb44ab893106ba495492f871e9613159c33f82e501e60e74108921516122dac0fe83911a95485633f839d242a155c59a5215870e352c0fe8557174935ee0fe8d4a8987)) (q (ReplayFast.packedGroup 6 0x49562ef9254a54b14849529218a5cb1ecc9159218a5c704d435e869aa5c3191c8de52df811e032a96ec10703014b6e2a68676a5b310c423d456b8ad612b496bc7530ef94b562988682a5a714b434152d1887614ac28a52cf885a141a966c5290a294b2e1278210a593190c33952c7892a4ae62178506a54b12b494bc72d0ed54a4e083813ea507135c26a849d027d49fe2cc856aa4cf126428a525587be15aa909c0ed019d482e12e874e825b0f2c203412b81724972006c12b025a003434d509f8c7e427a902c047259547ee02392c8a3d7012496351d58abe4a928dac2f52505130e2ae84c2a34310b48ea519b9fc2499a86cc03723f5357e33e919a8af3157c2bc4be18ca6495259ec5ef24251ec602791a08d27178c34945838aba160a3d4c65b23691e9e31490d88f4b069494b47a38cfe49fa3bdc1a30ef51e860218b3c8f3f15748f54797809a357a3cac25517c11e4632d92928f1f058c902478b8096482a3c0c251069915ae2ad856a823700c408d45818aba1602100c0330401080e019820283ff00cc0ff43e1806a0f82053c02f014d028e01780a2814b00bc05240a9805e02a209ac043026904ce0218132826f010c09b4131808604c208fc031023d02fe02080be8187010406140c18082030210fc045043d08860228220843b011410e42058066081208ec03102390fee02383fa8eeb1ec43c847498f621e02376c7950dd91b863ca86e08d6b1e5435a47318f2a1d22397c7950e611bae3d286ea8d831e94360472b8f4a1cba386c72b0e191bde39586f68dab1cac36a46cf8e561b3a3adc7750eb51d4e3ba87528e771dd439d46d38eea1b4a366c7750d991d3e3cb878e8e0f1e9c383472d8f4e1d3a392c7250e591d9639287648e971c943a547338e4a1cca3b9c7730f151c0e3b987028ddf1dcc37746e38ee61b8a006c7a900191b9e3d486e68c331e8c30c47998f4218623c9c79f0c311e463cc86188b931e4c2e446a58f22172202ec6a500b91a8e351805c8d3b1a7402e469b8d3601723d6c3df0bbe18f422a809b054a07e42b847698a8605ec1af861706c2171c30985c10d1a1ecc3d687690a1d15b62ad856c8adf156c2b745718ab615c28e8c5e323a10f4602783d0a4b3012495c4b0980962c2292bc04924b1261e2b0898686b719ec1ad40b181e202c2918c55f246148260279208a47f012c91f521b8cf6486a1a8c67d06a147f633e91fc824300e409051e7849a479a8efc03923bd08a6026822884570134115422d809a08b2118c04d0461101e0278406880b013c2024403809e100a204c04f081108be026822e841700ec10545198cfa146228bc67d0a2d0e0633f83808a3b19f428e45158cfa145228dc67d0a3502d601b80b4816700dc05941f78aca07da1ebc56307ad049601c8124819b012406640d1809203422cbc5610b2d472601c91c88283012c0a041438096050a0a3c04b028d05160258144819f012406740c980920322065c049019502de01b80b6824700e4091413f809604fa2bdc55f0af516562b085948b2715842c9420980760822108c03b0421083601d820c841f00ec10743e9807a0fa21f3c03d07cd0fb601e83ec87d700f41f543ef807a0fba1bcc67f06f10dee33f837a86fb19fc1be437f8cfe0dfa2bec55f0af91a2633d86888d0f19ec34346858cf61a12341c67b0d0548be33e9256a33f0134917468f807a467a006c68f00194b2e07392c9881a35f2963c0c90122024c2ee43d3880e158c1e98638a58318e408892c0a58b175413982710c724b0e24d849d00554b062ea92c083ab055c01a81d4a583174c04c921ca57f4afc84d83bf21214afe1e083c321e94af61ea8443003e128a2c1c5e70b050f461e88404a577187c3138670a573024c06542d384da0e9416952b7809201341684ea98ac2089c75452b58c8a157c2bd867304a24a3a959d2b30a8a152c56e52b395864ac62a48c4ea55f19142d28670850f17840fe8286a55b32442a18aeea4b7196c2fa85610b46496a33cc6792557013c26b52a98bd64a9e326868ca54b15942ea820d05414a8e1728bb6a5430efc1e190a4a5030d2c94051b5869604ec19d45798c8a46d42bc529f8cb6136431086748cf3196c26b84d907a6101233bc6770c3619e294ecbf10ab14a6e73c8fb1034242ca94cc16f03c92fc627c8bf0a423484450c8c210a4630c294bc18d0342386294ac16502c619d2949c4f709b54a463158623251f19c4339817106994a362fa928b886211fa943c4f709ad4a0e7f08025020e08ac19f5281869201f293ec65d0b620d243394fbd9c4a3d6c0d790b29f733ef4756846f1f7140a678b917d08de45ea7f0c04b009a0cfa76fcedf1fc2072481452798a4e0f7c8e55273a05e3f940e48ee2a4c3005c00c8182a4234844293852518dd484651985211489472e7da9063032a39fa8d3caef03b22932886c5f51ab943862ae85eb0caa086c2c150d98c42132c33a509f8ab61ddc382856d061216641a08672a113158475450858e121bd63cb86f4a0ff00dc01e84689eeb06546854f5387f236a270fd0211eaa065470f44818bea1202779c26124213b5613091a69c3b407c70e81951ea53aa62d18659130d39ce14785dc9c7f168c7b44dc7931a084c16b82ae976f17d4303498d8b4617cc301497b892e14ec284473f8f2e1cfa45fc039006e) (ReplayFast.packedGroup 6 0x1a0aa1bc77124c60d7a158c5cb056236e62cc8600856315841cc8bfd17460e0c2e5855f056236e421085b305c6181a6dcc561193636e462c9437190e3d4e2a28f52a86f189c31984df09aa109c0b285009b73172c2e9847a8563158464d85e70c9a172c2e986031b720b5c16e8b5d1daa1c7c37e925f05621e7c05c83f108e6120c62c54358c8e1a22a19c34d062613a409a46a18d421392985c41708da0fec9858486a8631cbc3b1542f82ca133c20f84fea85b0f2c1f5542b887611faa14c24b045916462c685910ce1509e0f58208a84b03c48eb542385ee09c41bc54218afa094c8de541f82d6477aa0ece6f21a609f4882541b81e2118aa0cc0ef08c9505e07592faa82b2d3c2a58a72a82710d4294851893af18dc4eb54098bb609c41398d5ea6bf03cc94c52a584a2084293fc64326d9489e2cc87608b6f16dc4ea49dd8cba0ce22dbc5b713b92f862ae8be09ed3190c34249db82c205024ecc071027d275e28e8441244d274e24c84d493a3100432f84d4939f19744e6c67f26bd272e21d847a9393093c17345b78b6e190c4ed49c785e20de24d6c59d1ed116de2db89da932f48b437847938e9e1e4a2dbd3051396273c2db83d907be17644eb479989e219d22dbd30513961a0c29589d3085a273c24a851f281227342db85e30bbe26b44eb936d132e271c4e48507254a0bb434a84e10f32192c95749cd8d0614ac4e9851f139e4c144e587cd0f9e276429d89d10cb613c433a86710b5e14fc4e68bb70f2a155a4ecc42d092a502428392a50eda1a5427092150f7249fc325865913b2179c346527fa8124abc338927f13ad265e2a1899686130c241758618a82348543b6540f8e761df2a06c2530421502e21283eea813273c32089c6a80f097c1ae54058cc218e2a01c1eb045150062d8805f00f94ffe33486650c7104e6012801f02724e8a9fec407080647d49c453fb8216042431c53f9810e03a48eb80b3278203249fbc4310bfa4d429fac5fb059d4fce012802101d605840648223027d4fc60b284cf02814fbe25480f9023d4fb62e78462a7d711742ee53e985ee09c41bf53e782ce048a9f2d1ed07cd4f8e01780e10d35162e2c38479080913362c584cd080d4f862ed84648e671ccc36343e189520f241f053df808e010c80b47038d461c0c16d472587c21c9435653dd80f601e41a640098262002410e53db82da07929ecc42108114f5e2e784648d771c9435d478182da1e029eac6610bf6089c2ca433d847e00cc021814f23450cd619e862b06690d4e17a8352a7a70bcc1a946e3821a18e2355c1ef041902a602b805b08160fac1f38567088a080435580a886530ca418f86388d571b8c35553d18aee0faa9e7c08901654f3604a8182a7970f2c096859f07d54f2604080c1014a49ec35840c38102030a9e3c3bf21394f1684e83bf21254f0e2b983eaa783021c07480caa77f18d4313833aa77b10ec28e53bb849e08329dcc25104150c26175834306114ede32e8336a76b126426c53b3894618e29d8c63d0c7e2e329d7c497092631ba3e1c7c31da94eb606c80d721294eae04280c09db3039406d8ed8891700c401a80331ee51216242805709154ea607682bf23fe47aa9d3c6e30d454e961918144a7474b0c26c42b184c20ac2096c41d025907fe0f481fea7430a64105539f870a0e441c989b0a73b0afc07682e6a72f099c9cb936ca37319fc17891b8a73705ac093539984ce0df29cbc62306fd4e5605e8dbca6ef0bc49bb539385f20dfa9c8c0ef016d4e3e0b08144a71b03ac067538b8bf208942cb53898bf217729c3c08903054e160478182a70717bc346538183923b729bfc64106860bac9bec11906154dee05e8edca6770bac99d534b8bbe4d2a9bcc2ed070a0d7a9bbc3a504da0e029bac42d08a94dce27580f9186a04d2274cc3509d14dc692386c88caf043c251802303050c66097865706314dbe3218670a6db0e64342536b844e0cfa9b4c0e1091e4d9e3a280a6a6cb041c0a051b5a36a08ac010818286330d0c1758318a6c7097499a5361830a409a9afc2f10c714d762fc865f0802164a9adc1fd0c7e15b29acc5c706c94d5e3218674a6ab0bcc115535384c60a8a9a8c2630bb94d3e0fe8308a69b1254284534b87be15c29a4c42f0be211d29a3c36f0c714d1691c85dca6874b141bf534188624c4e2fc93128b87170c283533f82be04fa99ec6510ed61a543c387b90b7a473299dc55d0caa1e1a905c5f124154ce6139837ca66f0b5c99ac0bd0be20ac2999c7230a151c360b281448c331c3430c533182da0d52997c17506bd4cb685690b520624cae1b58184a653058409f51b7870e46da993c5fd0bb94c961b583aaa647099c1bc532186fe09b41d7531f9af6122298ec09101a14c6e04591d6a63305b403e52cd886a4b3298bc5250a154c562948554a627100423d53118c724c3e1e783e6a61b19043c3530b8e561d1a984c1ef04114c1e1e58402a60b14bc3415303827e007c068530183ba155a97fc44d1d2916ae32386828af316ac2bc52fd87be4a9297dc08f01914be632192c9084e19d297bc10725eb058c09f52f3804e10123c4c25506991d0621784970f061e2491587410eb6143c23a81c9098d4bc60b48122a5df09b41bc51c7a38e1da2976c2ed06bd427e0fe909ea5d7023c06852e98206048a973c52b2361))) (q (q (ReplayFast.packedGroup 6 0x528698383cb27c91b8e08786e2814b020406a80a4a93f01dc03981dca93b07a410e547582e251d2a4dc54d02de1402a4cc4272929525e8dd8130a92b05bc9b35405804a08a411582f5280916262c485f70455524e2bb85b2a92316341165481832a5202a47c42507d552362108406a91705c4337842709fd522607780b2a90f03bc8eb5485879610741f3548381c2113405254818106029230ec14d037a1874099547f864e092c1a6547d81020354060547b8b4a180aa3cd3fb028151de20f8402864b021c07480b286370c9418d8638a8eb09641ab54738022006403e5471801e005c03e546f80e201d4280546d88be0f9aa35c65b0cb2101aa34c2590b65513e0e2944ea8cf022c04685dca8cb11c40e380c0a7a310949e85427848e509aa31c1c9275551860b29364a8bf266c29f89a0a8bb03a48eb5367806e03bc03e44898822036c226808126ce1222a2dc3851da951661e783eca8af11dc23c85dc85870ae416185dc851b12fc09940a784fa029a142c2850b760a32a28c4210b1a0f42a26c575240d1eae03a807307d600a4106411d823a1eac2725445820e2c22a1dc16b0245471603a91c4a77f08ac9ddc02101914e9e11a81e904054da612c82510af548060ed920102394c7e15e822b004203323bdc77b1ba606446ef530b8c8e0832158c61f05621a1214fc29f054a03c40594db1870a27f26b5c08f2439351e2ea8db099cb012c02693be99c333846a38d6b060a33926d8c2a51b560a8a20ac4151b4210446d841ff860a07fa97cc0e923f7021c06451f1807600dc15250e181ba020c0514dab8abe15949dd4d7b81ce03646674ce19af6339c17f8ce09af70c041818d48840b4e9c1024d77806a00cc6a74415883210546cc4d5b9ab6068c0c88cdc9ab7339c0c68d0e9a7334e465581a119cd34e60d18d5a9a6f005c03080b298cb189c31984d50b96174c23d8cdf1a7234dc69d91d518ca35026bac0870199356e0d38ca089171b0c09942b189160ac4a268ca98b9619bc30042b19952155c1584d55831a354e07d81d499b701cc0388356996301e403d83569953356c8f2848a98cb11b425d8c3a89170ac430f848b18ca15343414c659952187c158848b1b560e6434193050a563192654cca909160ac41cc86270abe158c30f8683260a19d429583ed1a8a31946788d9b077e359c14d82971962354c226830316ed31960c286271a8a157c2b183ed0c3e19d46ad8d5518ca322c66d8d7382c2077266dccdb095233fa6adc0692875322e6368543159d319630f86270cea18cc09484d9097a157c2b183ed147a31946458b9721c230aa6aacd9f19ea34842548a3118da05e45f44d4582ce049a692c35f036a1b3439044e982a212f427481329953122c15886270b96157c2b1861f0d064c142a683ed1af219d46bb86011ae2104c6ba85cb0abe158413a86070536095c65494510b6603849b48421000e35cc25d930a89170ac4313855f0ac215942b1861f091634a498283ed1ae200d494294451a8e349c14d825705ba3494654822b1aea514433a80dd1aaa1044247939b008a08d43a38ce502a61a7a692cd71006a157c2b085650536095c16e8ca90b6608aca268d7528a203742058d551aee123c022823502b635ea677c101024933b606a91a28ad3063c676448b99de122c15883990c4e157c2b285630c3e1a0c98286730a560fb46a28127024a01dc080820d0782157c6928d351a1615a46018a4f02f2324a6a2c55f0ac60fb469383c1052e349469a8d5b0ad22e9a677c48b07823512676c0dd010606f405186a78d4e076a245d2f90562157c2b08d61091616cc12b8d268917187c3138675288a4e6c24585630ac213c420384fb0b9616c43038d57053647c466f8ca119de33846768cf502b2037411f846d23f547c68f883c11a4947c60aa823f06061f3c8f883c1194947c60d08d391a6e34d46a091f1089a0384023846d263d4be631392f9084a109c03c9445024e0f0466f8d5b23aa2e32a2ac55f0aca5122a29d1c10e0951466ba8d71089a32a2a27c14d026551362e5855f0ac2180430382e3288f109c2d9436386c6171c28654458abe1594129820ca8874a5c258456b8bbe0f7c2b551d59a6a12a469d50e182320f7c6754d618abe158c1f547738ee61a8a6abc2e50c0d1bce32a90e104361bca3e7c7d30faa01f23e6c7cd0f9e01f2698c169024d1d9e3d991a906bd0ac63b382b092eb25d465a81a119e525d60d281a919411d9ea21876712ea0a6c6b083bf078635bca228d3092eb172c6ae944323aa25d46ab51d58ece01cc17291d49aaf513ca2187670baa51446ab94471a620f046b7544782e201f412a944c9aaf1d9c31385610aca187c95d867504b24a0411594471aae29244ea821b13ed5146313861f288a4a6433a476780d201ac0f28766a89f510c16e85cb0baa157c1509207059d1d9e3b387f0a89b0944150544b8a8a2aea7a9c54b189125d631385cb0ba618cc2b0804b0092013c4ba84df0906253c7a98922a8870e642e59442a89309441064b3b8b96181a594cb3b1651356e6948d250606337a693cd5b1a520efc6934d5b87820f0c6ad4db59b5236d425f8d06a88f511469883c31ac20a6c656818f0342344c0908ce8a88b50ec9ed5443875a510616e8606a87f11bc902543d84b20d32a1dc07301e603bc8ea54398c3e) (ReplayFast.packedGroup 6 0x92c11554d182ca0502a67c0f303b94fd611393f4a6d719849b55147812e0224232513ba28e3e6c254913aa99b4f249eb5257859e495c16a51f9a3f22c2426f54bb85ee501c1c053e588724f922bdd42100f610942bd5231a46208aa2bdc2090af552e6a0489d7070150862be94210411161692f8584a9670bc49bb849902fe127c8cd82230055447e88f8f8d0952444a8d0c5f508624a3423d93c926a6118a2e4c42d0b921d3c931876d2341528604480b48e270c5c15786fd0e25526e0b18140a93303fc0a05497844a07daa49c49f087e1452a48c5f508fd5206a0393e8a8db0e4416c825d050d51961c98391136d0a2e2ef855b03fa09741cb922d0de20a2aa2ec267138d371e6e39088a86310842015241887649020e9c5ef0a9602f40e9868ca85b12649665407804200940c151d38bde09843a7871f0eda474c1b2524d84ce4932997c2ed071a4cba1c5c2ed0716501a8dad1b5045d0036021800ca80316bca0053438cfe4d0a900c15324011d062a08740a58b19fc96243d3809e0f4a7f8c0491fe1161e20d8586a80b0724a4b461d81fa18728cfd19f280946ce2a491b2827301ac09c51c78a86471a97ec63d25f91d0e2078742a80714b4a5d40a781be029a9f7c0db28c916261268588851b054414653e1887e52ca0ffc23503fd15a60a68568a63f03b498f43e1881e0f829e9c15127dd4f2e21293ca9fd3094c7f446a788421a9a9d6c24d292143860c790e097c317a45f0539787324e5a9c5c6612715030e06a80c2a743093c9d053a581b64eb276cc0e71db133f60b193a48b0719342c147a182961e823cfc64d0f3d1e5e124879681d303a467e53c9810e51729e1c24728054e9e0b391dea6a71074a164d7581d235d2983c4231ac14aa620e9306a413107490445bb83860714780411d82ae04722dcc2dd26a5116651684590b720e245f28c7724fe31d22dcca2d08b216d42dd8c7518ee49fc3218be50d0a2e2c176835d24c61eec2dc8c190bbe31c42d286e1052e26343018c730bea193461f868d0a962b222dcc6830a3e4b4c2dc8c68a4ef0d641cd44599636178c60c85e118e231dc32385ab135a31cc51692d318d2473c1c1851f0abe19ec2dc8be524ee30fc9548b570bee09b42ee84590bb231d2954c2d918ee178c60c85e118e2191c9698c690a7e16ec95487b70dfa4cd456452779636178c60c85e118e231dc2d5851f239e0e0c32392d318d228b42dc8be50abe19ec2fa8bb7086247b4300826d0b5249dc17345b98b7216ec0bc83610e421a542858543159149a6348868ca01b19842cb4501884e1402273c25524d1138e127820880b3138c02c84e68d37105c073869a9fd70e14a664fe9884a524a67ec087278217f40644cfb89761d0ca1884e48e8712ec23683fa8dcb01ec03a85f705cd1b86322857a8d4f163420245a18bea18122c5c4f109ad161e122815d0d3d133607894ac899303b497d44858e86121a054c0a9200210448024353803a0faa101c3cd07cd02a60549003081a40120fac65b09bd079e34285388157025c04a85dc815352141e5840b200a105c8038419201a4f0c2668cfd19f602a49748f308153102ca168567015211141e59005082e401c20c900d278653447f4804f00b602ac7ee949924624da42d08feb1ff210140f4830308d6080c24286e48157102ca169005082e401c1e580a928da402422d8419201a4f0c26694d11fd2013c01e8cfd19f6069435384c90c72079c1818ff926d219bc0b893d306a6478c055802a83cf402c2b390050832403402c805b081633f467d81f5080a161c9d382031fd6079c918822b045a17f417a858b08fd161e02c8057081633f467d86dd0dc21b6435c81db0236071c07b858b1d6907d60278cfd19f616342c38feb28ce17749d381f50dc200ac35c80f702351a9e205942d083240342ce812c815311141e5840b200a105c8038419201a4f0c26694d11fd200f46fb80a908b250b49f08f310d4e522c9e58ff929360c0c7ee94cf13dd1a9e7988417200e102c20c900d099a016402b8cfd19f6132431c900b29423f74a6793c91d6a162c3718fcb2902070435354a18b4a526a2c5c04f0b1617740fa809100554f8620b900719fa33ec97440a9888a0f2c2059005082e401c20c900d27861334a688fe919fa33ec9eb93e108ca50b4a5c94a1086a0f44a2885a11fd607a405492e982d64ba2054d009082e401c805840b285a50d46fb8419201a53447f483cb009e00f402b8f31035e02a413e8fef24ea3f749e48eb501da478c27994a914814f2623881c7279112163a58484a9a30f2c802841927a24032a67c18f03423f2c798941f200e105c80251ed8bea47b2a66c2ed28b6514ea29830aa997357ca64c17d0055531e218928d298b0b0ca61c0ed23d553063219304a97f188431486748f4f135c32d87a709a952f60b381dca97352e41f35497a8c603f4a4b460f8c1e1722a5dc4350a2a188434454b9a7c24f92a5bd21d0d1e0f2c31c82f700551b4e17892ee83a71b4c0e954b581d64b7a369c6d30f7104160b3812323be041428d54b38046009c24f81810a3552c6311833886bf0e341af54af81de52b604491d6a3273c948cb846f232552ae31486210ce152a6526852318ed529e0b18323027d52968d1876309d547d6240812d290a47d42fc847ea9470f9ca4283cd08f5)) (q (ReplayFast.packedGroup 6 0x43862fb826305ba56c25cccb9921c156c6ad882d0abef10b43a752498cfe4922aaec3952ab948160d09204a97709c4a5d55258cfa54928f4c67d23d104e60318138abab193caea534b8c7a4d2a92ac63d24a9525e1799496a6b717849ad524d87324932a5bc049090150ce0a89432862f013ca5b42ef85de0c5c77955f595562b848e88a62abe7119423493d70866523c3004b7996f2149c4f855f1947e149c61655ef84c20d72aedc65f2bb557b621d9570abd70e241c289e4abd30e241c289f087d30f2c1f45359a35248ac9ac53458bea4d121afc17906bd4d669ac850eabcf156c2ef85ef04c21d3aab8c67b2ae14b96972868cab23576429f9590abcb152464142cf84c617dc16e82ceabc7498c3dd87210d2a125c29d868d0b7e143aaf0c5f705a1577e16e8bb6abbb14ac5c554e38a4a538aaedc40109bd57662f6853f0d19575e28b86210d0557562f685450d19574e21d91ad09925242ae8c5cf0c05573ea8a8404ab9b522c2ab55cb89c2155a1f1d22507c600aaae4c65f09b1571e05e854b1e2d0f8e1f18460ab8b099c17354dfa4aa124ca6f55718bfa55c2ae1c17915bd5706abf8682861704641c6830aab7f17d4ac255bb803256eaadec109028d16762f9859cab77018c09155b987fa0f5a18bc21b0e3a1c4418b55b7804a0602382c1190eea1c12adac0a102323782ad9c1191f55274624c89d123591d669fd81468b0b16143ac55af89321474ad791fcab630c9415055af886a14e2382c7050615541612f842b2a09274632f840113a2511426f4283849a08ba13cc27905061d3aad6c08929111d9e2f681750a961d9c34651b9893246e2ad5c0ab030156a63c3876b0a0d4a5e25892970a0d4cd62ae85e70f25483699a920d2705569e0e38f02ab4b174415155a38c6e54a421f851cab4314ec56a559f886a499a98fc249263d567607580caab3717dca20552985e654a2accc3df21710d860ba8360ab2f5374303559594260f7c523559389be107c1e84aff95fe53a64f58391137952663d786f082bf057ca4c4b35966a0e54526536385b24d8a3d6c739242a156c2ef94e90f592e7e1ef8b9e98ff152463f558da8161802ac1d58d17fd5606ac18bfea58f14fc96345c3a456170aa25c4352b013d4e7a9854928953d4e7a98ad4969f17bc5a755918d224ae2ac7c1d902ea409aac5d58b0a96150c6284b4f8bda2d3aac6c3851749562e56f853f157549262fb9248a6a317dc9a854a9a9523242ac4c42109ad561e12482e6ab0b531c5db5583870e2cd2ac0c52d25a655fe3108514aafb05fc0be921caaf70e141c489ea8f370dc42ee45c5a3520e1417685c50f3516762ce8604a1671c8c9a64f159e2a404c0e190b2aaf310c4231557787be54aa57fc39507262bfaa8ec0ab2a3955d60d68e06aae70e64991557185624d42211c42307dd55be323857caadb00f401d857caad703ac8f552fd892a4bf2ab4c1cf1f91559e22080b48447495c1119228aacb09b42fb82dd256e1c6433e83a526ee0b3c0bf817d044648749149350aac707ac15055618bee0ebaaafc6632589557612e82d90511556ea3380b4aab3174c31c4615883652922e2c5c50c2a0d729dac4f10cb64ed2aabc3a306f955563229420aaa7106434f55518c42146aaa7c1951c59164e32c8592aa4f072479351c1a382491c24a81792a4d5536026804f0b2d552e2ed82a08ddb087437686c280f701ec11555498a824b1aaa3d4a709b11d163a28486aa8b07640bb81b4aa870bc41c0554183d60ceaa9fc1eb0455115e01a802f08ad54f60188035096954ee0dc830f0e0e1b2aa78c17b29e1545e2ae95168207040c092553988761462a9bc7530e1554d696b857086c309841b0540fa81e54aaa99c38904c25482a98c72d096954be2ae85e90e9d54860bc95210e460d82a96c4990c7154ae2909374aa530bd401555278a1a171c1b055258bfa10ec2ee552387d611a2a90c1791d65547e330822706750d8e92391c106c554763718188aa373acc9b881b8aa33063482655178ca61e1aa74c25b0e9d44ee21183e69d671484a74474187f21d045f044ab89563acc89d55158046009c0c05513838e3bc2a88c3cf084a0f9aa87c43108c954360e3909caa17336c8f242898142178c144550980ee01c417355079f4e39b40d090aa9fb3426481081cb1fb154162f1874eaa07095417355019db63f740e790aca9ff041ca535205835a06bc855513988da4812255d13b094e12ac89c54fd9dc63f940e790c0a9f73e5480581c71d693e560e281c31e193ace7ca84a51f3116ee2dd8ffd038e3acaa7cd023214a072c7ed54f79e563d940e78e9ea9eb38bc6de81cf1bdd53ce0cb9022a9e312542a0842f0a1d53be039807106a953b65d5834317a953ae136837c93af50244eb837e9f5f12ac7d74f8d9f1a41040ca8e5088b7116c2ee54e9892a538aa73c65b09b1539682690a3031e3982a71c42d0a195386a3380b2853f0a7c04482a4a9bf1dd43bb54dd81e202daa6dc5cf08c10f361e683eca9af09541aa510988460faa7aad4d71eaa069488454d98cb21652369c3a50da515eea10857b07cd488e0119222a6434c841bd529b80ea01e40ee51099eaa06648105107a2123e1c25391069f7b4a6c7de81a5035237827aacf3f03263d52a6bd0971f1a063482054d59f3641340ca8e60a9a7) (ReplayFast.packedGroup 6 0x1eec30895d918b210042fc8597042607ec5e4924516ba17bc8e38aec8c23184464b812b17fa292c368869502f21b5c284520d8c9a15740958bfd149605e45d182ed26f21c7463a919d892a4c324bdca4b0da21a540958bfd02f21b5c4bd4ef38ac2157c2d946d182562ff436887211746516c694d59b16b91b463908b3302562ff41c58ba2855f3bcc10d86d1055d25e6129820a92ef0bdc1388380872f519c058412b97465804599812b17920d3c1a1897703c22bb41cb8a4b03b2408c84e8d2902ee0ebc1b48c8f0bee49248f48441186602d40508e2092ef04ac1cb9321193e188c342412b95da292c0ec81e1072e04ac64781770a8640c222ac42d233904ae1cb812b0c66174c28e412b95da292c0ec960116660e540f0839726ee2d7416c825d08aa17bc4bc91e918660a243789289025647a452596010cfe1774ab3897692f317cc2fa8c9b18b219342a5920c92ef5804599867f0bba47a421d8c3318b202849ca4455872e25e44bb9408872f2e8c525960116660e5c22a836b15da31d467781192b99115622a8c8f149625dc4bc817d02fe48745769601166619fc0f081d9072a429c1b88c9f2a9210d429691e923da4924a668c5926f62d72aa4caed149607640f09601166630cca5080a11c494dc678190a703863ffa22ac455192f150c57646d78a4631d222ac4551495143e92387af0a1614242df86110d1911560b9960117461154214842f085a31646198bb7099a118c63a846507b2190424a81190a461b5caa44455993e2e8cb008b33072a11546198c750c82125408c85230a1e1dac3b886950e5a1c1c36787b9096a06d40dc83d90782026cabc937d18b2184caec4455872a178c29280a1233a142c1e1876d0e721bd422a828507b207e40fe956f192d4676292850b26e2467290bc5e9242d581e05081fd1c6d4e4e0928cef27255806b008399193d580e08c8f58ac03292c5d1867f18ea0464b0186230c5618d40819600ac072e8c5258c750232099c1bf8cef2c03292c5d1839315da57360ec81e11eb1557e044802aaa93147c9a68c74aa5b19f4a9655318a961a3254fc3752811150605e95490a822a7aa78c421080916062f58580a98710d42948460a81f0a44a1253e582c213629c5d38b158e14ec562538b8a86152463053498c42186c26a47ad885a17b496387ad0ed94b9e0c293cf24d3099c15152018a6e153a603c0f1279d3006aed840126264e2c09e923897f7150c29f8ac097eb12a47cf4be78e4653c22cdc5f52855114e24a83df0a4212d220cc42d0a4212542ef83df0ab62fbc90c92fd0eda1dac90a87390e9e1cb492a845508a6179c25a8241083203840ab859a8b0b0f7ca07934a898f161426347418ca61d025efc5f723d12f6e21a851c953f1db439f9348940b00c401a84b691cf14ec934897a91cb196c95747738db2301a36fc5a50c111b6636f86d90d051b7e5fd851f17be2f9c47388e50a5e14ac5028bdb17ea125490c876d0ed6485439c872d0dbe300431e83df0bbe4bf45f792552a5612d4120841b013a04542cdc7730b351b7e5f38bdf24321dc43678a9f239e0e0c36f954497df4864a08934a97bf2a7c5fd85490a96150c5f78bdf25ce2fd27f0c08f25b9364e23d8c05883e101a5b3c08f03011b7e08c8b668db3190c60246d7aa621daa2b4c26b2a49159e29f9028856b09240f882b50451002636086eb00110ae604080be84030f0c88583bb22aa0f0489b96032c0e34c47d9820100f201c40b18171202a460407c81d522ea159ca8485f701f2054c6ca8d930572076c90086d72b0a1af4a42828d22f50ae66ca8d93038606f478b906125be0ae49f282c28acf0f0489b83c322160eec8aa96030402058c80a8275053639ec2b490612c0e34c47d980f902e201c403c8d951b26159c16e89ab0d52070c78b4567a30207548ba81d72c020e6452581852a2a190c96983e684030f0c88583c1226e09541ab834d07764554b03820107460e6c6c98d9504aa197432185671e2e0bc47f089cf03ae1a0c36c82e71c7e01a436f9061070206fc2e8955f1346573430046df8cba09543718511236a060c19f919b015658242ff86708db336546c993770dc614440c180972491159e07682e704da4ddc371808f25be54940c14201878244dc1e1910b04aa0d341ab865d07764554b038d311f66054c6ca8d9304ea0a6c73d82010732190c34185671e2e0b74354c0ed298617d406745679b2a364c04080a324f61b640ed81c3037e4054830831f030a144431c42018786442c1dd9155052e435414d8e7b051e09d41e0913704aa0d341ab865d2c0e34c47d98153006236546c9839f05ba0bc41c084c91e2e010404080a30d5249ec36f86d903b6070c80a8327020e0504877960903d208d48c082010d3a103c2b3841322f64d4c8ba560d828a04fc32d93faac17190c34156098cda132c31c5607ac0e34c47d95607831a06848308e7b2c0b0a6c266560381ca45f2900c0f903b6480436b84a90d7a45d4099828d09724aa48bd5601a302154c297852b0d020614a039223279e49342bd83eb1cf645d40d081d4abff0be41c046b98d72047a7aac0b5016e5284a6e9391003e01c40918f54abfb38840d78f56abf749541ef940e8e6f02842f18736abf335149cd8556ab63007c038812299f7103c67d532784da4c9a9bac52526e9)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7410f8d59044249ec051871a823703bc8f240a38236028c0408ccb028b03ac8f2411b8abe159413a827d2772353a043c6e7010e332c08d8caf0102030c36e821f1ab20884022814524f600c40a98d510342353c11a869f0db6076c6c686ef037e33fca7f8d168237021c665825501861b7410f8d59044201140a280310abe15949d080f11a9e08d408d829b2c0a0b9c68b82a9010a479469a8153037e1a7c35980be823715942af93a11a9e021c12a821f1ab2030c36e86b70b9617546bf830503fe09d4a1280891a2e03ec0cb811b02a6052c69a8cff11da1e3c16a408781861adc02494551a9e1a8c69a8153081600dc043921d01ee559c6bf83050346046a205c031043e356406186dd28aa353c11a8145008a1a8c657840b1afe105413a82b117320e7c1b58d8c882b09549ce8d8c88170a040ff42219b32157c2b280e701b603846b18ccb195e559c9d0957f1afe353c13a81fe8187030c10fd42906423632061c0311ab2011435f80c319fe052c11081450d3a366407380e51ac634d40f4c25526f50516205855f0ac210546cc40c38d7e1ac40b18d8d19ca351c6b180c303d232bc0a28ccb057e032400f813e83d31ac46c68ce51a8e358c6bb840b00de030c0b186bf29ae012c6ac80450dd200c42af85652742353c0f48235043e231c6d0857f1b2e107c6cd8d9902ae212c34e41458d6236346728d471ac635dc20581630d7e535c6ac8045006203540a284f51b36055c4584d77818609549ac40c38ac2158c03a80ed01e2332c6cc8caf018611ac23791d49a8f0b5c59d4ce582c61afc6ac80450062157c2b082a919ca358c11b82ad199604fc00f80c900ea034c0758d351b32054c34e8415882e10546cd866f28d133966c682550f1d22c6110869c909703940708d350e37476465746bf8d7e0c8c6c6423b81c21a72110c55f0aca08d411b823b1a9e358c6d092172742088465746bf86261afc67f814b01f204d46cf8715897215842b184bd0982366c6028d968ddf1bbc66580ed057e4bec68b81bd23ca34d2377c1c30dcf34d4351c16d299d08866bf809b0c3e1a141dd8d3502da03cca2a924b1a8e353c14083051096500210ec0f3043a0c546b98cfe843b4a1412b86270c3e087403c806b00c6352c779421d8682172c2e9821d0e3601240278ce51b32332c23e88b11b2d08761a092032b9a353c0f48d7701e6087415482390b96174c21084271b32365c6cd86e7195e088406d8ccb010e11ec0664221808a1a8ca528d7d0dde0882373c04527c61c5437394a51afa08861fc82208e37095c07986270c3e3bcc33a94010e361a0a901c2570c4e15842b1861f08163bcc33a816f1b3210346cb948d09e2480a38ac0e11b310876aec821d06260c545998cfe843b08741e08d34843b36ac10e831519fe03cc6b9421d99d6055411c8d4f03d20c0c10e86e70e2a0d1aaecc2391b56353c0f4821d0dce1c541e08d352bb2578c6758155068d578e6d58d4f078234d4aec823903d208743738715239233fc0a78346abb30c0ca67816719d5573690b83b51afd55fe0439424aacf021c0584d51a42e35446bf8275034e028a67cccf9037a06fc65e55598c4e187c339867502d6231a3d1c7a30741552607594bc99f333e40e48cc2aa8b00e42b28563011e040401554f186d60e7aa66c16f0e35528e126822ca92f153433a54298ac21594a145395897e52928eac4051b2d359e8ea8cde99c7338c6b3537b82da0d329b7c3c31a694d660b19473294d4cfe12c86270c3e352c59d533b81e24ce6a3891d6a62f109c9064d799af233760d0818f19b9483612b8ef29aa3157c2b2920c994f3544653844d1a9d4c360788606a5fb32ac6bf844d1b0533de67b8cbf0386342a7bac24d045535e67ba8cde9adf35e41e08d409a9b35346b7830319d14a26313861f0ce9338e67184a91ac549762b0856329e1485e2af8565052e4836127820aa3f3172c2ea83ad05a2465607581dca2a715340f04b999a6a32bc68b80dd02a62e626b5c1071ad540362fc8401201923ce278936e85a717dc16948ed81e6540a471c64d2b212376b0583a291b300a4112840491a31094a5148c78b5e16c403e48c591da23cc46e804f003a012403384e109e2530424088cd11a223141f388c70a8a34a446c921925fa1db4471925f25c216642cf8be10ee534a6295960a99374664793846f2329325e2fa804f009210c423e4c8f883e11ea2c9c5a30b25321e12e925c98eb04642938fb098b3012c02784de986718ac8fc44698a5211a25fec4990cb6165a5e4c1191d3d2d760a5814d1e752cce07f933e95db454c73c81ad1f61292e320933a92f7148c1c981192a891c162169316855f17ac15746d1892a19043824595a92e15d42ca438f82323ed21b2c1a11cc90a2606492fb267107ee0df8f16830f14ec24b95e326b20d943d981868257327c0fd8c8f02564b4c0fd8c8f025610d464f852d2afd04ae0958bfd17460bb463a864114960e34144835d0e3a1c1c08c830b1866149c36886cd078206d40ba8aec85130a240958bfd04c234a2144ca4b18662ccc050812b17fa0e3c12f86d10d9a31d42938ba30716046438f81bb0dea0f0c14446d78c9e152434646118ca6485a2cbc67d2ab21472177c65505dd07ee0958bfd149605e41c4897b190e483464d865f17464de438e92630e22) (ReplayFast.packedGroup 6 0x50421d867d0c4218dc31486db27aa547ca4593008db717f436d4469806e00f4234435f83c610ec2fe947328e20b2c03e821f058a50b424c91ad25a206041d28913101200e401b835f07be261437f88ab2b6a21c21afc80903ba22fa162c037007a0b142a4894d2362227438d835f2af2240a38dc43b0a5a180cab889030fe225b48e8886286bf111429c421f859601f410f893a858b152c490421f859601f410f854b1229087e165807d03c6152449a849925a225220f1c2cb00fa51cca3881e3043e0b1438d853f06be207a38dc2cb00fa51cca3881e30a86087a162c54305890d7e165807d28e651c421481e3043e150c9228823106e205c24a825f0aba193440a82ed0f0e1c741af46038c8e55b21afc2ed06be1f1210fc21f11aa10a60c19376843f0d640c5882b0fde0774ac741e3859601f4a3981e3085220ac2a4894b12b225a4331821f12c910a60f182cb00fa51cc2a182c5105e198c21488408b1f098c8f84429907a087e27886432a8e19d20f1d473059601f410f81e309220e942a1853f102e0b1440f9245104620dc2ae864d04be205417687870e3a21041c59571101d097e3208814843f18841d2803b007a235441585490a96252c48e8959248a258410f857d12b9087e10f94a70c9a24e431e821f0c5212441ab88990b1617141f887830f3e25a42cc88f2843f18a4310879912c9078e2488621074a0b2c03e947128e610a42ed85cf2ada087c197814109a6078c30182d104be0b742c7425f89220b7412f46038bb610a401b803b0d620a842c7825f8a8620cc40b880f106e205412f88228b1f23544ae886112c2226449c825f8bc2097c32682ed0c824cd210fc5cf0c66087c9d48606843f1884165807d2ada173ca399471074a062c2c78543043e205a2c7c6212ada00f44ae882b0a962474218893912020f7c2c781cd03963ae210fd47328e20e940c582cb00fa0aa42a1853f0a7620cc40f928b1036208c1ef821f02f21f1210fc039006e00f47658e131f9e3d1c06a821f0571163e76581cf1f9d0fa602680490bb6173c16a42cb85960fa420ec41d10521514410441d8a92152c48d43e9809e012c33184df09320fa42a1854b123d0fa6410853f10590b2e02794b6858b20ac29d8826814b02942378744819b10741f4407b80823afc0228fed27be3424683807b01da033416282cb018a180a066c0411d7e01ec0768073008a3fb49ef80cd045e163c2c68604819b010475f807b01d63f9c0768ff7008a3fb480a8321077a3ff203dc0451fda4f7c68480411d7e1c6c03d80cd0b1a35b2066d3df008a3fb438d8d0900823afc03d8d0728ae07c4115824904962c0a03dc0cd00460084048809323ee01ec202471b80823afc0228fed27be342468382c5057a0b2ca2b86038bba51443014715805e010467646ef85224c6a376c53917b614ca374c6e9231211bc8c346e988e611c48c246e78c66174c28a46dd85360e8a36dc3d308f51afe6bd8cc701b63592358c2bf01911ab63768130814703b4051469d8d5a1d2c247461d945228bc1fc8a1a8aff34740c68cf28a0b36cc0d28cf089cb105c243926d09c9136e67087d4882b11acac540c38b96174c23f40018002172c06186008817124c25a423381de52f2110c0ef24a5087e8dd87a0843b172c906860680ff01fc6d7846f1b5108566da8215097612f468042159b4a1304681413782c24d92082c04b020e076a07fccdf1a7a06bc65240c38abe158ca4740878a3e153a03fc47108e6368a000c001010e155403f40878002174c2308d9d010e33ac30f81050d064842000c07f010e33ac09b8d3502ce15346c68d9b000203fc09f94a7065e35c46ac815d043a030a000c0011a2e01fc09b8d350a9a366c6cc84171b3e33fc38a81cb02a2102c363876509d5000603f81371a6a15346cd8d99082e367c0438ceb0b96174c20a821f199611fc06d821519fe073c0a88000842b059c31386330ac2158c0af84d5080a01d40ee4137810e33ac26d8d17283e1412000c08719d6105466582210eba04dc35e8001026504de02085610aca1d743b186af0d7a468c09b813304660c4c001822d017e08546ac42218442366a26dcd9f09b614160eb855700fd136e0438ceb239250ec6cc8cff003e039438a861d0322063c6bf8caf078602c46b141ff8c4e18cc025804f09b501fe2e986331b3e07fc6ce851500fe345c282857f195e0674520457f83fe174c2bf8461064915fe03f8d171b3e332c0e681ff1b3a14142e986330a2a2b7a20ac0492a8907fe6cf808719d6189c31986350c3e36640f08d3501ca01fc68b8597038207fc67f814d0e2a102c30e86c7031e1d9465782211b3650ec2998d31003e0ac4a128d2683ff021c8e48cea80ff078469a8d991b3e021c67580390202507c6cd815b043e08843ae86af03fe012c6b5921d199601fc9f741ff9b3e07fc313863309b22b52205c0fd0e2a04ca0efc0eb03bd08866cc841709d6087e6cf808719d612e438a815f19fd07fe0438ceb007207140e38cff1996012c6b541db8aca158c01b955e81870efc6b14087810e030c69a4087810e35c40aa85610aca076c6b18087077e35c20edc21d1ab21e5c6c640c3810e0f046b840a3857e4bea043c0871ac64dbc6c6816d010e087c05191e501de32bc0ca81ad1a2e35fc1b591f8814705b40438d630186)) (q (ReplayFast.packedGroup 6 0x63c1a094971eb9004e2f7841900be582c28f8603085a004c49f87e50ab6177c3c1885b24fe16d44654013885a17bc02f84192c1614ac7b48383088a190c01680150072004c01e806d0c8200ec9b68f671c7e08ac17d8119078a0f7c1af8f7f05563e221e2c0151ece017c301886705b2164a1afc42d0ab6177c22987530d490bee2f7802d00be180c3e587f704ba0b6412fc5e104bd00ee24a802d0c8210b42f7841900be3da41c186030022003c0c48e3f00761fdc3fe87db0ab6177c326826105da1e4a01dc01300da005411584950c8210b42f7805f007200dc01d803d023254cc1af86d90ab6177c1ef84530c9a3d1c6f18f731efe1d443a68755031e1d3c3ba872905560bec1e24419805a017c3018015007200f44438801025626041c98719121e25141ef852723a204644368fb51f420e64295841911d500b601688a688330984a908964805b017c01688910e322272016c02d00be0054b058419108e3d9c4318e3f0bde2edc295886910ae216c430864d0a7e4b9220cc05f1ed20e0cb0584190bbe156c00a927f10e622743e9888f0bde14ac13085c91131106602f8603114100b602f860304ea09dc01688a084ef00547b3805f0c8600dc01e960b1c7e147c13b890312e615acabc864d12762564162892084ef147c02f93050f7a2edc47d890b092a238c47b402d80be0054035806900da01bc7b48383005a09dc16c87cd0d2621ea13bc01504ea3d9c01b803b007a432425a8e30805b017cb058447002a09d47b3805f005a0b6413b87bf10fe2edc295887b10f221f431e853f0831111e00a887300d601a4036806f0f9e09742f785e10ab6005413a8f67006e00f4aae80a10de2392491684471c99017e02f89928fd317d44e547d78a464b1a3dec52f0a5624023c1c42d0142178c12e855b05161a9444a873b2aed1c66297907e871f0f7c1c745b582f2474a2c9c039006e22843fb893f121204640508dda896b0f7c05087e48853113c8874305860a0c0c72a42cb8be6164a162c4952b21078e13683a527e90056165805f002a0b2c0358069007200dc01d803d0c06190c162856b298225644b6960b0d0a125438c95790c7a147c1c1886303c624840f287f125721dac383889d03fa04647a883c106210b1616586430c06005438c960b0d0a147c1628909120621542958901092a10a445786512b2223dc92185990ec22242214c011001e10a2162c2cb0c861a14b0587190022003c16284b50a5610a6214839a896b1c6430184b500290b16165960b0e32180c00a82c50a5612d63f8896d10c6474444e42c58596582c16284b50a620b2c32d864300d613c4479943d0ce912d6165960b0a3e1c643018015116a254442e894b0ca2177c24a95910fd2246405092430b3257ea162c7190c060054162886112ba1fbc8e88898858b193c165960b0a3e1c6430180150a7610b490c876d0e720b143eb884f11720d562f19232858b005490c876b0e0e1db439c842d0e3200b497285c10b6a0b141aa87bd05fb18f420c42c58596190c34283832c16147c3018015058a22849bf87f6858b005431e923305f900564a482c5127e1c6442d801511660b2c49d94c111f61f94050889500d600dc01d806d03fa0d0c1a68e32802b24ec162893f0596225438c885b03fa2524036806b00d201bc00a80370076530447d87e5014238e2162c2c505950d56165803d0bb21c6443342cb806e00ec1aa84b5132619ec4a2890f10da15ac13182a505620b2c4b2838327ee20044758495114e24ac291817905da14fc38d44b59326205c036806b114e0d5c0fe8039007625141c884b5103e23ac40081191eda1e0c1d28f70903f09d493b456b806e00f42b548178c0626022b5c4350a5a119a25ac945007200ec40f8f6e86ab264c30189810ad612d44a283df00da01ac1aa803b007a1e0c45381fd219d12d64a2806d00d601a40378015102e208217ec06b00d201b403787f70fde1f3c2ad83df092a48642908bef0ed61cb43c382fd096920863018981114e259431e83df092a4864290876b0e5a12d440fc1191001205e40d88170a4e200240dc52b0255205e3018039007a260440083df1f6a0464453481580864b8a407d37705e2491411386612335202613f90ca8fc33d84715819520591f560e681c91fcd1f1677281cb1d611e6683c830521351e0e453834311751d1681393811fbd1c6ea1b85088dff3d8caa7902e8db7377c7ac818f1e85163e0ac8f988ad71c64436446987f2483a1afc8e10c0623c2165c3990b1d0b1601e85d884bf156c91686f1050d078e0f18958843f18f42b541e38a7e248200ac2cb00fa51c4a3981e3043e0b142fe843b10460d7c0a088270c9e124c417846910361b6c419801504be205200ac0150dfd097e2ad825f0cc24f54113859924aa1ddc3ba82e905da0cfc1d288168db7180c420435f904621048d8843b0a5a180cab8881b1066203c3e291d110290b1640f88230a8a209c41788410a5647f40c08545104e20bc2958815285a206c01c83a518ea1f1210fc1e3059601f4a389473043e0b141af871b285a1b6c2a588f68e37152c2a489188db7152c497854b058a1f84293803d0a56180c8fe892703020f7c1d2917286bf0d7c0f1843b0bfa51cca3882cb00fa087c162801502821b6c28e81810da60e941b7936b0dff101c23d46dba8e6) (ReplayFast.packedGroup 6 0x1cb439b431189c200bc0198035006216ac8e7851f070601a43a886f5050a0b5c36f40518716264402884e109e2251c4aa8653062221bc22b898300aa24b41fc8545241e1d6c3dc85a50c024e0c2fb888888af251c01980350c7a17842b892d70ff50c461c587c10622102c40f82e30c11102e172860886231f0427d8311125a251c2788955092613842cc848c86234a8c431924280a326441c58311128e2644205895500aa260c31e805109661d643be851f176e1d4c43682dd2ba6259a028c9830c7a00d4019886f0bc215c43be87530e7625544c8846b0eb2468428f891100a2115a259c033006a01542fa89830c7a36e42b7440b892619342ae8033006a00c402a8983115218f492185990ade1ddc3be87490eea1d4c3cf82ed081612cc1f888ef0a3e12ec3f4835f12ce2fbc4884311925a18ec4aa8311117a251caea87b50e0e22a4186c03300620d0c175864106190c46496838b0c762554261865d0622191433843119152194c33b8341062218042fb88890a8a4e0a188c9830c7e00cc01883108c77130c1c5892d0bd200cc01886770f1a0d0431d864d115220fc2a5868d06231ed438383110726201a261c38b125a16642d28983107e17a401a80330c9a152c34687b7242a15bc31e8946891b179c1fc8545098501562d2924280a7196c4e9405180a2014c02a8a0509d61d8c398848c8ff700d401884e109e212cc24989548c170bb441a438b9316182c4af89710a56582c4c4430785da00bc019803107161c7c38e86f50e0e0a141df83068c17182c4a085230ff5182e30587fa906b1254320953d2a6e0c3a365c033006a18fc2b8460b8c160e4c451460d8d961254396953c8c1720d44a0864111450d8e306860b005e00c40bc81b906c61b2241ac02f006220d40dc86cb0e5a2504436c4952a7920d60bb883490d3193cac846178e5a1c1ca9e8617061d003e007955890cf003c99f4863801e231a430c00f297121760078a9e90b7003c6004857801e4d121f1c00f07c5215600789d6909f003ca94484b801e568a423c00f2965210600794ca89cf003c2734317801e0c5a41ec00f281120de00793429067003c9d1482f801e4b0a415c00f258920a600792c0904f003c9104823801e4a72410c00f2501207e0078bf0902f003c6a5480f801e49d23cac00f0f29200600792388ffb003c91447f7801e48923f8c00f24391fbe0078d5e8057003c015407d801e01f23f2c67f0cfa0612214c7e50852446c22691128853114421447e59ca239342258e488fbb26d44e089bb0e8226523edcb4505b22c323e9c62b0ce91f3e03181dc8f9b25ac4ab89310e82263a3e5c21b0c211efe151826904ce060204bc09708851ef6007863105f20bdc13393448c23184490f95d48eb313c42a7462f8c6618a431786210eb11e5e9858684830f193c0c347938c6e30ca3c3c64f11cd106604a84188f0719fc99347558bda54c2229c63d08a51d062f487408b0b177c2c2436187120d82185c641061501ae21e806a8d6303b4358474f874a203a394c23529391c6624d95b88573035415c407b808601ea378c5252a351ba62fa94c686170bb418546d98c824df2352c00f084e095c93a4603879e523a245c32725e9001e0e7814b01f21304003848a8b9317d421a867d0a5a46c4a87846107b200049fc946708fa04b49a9859d016250d22dac33f066e042ca4d4223801e05fc2e7843b0445164e007957d245d15ae0df8ebc896f38b485e844d217107d6027804b093207d225ad01708de4062257c04f009242fc772846f217503a696c848101d24f5a223d2192822495220cc00f04e253221fdd243176e10c42fa85630ac20004a4683d908fa55e4a0d91fb05ba4f221e2c2c30d510ea60079243176e095c2fa8431251a11ecac280ed0842478c30f86330c4e3bcc27b929509b10d7e9218bb704ae17d4218950f08c203c41ec8001246a49241734349820e276497d42fb85f63a2c2078e8285f7103420b8e84855f0004656844d1b1d0aae07692fb019610c416140078d6a1cbc060800707f50a3607c828c84ef0d249db426f801e18a433894bf04b24c620f2c33526aa0ce20c4c5450a962b4a099c00f2afa54b204cd0d1281a4572037c163069901b60a8813280d709bc063809880d312dc30584ae80bf003c03e84e704ae19ca01ec5a50dc100ee19c8797067500e62ed8462806f3bec15690de805b06840c68e0a802b098415740138c7e4d3a008c6e91e363c742368f18801f017c00a841900260044016800f10fe530443b402d8026106402f860312da530448440118026106402f893b298223ea007c02d0c7e017c20c801304ee49fc03580690072004400780370fe2240c0f288db023215ac7f5895903120f040bc8f3a806f00b431f855b00be1064321801304ee1a141c1960b0a3e49fca6087bd0fba230c24a81791daa0bb438d871d0d161e1a009c013127600b402f860312da18fc035806903ca1fc400a887f083200e401e83df23a204644318f5d24fe0f047f588da8027017c20c960b0a56147c7b48383005a180c00a806b00d201b4037801311061f3443d887d0c7e474408c884708a649fc3a691c110e9004e02f84192c1614ac321802d0c06005401c80370022003c01e80130fde257449c81190c7e0f7c8e88de31f56218493f818911aa0ea47a38feb0cba))) (q (q (ReplayFast.packedGroup 6 0x70c79c43a785920e9a43cc5d308c521de02280411dad21d6122955290e70af412482288f270be43c9487193520284535477b8db6069c3bd486f80525082436cedb204a07247ee4387a73e277c1c389ae90d7065c0cd8dd48db7222c36d4865877e408a42fcfcd204e070c76447458e8a06fc0de8eb6800b0ab4002457d8f8a15f40de81c11d7d001e239800690b7076455d47c590b615f43e2485b9d823f140e7903087d32a140ec89ea8017103c41f400383aa12a4001800b07d121666df8ea1032a3b0a429ce451f06065481d4851aa2218e241fc473107d213627885568fef1fdc8f748498732486a419d593106520fe06a8006907707b4104483981fa105c2b7483782ae056c0ae8f56851f0a3ca2b4835803e0322417c45f279d1cce25f87430e66513a404c10729351f569fd89da8afb06fc3ea41ef8abe15f4aaa802503de4eca3fac4930fe91f763ee89b88567166410f428783fa0a1c159934a8ff74cbc8d586d68feb149c10f47ed8a56575a3f1c63d0c8227b23eccf45204e0684708422d8a7648620f9c1f304591c261ef87088faf04a493981bd03863b423e8d0b708a238a23e4cee121160ab484a47c1832606347e1478da0b641742268e108eb706540c78f5a8ea703b403e47518ea2268cae18a9c8ea31d44501817717e51d460ba817b14811d3e6f58e63060638e239ec73d1d3237ac0cc8e1a8e7b1cf483881af1e9d1cf60ca819d1f851cee32691c68e73012c02683348e6f033423d4735835a069c7b24281850231fc56f42818a86568213dd41d0e6a09ec1408e528e6b202471c472da8be150c2a58a1e8c1b14ec29f8a1c86cb0d9471290a7035a3d6a1b2c36503461832393ce6f1f5206848564725a2b63ea4254916c88a70f7c3b6876b0e721cb4a9581ad08a51c26009872723491bde52d8b0702ee26c2365c65b2b1219c2364d3bb04511ab624b871a8bc3178484f4693a13a41f41818f5a8c973f5c0e18ed287f717b434695d5062219445e243a987520fecadf463b8a26060a1b2c3651f3d185e59b8b390c2e2cc230cc0d1019e0084039822886bb0bb41c2835c8c2f26fc580960b0a562cb458e8a670a1f148c2a1897b02ee143c364460f9f520c0c869460d9eb6069c6f0460b8232510a2fdc0a10232149c6f445bf8bf609b41d2822726ee1d3c92b808f05a916f69d88ba70c8231e22c2c0f3052e27222b8c0e7091d15be0a884eb186a01b2142c499050a2742284c5bf0b7a56a2261c5cf08ba519ca4443e9a9061134392422384da4ddc1d283e9044512ce2a185088717157c32286388013193457c864d00124ddc53a864f15b220e457b82f10c96190c41b8399134e29a4259838b15c512ce32182f117f90e2e2f7864d06c62abca608aea86c70974216955d0bc61bdc30740098c9a2be4325864d0c9e2bdc56c800902e620e4178864326da04cc5348a8915c61a2c575850f0f1a06ec3bb859926b62bc2004c51f2c162be2002c23700121acc05f8003000a1ab21afd27f0ee50b5e32c85a3131a3aa416b928e8623179c953430fa6a603a2184c2472a7d0c1e33d85f30bb90b5e12b8249130d089633085f92a9a40341128285105e10f498942858cc217e4aa6885a8377196c27892ae83731b340dd406981120602028c38b00a201a44a1838b00a201a4142896305ae21ac017803303722434290858512fe191c8e7936d07060c1a0dcd21b07060e643ff88e90a4606e2183c7ff037223a216bc28512c600bc01982d7121a16144bf8309239d0b5e297921b0b560e0c452897f05ae178436588e90eee0d7c92387ff0fae24a2142c52b050a21ac183890d0d0e0c261c18033006a00c445287ff0c82149c30b8736860f179c326852b006a0004a1684352806254c1c182d711d2229441d85490d1a49243db85ab110a1bd4a36897e85af0c1c45242858c9a15740198031114a1904142890d285a254c249940307060e6447482ed0c320c3a142c52b0d0e2294320803300620e0c1cc88e905da0c3c3849215269616ac4bf4069850a0b5ca6086430aba00d4000802f0066582c342851f0a560e0c03488530f92217c2c281b9092a219442888490c821934184884d0cba273c2ec830d8af24c3a034c6430d0a0e0cb05852b0a3e53040178033006a00c493f830d112e1fb4469864105da0c3c38586cd0ea606ec03481d72b950c361c1803300620c343ec860b0fa10c361c1802f006606e4460858511be00f42d282970c1106e6017803102f20d8c30681b885af0a14321802f006600c442c927f2c161a1444988c90a3e14ac1c182ed0fc624dc0bc83632a750a1618894c12c163da428f852b070612ccb05852b0a3e53040198035050a23fc24a82d7120e18f42f0857125ae54f216bd2af00aa192cac888f4850b3da41c1960b0a56147c0198035050a1fb4349873712b61c1c957865d116e0c3444b42858bc63da41c1960b0a3e00bc01980352a56161439a873d248e1bdc90c828505ae2edc29d92c7124a239448b44b3805e00cc01a803111f21f8c49b85e326ea1cf436786f703760f0c1424311a98200bc01a84f1062224cc47c85e32c16147c29587e3126e10b424b93750e6a14ec923850686231384019803500620c4431e85e10ae21df43a9806908af147cb054311a9820c442708033006a00c4483960b1ed2147c1c180690fea) (ReplayFast.packedGroup 6 0x150624a92b92b221dc432686cf149225ec5d04415892a2aec54289a32572190430541e39922256420a8aef295212544af95911796193464e81e305962d7c1f885408e7704647b246138cde182220ac383082a26345f28c6915921cec639441587062584b05851f0c2610545db8c50882b2b7c0c2841503c21d4452081d92061184e4c6849512c6184cac8890f02f61da439184b2921f2edc5ee46138a86184c326890f0ee5258e4c68aeb0c9a56445db8aba8e77179c39d496199220e0c4ac8aef17fe2f9c3b4495f8ca256424aec5a52569256e2e7860691c712544714959976e316a4aacc0f07be314a4a9d3ed0c0d1b669bc8d250e3a1c1c1e086d8929b46ac9c145ad86b619144a693690b59254601095b6929b00f432285d926124c421a9c5a506a6218a161d259058510ce21984648ef701243bd44338866548a15bc2b705821772499d4fd126640740e18f2691e7073476e489985ee0e6a445c5d708c5212e1e188f28f8b222c6f9464b8882212a2bec57d0f8a192c0e28898929725246a18d0d039a33124a4c9471a46071c6604947837e070466c490f82f6243a4a2c7e50dc6060c0c0836f2a5924d649a8d32928325044d14943820e4e1a427c84f067125062a18a408f7b18d43de45b58c6e16d2052c40d01490d5629383548b1f53eca80415382a6163a2bec1730af91e4e1788792831314fc0c4493f87264dfa484c10d121124ee33794748987175c26143078ac20c1a49cc5f525b1014e278805284a30944104471988721c62423c3a5108d029607080a4862f19fc18b4937a026417c0e59182926b36540e08d14926707140e38ebc925f24840c2492d8382071c768492b939e5832494c92922152436a33890c9253544c84945ad8c8a16b433949279f6e419c0ca8e86924b23c4238891a924319fc9a3491f855a38f2486c90723ad23ae559852715a1112e22591991d3211348c6420b853a4784039820a876342941d890ac8f331e6489b460d8c1a287c2a28a34918f4f0497c8325279210c4ab844b78ac615842e985cb1b2511463e884b688971144740844b1d1d1146227845123111f4648687d08223247c08888c71ec606447a648c791d6067c79d4111923e04440d188c6923f247c7ac88eb1f4d247e08890ab031a415a3e0c91f0f8240c40cc8f648f831f040d28f4e923f41c47e1818d2181247648e81910356347a48ecd89032634423d2cd870322347237fc6ff0f4a247470381af1e7524760ce81991ba9246e7558dcd032a3b4243fc19910fd246601081f123b923be48c88ef038207147ea4919a05e3f940e590c0922f381c6f781cb1c5d23ee0ba817717f1237e46f918e910b221447d49158d060e7a489d15d089a39c2488c46d1e09243e24a871a91f723ec95f48df88e63c8a45dc8bb031e06346ee48a5914a3d2446f902a914b229446f818f1bc922964528f5e90d721ac7ec490d889e112c713490b85ee00aa484c08906de0602473c8e7216104460d888eb03324092056c0ad0222241e14a85dc805b00b470f48298c3e18d43198828920733e467b47a58f4a1bfc0c981a91ba521fe0d781b11c1d038e071887e92030e1caf488ffa73e0e5457e400581b2001247dc3bb076a423a47cc6430d1123de15f9212916322cc45890aa913b03c402f48939dbe22740df81bd1d711f5e14d94dc8ef703b402f46ff8ef61bfa2b5c8930fae15ac93948f5aaae0e82479c3c121ed23c67dd8e8d032a41a2477d071037a4072475c1a50356064c7a148e98302043c8d748e79cea06847d648e5a926488a460c14f118122de98388da916722cc45b8e6d031e415a470c19f0366381a459c191035622ca45ed2590a39050e9fd89cd028500b645e802d031e376a46fc18d0342385246dc5d308c123567ca8fca91a72714465c39113e1044631a86330221232613287ee918f065c81748c380ce018c27e48c1862a001243ec04310f922fe03a807109fd224e3eb8fd490d7224c0e281bd20851dee3d28f4d031e37a236dc77b0db621acaba8f3a917b00b479f48bb9c1a06847a048b99af2329466e8ca1031a328a45bc1a90326383a45ac2570ea522ce0d38e18916338b40cd902e915f34f4696819f1a1522ae2ea82a485230a442ee48a988c202ca42fc8ab10be22a46ea81b31ec522ae45581a7034606ac6f448abaa0e06940d48dde915306c49028e2c90bf388c9028f58829b053442f48a7883e1022149c2930bb922960ca8e2891470d0c5da4799a2160ef485a41ed83da083a18ed05d22fa073478942ff8f323d447ab82ff1eb107ce18e81f290fb011c43e485f90be3cac0a78f56914300c4019802f1bad1fc68999011062a43b2088c1110fe1227676581c31f9d22660e38eae912f11fc44ac4810872101a443c473227d038e071888690ff21fc44348939f8e07047fb4891837a0714830488f9ffa07047e4414d82a6053243fc0e710fd1e663cc8301060641ea445cff3089a3fd22c7c8370b1d217e0aa815302963f6a3a9c0490ea5035e06980d7009201f23a2c74510bd037674580db1b95035e06b80dd01c2036c6de40dd9c52035477040d781ba039406b8dc8910715f4441488987a611f20a6c159029a3cba443d3a51db23bd23e6c7cd108922161dc92be91073a7479d81c31e5121fe06c8ee089d303f40e584e890fb010475d487b838e)) (q (ReplayFast.packedGroup 6 0x265caae4a058ee2498c9bc45c58c9e1714aea49dfab360e6a4ecc5f71ed251041cd45c58b8a1eca47cc64311f1275e327853b25c925ce2fa94e1064a25ca39bc81f0aad0f361e6873693a3125c32785252b21272e1d0890122a9080e98782028f870bb432087c2938345948b084bd2005080e101851c927355e40968938937f17e4a6c46918d220c424ddc12b0a62582a4dcc5a5007a094433b448581b612149d545c38f6a1ecc2e1919c867f534c19f49b18a5a26beb05812a932704ac4c8c39b1ed1171624985c491f3245447c401585de0efc00a48bb8dda145a016c2e7077e00b239ac8bb0e69116e05b91d727d6116c0468460931b09b4ae245c58c8217122bfc57f1a79262e6ad8d2c929b253476a498987324e623ecd383293255723adcd4119ea068465b460f8c1e44ba1d9c7d90eb638940c68de087630ecc1d847359eae38840ca90228e4f1c9c39a8e2f034637aa17bc0f105324ce20fbc27105ee07da4c3cf17226e442c80a90ef118303644604985a26e0efc885498385e227724c0d0431ca606547c7497f8b9e1802489c91322d125f62e689738bae11fa4b8c6210c5219ca4b7c67d0b9e10d4a70496da04a072c7ee4945928a42d21d9c3b3225e0ef4882496b897a12ec7f14969865a409a482cedb039a4092427c739109d21e600083d910f121be1a18a928b5300c40178dde860b377c1828e34851353ac14441ef90de07ba2d3c5a90b4e01f2444c5f50b4622222d0c969120a16824b4c5f508fe16842d1889492cf3c5c83081c9202916762d18f74854f569415385b90c0a513490381eb0b3a48c24b2c2f313b9258e32e86750c460cea4b0c15102ae057479743b3876e0ecc87c41fb83f641824a2c945112322447e649598cd6199c31c432d83963f7a084c109065a051a4a2c1bd2029248e0df81bd1d69232633e843b119248ea48fc87b1d59243e78b9015038642d2482c4210901227e33b86750c8a502a44cce23033a4092318cfaf22e1189631286310671222e32e81e49103397c70083151c811e2689590e9062a401a373cc4516b2319c5df87cb18f5061e37381870c3e1a24a5482811b6d1b9e3738186823b12f408e4767a8ca27923a9c643139d09f613e907a830f1a1c0c38b350ecd061e0c38789248220cc7a9875290672934415c39317491ebe1358bde8f13560c3b3cc8915de15243a9d1a721590eee431867087630ec484c426584ca00aa1dcc67d249d061ea548187050245ba0c3cb352952061c64f83b916521d4a1dcc7bd2546443499183bb076a0ee4851909710420b741d74753877643021a9c5af06a5061e5ff8c89174a3244176818702f2293239dcfb3226e0c0c86a4707a0c23ecc0ca8e7a88fb17d423e8bb68bc34f2405a808d08fd16b644593ed2a39164e7d884f5a0be065473c40af815e254a1b6c36d1eca38bc0ca9030882b105448f8dc4882b10540ca8ec9055a40d220acf7d055a3a9a1b6c36d1e9e063c6f5436d8342063470d421d8b960874300417182e2492a0fad01d2a4e41c2066c0cd0b3a48220c5c5f50905017e32d818b0c66316402f4133927a25bc1ef890480bf062c0fa805f0562174c31986350c3e196c1cd81330a39017e0fa818b287213d40c58d610b96174c30f84f70cb614c402f860683eb062c319865b18b213d40c584f703ea0db42c9832b86562cea1b6d4a903ea062c0f091a71a7907d629c818b09ea358427b865b0ba6187c59d805fa836017a0f1c77b0c0d062e27b865b09ea078c0c5867d09321054321952d2c1638fc3bd94cd03ea22641cd91b912420d9c17c836d0f1246b43398b090bfe1d142ee8831088220ca0fac1f5061510560c581e309ee13d420a935f07460b8c16e924106161d4c440939b0fe620c449e889f124602f40ec8bc8882b13d427b81e3074225f4185418b83c613dc32d84f509c2062c383864326be16b4b05877b0a3e14c42f0958b082a1cec5644415ab161cec20a8ade8e7715f49958201840242d2383c1e326be4ab429994a9234e430223ed4c508f9062e0f184f709ea4d7c0c5830b0735062e0258049002e0064418818b0af91aae18583a28c17125494b45e18cfe47b464b836d105516b633f84f7099624aa2a0cf27037e41c21cec2df05c201f2195c39d06170b8c172807c85174a8487c83c12131078e32d84f50706078c145830b2c16190c969952d0d5626341748ac9145a30fc639854b0c9a0c443b387af17ca0e64aee8b1b0b5a1784638430b98ee0a2e0f184990cfa13dc32d84f50a82190c969952d03c21aac1858399124224ac1b385ad24a22d3c14587451fe2182433783c3278d0a2e55d8aad134629cc5428a6505162ba2185c65b03c6150432186ab2a5a0ba44c6838306564944185860b03b2280c5108a4913aa152caf791ab06210c2e1c1854103c6196c321952d05d20cac9288a9d134629ccaf7860b0e3a0f04383830b07d10a2e215828a8d5719f42fa91ad01562512195c65b0c8654b496983ab075a0cac93e85f7073651ec35590e08c17078484983bf0c2642722a0c1e3093219f41cf939b03c22e948d38a4d02323d6c1b393ff0c11078e0f18bb718d226345648a2d18e630fc303817703b219342fb81d316ad078e0f1939b03c22edc2a08adf2b1629045cd81d90e7515065db898d2c16147c270958b082a15045c0850f1441) (ReplayFast.packedGroup 6 0x25d43ad805f096e3d4a03fc0ff084e001c31386330c3e01fc62c84f7113a2cea03fc5610ac6301425b93c11ea6335c6a08cf500fe06346908abb020a070a07fc6270c3e19d469880fe8657189c30f867125e200640b483a3083a5002157d4a90f4a22ba07fc6270c3e19d407f82af00ea018443392ba855f001c9ed40ff800e000431385d30c660abc195851501fe14140828ca509b20ac4a548cf31b6e341425484bd18c50cae1958975055e001c00083d90ba6157c23185390a6204cc158898b07350cae15780070c4e18cc2b08563020a1364195948d25750cae3198627020a136400083d90b96174c2af8c6508f608549e08c85129e318c62483db03b601fc07b8ccf19ae333465e873319a10abe003800107b2189c31986350c3e22e42cb832b0a660ac49e4867101860abc92e807f10b6319220ec5cb1aad0cae003960b0afd0abe65f8cc3031a32ea003c007273622a2003c6bf00020f642e986330ac2158c157851508ce03fc19584f1180a582c25b9211139252d465a8cf31b6e36b46d3813719a60384003432b8a9e0abe2e5860111520cac29586bf0a9a13c425b82b100020f642e98463117225d42b08563180a13e427d855f0aca19bc4bc8d27116a31e467582af1a9a2db2195c6bf115215343ad84f1096e00041ec85d308c622e44ba8537083a262c27c84fb0655262e2e985650ac605fc42048a98c4e187c2ab867502da172c66546bf99ba4e6c4c585550ba618cc4c585150ac2158c66e84f1180a13e427d800107b2189c30f80ef2c16236c4548d37064a484400f889d19a636b46798db71b4e534435f80078822001c682498b99ba13e427d86270b9618cc30f898b19be4b34930889d0c0d070e0e18d0699bf262c2e593cf1aae52824c5c5cb0c02337430f8cdf260a15344c5866f19c933ae03f818919ad339636e8d2699bf33742a6898b0b961f5c30345058a0a34ea66ec6270c3e19d408d85569317262c6ad8d0b032e337a66cc6270c3e507c09086749997533c30349c98ba618cc28e92111a3a32d40ca8cf2923b041c034429985322722377c0f10dde53820cfc91d1a7e34340cf8d2e8d773a7c0d68dbc87c34f4c35d83e0998f17fc2ee4bcb882e2f2a596ce93165a41b2652c00107b2236ca50457fa45e15fa081c67f020521be4378a8a92eb34e46528d2d035a337a19fc33f067103fe4ba80fe998b008400b801f04d2215a660c179154132deaa88682969f2d3c76d4caf81a256c4067487fa07e4b84104802907cd067643f8ddf033a3d0a656c6070c12094e2f985b2841f094c8de820e9947090c11e90cc9943158433e843b27112cc65988aa088fb55e4218812d08f921c64388ab0993b198c19d4b3182f22b922bfd4a90afd1b2e32d84d71662136402786cb04dd24ee49d860899273ecc0d090b491ff105c93788fe923324641154c918a5e543a644c6870d0a15345984c7f9cc6413c0ca8f9c96bf17dc1ce8606832306445af4c7986d60e6a63ac65b09e24d5a638c65b0c863da402f867498b711c42444c5184ce4c6a3f0c3bf22051c067d18e69034242a20c7c18f0fc11bae3758700986b13c494f4c339f0e43dc18190c698033cd40c68fd08483091412090cc97ff19ec07894dd056253820f8c1f12ac52b8e571889897fb3e4472a81af22592fe632a92690f392fce7e181ad1d312fc632d81389183230482644e5889a13925f7c031005e3772458c65111612f9e24c84d709b2197c3d841918322068ca794ba1a24a2e8487d4bdf847a090c11b90c281cf03640738f06966b055459a4bdd9c763dec0d0908697b7135c26c865f08091e6e33f879a846b41d4841823520ed2f4e0d08f32966b053c798496f8ba625ba0acc1591c392cc630d862109b123867368b3520ad23067ea8ed12082230481b48df96622e32459d4d5116606740cc8ddc916738340d78f40916319345e94899916222cc4708898906f20dc46f48a391462e0a019c03100663d4241bc46d08e23c7a0c7c8371bce063c7a548378342063470b415982b237640c78f3c82b306840c68e0882a7054c41b81589793105c5e44bb5976a3f720acd0a102aa05647b04bcb881e104c8c24487882e121c93688fe9793104c8ab4bc58086010475a4bbfa0aa39ac0ca8fa4977b01140208ee8973344a480290ff17323c1a5dacf31034237da13ece2304fa42420c8cf4103223d5a5d0cf031ffe2304872491983d624625ccc8c121cd19561c9865496d744b484d81a51f211a8620b86a096bf41147c8818d21352d3e752818d1d8d04e60938125273604e247fc41709d50e261c488fe967345b425f900a966f41647d481951cdd1bbe07886ef27d52cd60ca8fa696630d0c5de465587122daa10dc65504352cb60ca8fbe843717ac10d44698ca611a2594cb250142308a58ec4bb0982401a583cb2f18da2e7464991d1185d2bf6327853b0bce4b920c9d4e515fa06a40c98e0c95fb2bf48114b0396062c1c0d281931e812c1ea8c8f9a9607408c85181991ead2c065808f9b214606847304b01abfa06940d48ddc95fb067471046898d12188cab949978bc609744cb4ae399de217a54fc36b1f792a262f1855d04ba17ac4cb45e18bea4f2494685e094cf15742f595f68e2713e4273421b84360bac1a18712943f0a6caf941ef8c8a07ba305c1190c15286e21d95c0932f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44b9445b8002116a464c0011191230e00089588ad300042b447af80021eba148c00105210ee600083b89173000491d45ad800216b23a9c0010ea522de00095aa856f000415b48b180022432457c001125d22ae0008920915300044954891800251e2441c0011ce5050e000814285270004149487980025472433c00125d11fde00087f690a3000442847d580021f52147c001051d130e00084c28557000415543c580020f123c1c0010f050ca60008328872f00041cb485b8002531242bc0012a59211e000960c8d53000435448338002215a414c00124911fe600091b88157000405547eb80024fda3f3c0012a491f7e00091e88fa700049a847ad800249023d2c00123d91ba600086e88ecf0004a3346e380021b8a3adc00128ad0c6e000831a8e8300049fd47338002273235fc00127f11aee00093fc8d3b00044e7464b80024faa31cc00127fd18d600093a88c6700048f5462d800243622eec0010bb9189e00086388c3f252468645d5801222c2259c1770965170e2e191cc8ba7291451f8a2713f6125c4af45cb8ba218022dac7110631165e0009349237115fe0118029087e1fba092c125024e009c2bf42b18562165a2bfc07907cd159677d8eeb062a3ada2afd4a10abd158e20e899f0a7626821fdc3fb0622288a2b0c54302ee4cb22afc325016a02dc2be801f00e20502282cadd0a762b9a27bcc470a922ae226dc325263a484c15144c7910612a444944b7956a2af452e91d114f9119e2e895612aad114e48f94f6883b150c2a48a3487b7484c161c00101da0b0a1ecc5432bc9032e8e48127024a33bc038801f09424ef4065857c8777152c958438992da07040e28fca82d725140b5889112d10e1e3278a3c865b1aec76d432b94c2151452e41fb83f60cac4799026865707040e38ec883f707ec85a42b18c961472157c54b0a922872137cc931cf5087600085111241085631187d2841f2b0c56e8a79152a1f2c57c41ff875e23d20f3d5eb13fd078e00089072ab5076e00089cf0cd6258a03fc41100fd070e1078208815b18a4056418b98ea31c20b5c1c1065902be17280ae82d30e241c341218c5216d2082c5210f5903de32984c68187188413740ad8942211a052c5df08a501fe22680e10d3a520a007ca1707be293a003c0fd0add000600380010255001e0038b3b00024c5c94240078aae2ceca67800100f20872000c00f00fe029400380010fe5003e052800f0b96533430340a580fe07fc027804b000e08543f5400189e2000203fd28500fe003c2e586a50c0d0006b05800107b2236c00384b7024101fe313861f0cea003c59d80f30c4e187c0b683ba801f003c0318019024603dc6d580ad001e030c00384da801f03dc313861f015a19cc03f842701861a1400380a51b56003c082816b113a119a082c00107b2236c6708104801f03dc05680c3000e00041ec85d31b5605a4a0d800f19c2187c34289f082d3029430f80c303cd029607b86270c3e02b4339825700fe109c0618685000e00041ec85cb0ba615842b184f109f6207c60281e306162274a0d83db01490416000855f17162e7c5b940c3818601fc45b81048243174c3198515242218346db4105820a001c2824105818601fc07b84f909f6582c00386ab0002157c27b40c380fe017c0618d31283e01fc2e98633096e1474082405f89e2017a061c0ad0c4e187c339807f015a109c06180f700020f642e9960508c6048402f816905620e6c461898b0a6105a600083d90ba658140b4412180fe001c00086270ba6157c2b085630c3e13c427d8c050ef6062c082852b09ee1aaa061c07f0242017c07b82570c6a109c00385d503860ac41cd8381273a030c313862d09fa230c0b2882881870ac412b85d50c6a0e049ce80c30ac2158c60284270fae4cec2968165120633ac4cd41c380020f642e983a3053605a62318538824303dc056807f084e189c2e986330ac2158c30f84f109f630143bd851d03160416003860d1add03de69380ad995201fe944807f0242001c2ab80ad01ee175431a837f0c3e1a14a2a88ab00020f642e984631426560497e40f780020f642e980ad08c601fca2a8557000e157c4f58a13148e329c0fe89bd05620caa056c07f0aae189c30f841d02d2001c3f983ba80ff01fc2ab80ad020a001c3f9850510f2076c26680f7056220cc15741058aae001c00083d9145a1fcc282810519c621e41db81db01ee0aba056c07f0aae001c00083d9145a141408288792c0a0f0c671407f8aae175431a807f06fe3da4ac181c280ff189c30f86711676155c003807f00964a5405685058002157caca8a2c815b00041ec85d32836218a03fcb3b04aa155c00380010b96174c316855f145a291c3f983df142601fc43c80ad273a240c4d144f78ff21f9c1ef87de814b00041ec92fd1b0632ac66480a51b01119e45585d50c6a477c233837f1201119e455800107b2174c231855f25fa352450a89e103fa26ca20ec5cb26190f6e000855f0ece29441ef8a18855f001c0008d8503aa339a0e1c0011a5a36146738d551a1d000e2088002820b00041ec8d6681ff31bc6228c7b18ce1d04568407f800e00046c88ce91aa6344a003c07f01fe001c9af8b3a80ff4a1407f80070cde109c03f816b09fa03fc00386270c6618d430f8c7100be33642cb86ed055d01fe07f800700fe) (ReplayFast.packedGroup 6 0x2bca6d86030e66245444240af84ee530402785b10e6e155c278807101e2181c2fb8e3f0a5202ba027c65d04ee16bc2d885a50b3238fca6080ef05ee0b945db895b1aea013c40f80c300fa20846a28161042a0ce44b18f75123200a446c94f1291e1e4428e84610312147c284c5c308cf03fc22c8b8518ae143c561445980223ee42549192809f0bdc172860704ee169400e804f0a9a523ca6d404f809e006400b801b003a012c17b82e507e603bc13b85a529820a64a24866b0a9e14a48ee858b073e128c34e42f781de0d6cacd862c85cb197413b85af0b6238fc17288170096006c17b84f129161ce401d82f107590bde32e827705ca17fc1ad867511da0a44261854e85cb09dc2ff835b0cd21bbc2a74299809601344b142778c1225fc172846508c20bdc4bf82e508ca5304304845905321b7432e80f10c0217dc2e885590c46119c17394af2b0e09dc1bf83ac88cf18244bf82e508ca03c4171850885331164304897f05ca119407884610c0217dc23382990dc21b44171881f03d219da368c6e507d6008ca43429981e20a622acc6710e2619ca284c81f0a9d119e304897f05ca119423082f780ce007417b86e107d50bde031806500ce0bda22cc60912fe0b9423284610ab213ec27c845900ca007488482f70079116630482e50ab213ec27c830b12fe119423080f1103e093c37083eb00465092172c4590cee0b940b6855685cb182422c850905ca4c0222cc4f909f613c427085290c0217dc30492431c7e530436880f10312116418584e7099a475c4458021003e119ca68865d05e200ea22cc957108a22344988459131d1b4627d8127248613c429494c10a3e170c0c4854d09f213ec30485bf06da498435545c3947e289c52293af10d116fe0c487268a13182430085f70aae23b496d44db8e822c2222cc46b017a0fe49098f25114e3c821a0d29511210bbe1cc921b129d078e02592aa80270e44a3690850025024e5648a2d1716024c63481e103b20e4c2b04093812626c463b409385de2f94049843b0bea1eb460c8b1b01420d045ab82ef17ca19fc0f081d9072a0b644a481e30bba0da471240939716306461f842b06822d5c05e854b0bde0bbc5f2845918ee14243db873f08ea0fc40498c730aba1934a97920b04b62c6c1cc939309b63ee478681970346074a049cc3f06822d5c1778be50cfe11642f9809319aa482c58d839907263c32284c31118e638fc095434198ee28b45648341070607840ec85090ac231a2284c12b2c16190c1778be5105228b41a081e107322b2413692d30a261f9c22080b5124230fa1a0ca2d15922e2c1778be50da62eec0f083430726076484d8f69069d0bbe5c5835918ee264c177959b16ad0bbe63b838505da17bcaf792630f7604ac56486d718c624f43218e3f1ed2196c0c58c7300be0d0432682ef0ce21d545dd85af187e4a8c410442f8cb6215a16bc5090b8507be5b88c2b03de2ebc1758651185a30941a182d717b249fc58683911c7e582c60a8c290a56283c2ae86d118450b5e61689cf181a17b41c28a5c83df273c60685ed185a07bc5ec8c2b0c8627341c288f905ae272a0f7cc2b139e30b4612927f0ea6197458685bf168a1f6c12e8d29161a30b41c889cf181a17b433d8c23085e097c6138579261e07ba2dfcb0d181a17b447e83a526ee528455485bf024202b42a58c29284e308c188855d085e435473d82790f6d273e5b88a0f1552273c537826d0fce30542878c2294df30ac61689cf2bbe26424e7cb45139e2f6461685ef16e20e146158a5dac1638fc4e5c9cb1851273e61689cf161a099c1dc894e939f2dc492185990df230ac02a8c26861b19742ec830d071527366168b451ed238fcb058383185217ac4e5c64d184a14ac61191c71551024e98e809301a11096982852f0c0e191caf994db0c1217cca478425004616cc03991d6939319ec982921b0a5e181c32383972be5212e28f92ce865724045d0426990964f120d9c32b0a92152c58741938782064a0d5c1b3035653d2132c26904c91de63bc89c91d5a06fc7a749c9838e070474e49c182d64c0c0fd49b987e60b424d2c42712fe323a4c5c60929160a2a4bcd42b090217e460249758a762a02457d4f11305225e2fa8896866f188c19b488b875a272a057c35b0cba18241f986df0b6219a433788631122222c1d682f10d3a195c301837f015e0e8a10ec21d11091236249848c89ef195c4574189831213da4b9ca87023226920c4c1890a76150c55b496d856e181a26ec80109ba00aa4b5d18122ea12a47d94093812617724b4c96902f6150c4b5934d0ee2498c3b483831ed20e144f7496b8a8605ec50681e7085a4ccc3b4496993fa27fc2a192190d2a1ee41888969140d1b66176838d02321b624b4ce3f0ee521fe175933c840f169401e89b9255e19dc103865d27ba21fa1aac5e3150e29bc2ad83550bde09748e14959a446501c2bd494f873252041339397053e1e5c039824f25cd252671194dd2121251e0bb8cc0928b05dc0bc8a988977063c25d836c925f270458e8b38897712f425d8c0112d524aea8a857e8c3f187c4a38d4289ef062427b49218196152c1b6491f8a86243629f8ac2920f0eac830490382ee05e4551400180023312377c0010ddd23d60008cc682070004081447d800211f2479c0012ad51e6e000879a91b7)) (q (ReplayFast.packedGroup 6 0x268c57491d1155a512c8d08adf058a2aea168caef02560d644c84291820e4ca213bca1113fa05ec4cc420fa8de017c8e2416382c651fa0f1c4bd1071074e32d86750d1e1e9a0e8c549172106ee07c833d06061ae2061c0c31e02451423791408187030c77e846d1dfd030e238888680a712d475f403d807a16942ec8645006e0d6c957895d22760c3493e801d103e102c984400989e200242ab4011875e55841684009801213c433b86a30c12002627880370b4616bc004801100a64ed406187b1080a1d640b98107004614ac2ab959d0302075c0b09329299e0b4c037cc371566304c5a3864d03a500460048037002230c4004803700222aac60b81bb0b5e0fbc0f185a309e20d6c3218c750aae34c43ca91e5176e03ac1078679181e134c2a584588023002401b81bb0b5e0fbc0f185a309e20d6c148864318ea155c698879523ca2edc075820f0cf2127426994a70022159c60540118022282c552850f16d9004629f845880130d6c2d885af03c60bdc321960b18ea13c42ab820f093a168c3ca8bb70cf2529c0948637092201bc30385f707e605b49b381d70a3e09dc008803703760fbc216831f129e0e040b9850d0ee21b540e880092b2212dc4cd41d18a86074218fc1850f1a0c7c3269591065605dc4b4432b93362ad454b953314e10c7e3b9817902f6269a17bc277052300dc29b875885070c4463d4277806e06ec2d783ef0b62168c2cc84f106b6014c9da84990f6205cc08380c3080a008c01494930302147c29585572392075c0b094b52b5a4ca410688a9299e0b4c178866b07e616749db94f1054609dc14182910c2e49543be86cd05ee16dc4ca89b50d16074a17bc79d036a0464582429185220bdc2a5842b13560284182835485ef0a4451380a1060a2e12148c39511950a0e568854b188909de13d861716461c941ef83b52279030e9da81e3109a166c0b080eb10c5004627880370022190c9004011806e06ec2d783ef03c616c42d1865b09e20d6c33a820f093a126c426881727ce030c0758bb70c0e19e4202806f0bee0c8c13b872d002230f42a58ac6802300445bf89552b6500462a5801107be2b8213bc96b187a2b1cae38b54841f196c278862709b2058c18f884683ff147cb0581e5806e48420f1c4f103c5013eacd85b6806f09dc0f286650aae0d6c01c827703ca18a432d86650416199c315804f0b4a38fc02894c101de0a0c431814902ce00dc0ff420b886217d45db8767052250920ffd38f01de1afc0c4854f08ba082ca5781fe84170624acd82c303b70ebc4c24037a71e1afc2cc84352986166c294851d2412523c8a394af00524f8413a959b0586528c1d793230416083c0ed8037167d0a0e01c80ef0f9d07960f285570506079402782770b5e16c471f835b075201ba141c1e50072013c13b835b05ee14a422e86bf2922155c0c480ef05060614a57926110520b0c43183af02da2612141c04f03ca0bdc294835b0aae4e3c01c80ef0d7e1174a48818904ee38fca6091d902da08541a981ff8c5a542498d81ff05060ebc990896706550d4e1ad86bf2b360b0c14183af12ce261a17bc1e50a9d0b0e2ff8290806f2d8c01b8c3283b721f43f88565058602f40ed9107006f0efc01b42c381b62d648838bdf0e0650fc20b917883cb00e413b85a506b613ec33781e5086a530c294860306a6506428d863901e2242444241e5807209dc2d885af09f619a427881e5292a22745db818913150796a60827709e2166471f8c970f99076e5a48c410de62dea01cc04f04ee16bc2d885a51c7e53041ad95f30a3e14a40ed81e50aae0b0c1d4806f05ee00e42e142f782ce4f9ca678027291e254a037c67900de058409f92f30f4d00e61d7835b075216bc2d885a5031200e4a4792230e0d00e69c7835b0752062471f8409075e111401c895301e61e5417382150e0e06141bc82971f6640548c091750e760f848bd42c384ee16940ed8557003a018ca4794cf12a507962fb860705c2076c13b855703ca1b2c0f1816110c5079613b85a52be6566c8d081db0aae17dc30385290a3e013c2d78e3f298211141ad84090ba6062416194cf271e05243ce83a322da24bc73791671e1a035447f41db84ee1694af985290a3e013c71f94c109e21994334854d273624e42e985bf031203fe27b836c815f27ec51f8a270f962952027c0af009e197413b85af0b6216942cc8e3f29820d6c0ed87370aae01c427084f10cd219bc9cd847d2be622442948b5f031203fc0f282f7147e289c2468a5485ef0db4995872683b702bc027865d04ee16bc2d885a50b3238fca60835b05ee147c294854d075235140ed807d1042030c0b08963042a13642048189072e00ec98f8029291e14221cbc60712a617dca4780291ee9076e32e835b05ee15346a283a90a52013c13b85a50b3238fca6080f30c0e0fcc4a985f72412523c30187ab09aa009c0149223054206244ed859d0746076c13d8901166e1f7217bc04f04ee16bc2d28432815f02bc14cc06300c20772057cc9700c6013400e804b009e197413b85a505ee0a6419d95f3291e13c433482f10a52049c2d680af03120db217bcc9904ed02bea60880c809f013c2ab80af192e007413b85a50b3238fca6084f12212530c3e642e5a9b604441cb8606815f09dc02785b10e6e155c33484f101e2181c32e85a52916) (ReplayFast.packedGroup 6 0xd54422401786a6018c0308019002e0074024804b00ce006c0ee8181005a00e401f852f2b7602cc1f3804d1032231446684c7031d01361a9806100c607741aa882d104a20740bc849529c654cc3b8881324c610cc8db8810807f006400d80170302124201cc0190036005c0c0806100c6077433d8353003a019c2d595bb07d61bfc1728d36805b0d4c00c801b002e0604030806303ba00b44d7848d2b7625bc37f402d8a5604ac00b80610a5a006400d818100c6077400e806707ce14ac024804b0bb2040c09988928037018c030806500ce00b401c9261003634dc99c852d07321a2200dc3530072498401680630032048c03081dd0cf6006c00e806500ce493410483fb1f7a144c288852d07ce0d94ab7836f06e2182418385b3118609a201cc02d00c600641a9812300c2077400b898923ae0eca016c06300320d4c091806103ba19ec0268017003601240258065005a3da493f836b06ce0da48eb820902b2228424d9561069a17740c5814d0e6a08e40c886432c1619ec1a98063007e006400b801d00ca019c01c852b0946110c313846b2486199406b88a5031e105c6be449bac16006400e87530922002429584a28923018403181dd0092012c0c8c57d020500b6031801902460134024804b00ca0d5c0c8926b05e20cec30d802d06d61a12016c06106a6018c0ee806509221cd49cb802c8923018c030806500ce4ce4628845d87320dfa0c8c06500c60d5c00c8353024601840ee867b0092012cab084910afa21bc39a8191160634dc22e88b0892319ec1a98061002e49841ba836b0fbe1774059851315c512362958cb688fb25c428a446fa0360724792443384c60b742fb92b6856f0adc1d743fb80c201944c683fb05cd109e3db825d14cd102e2fb89b887f7013402485f705a90f8625f8f24872f3bb423790f286bb0cac88b435380c601840ee8353100a3da4406435386a6006400b91db0f8e0d56024804b0af90d4e3e3880d0092012c14c874506a6582c4024353a4c2203429587f2869746b40bf817d087619f42fa85dd04e21372086c10d1216060219ec83719350a16a7c888f038a06f482741658cbe17e491b935d2a9a0934213816509e601f4240847b01da256a0b2c2852bb605949ae925b0a010a169ae82850b461402142c4cb0c420a14943934125aa327a195cef708de447218fc34301490c3624a87c285ef071c75242d7abd20b5a174c5ef0dad0b6633e800111910b5e32a8a08814b2a2c4f78b8d05ae2e7424a8523014a1c8434a84b2814b0b5c5ce8bab014a1a1c1c18a8b0d321da45b442d7951602945d582d70d324f845c689ef05b22e9ca258b7707da0f7c293918c814b2eac40d869916d22a2c4f7817505b22e9c5d58b9d025614bc5c68b771d66029417442d99756191c16c8b77260a04aa16cc69916d22a2c4f781751756473c1c182d9173a2e3475982e98ee2498c3b442d9975616ac2958ba285af15242a58b9723622e0a169c43b0b3617d4143c85b176d097e0e58ffe84b741140e58ff884b317cc4e4421ba392219c26c40ad811e163a009c013140627ac176957b04b2268c51b812b11f2147c056809304360bb41ae95ef04b627543f385c51441086e4f58259002628dc50182ed0256024c32084930e3a545c16b40ad940629043a8853d0d59004e4f58259134628dc12f812b0026152413680ad13ee0c6438887b51c7e1f9c1fd401393aa04ac93f89bd05b2097405689f713d60bac1a1821b0026292452386590b3e4ad2056c25f0256190c9698a1324fe26f43f980ad13aa27ac12e82d901260e4414382d285af38fc524425f84b228dc52084970cf6193c12f8a130256115cac883a91441097e12c8a371346290429e81e10402193c24b8445085a253c4de82d7074a27ac4ea83910bde097416c938304be1ecc523922b109616aa16bc12b13ee27ac12c8a37092e268c29e83190e1e48ac425960a84b30b5c095864304b210bc17492d31426196c04987f926da27dc4de94e913d60d0c4ae8709148d0b5e095864304b24b4c0498f69140610bc1748a130cb60e0c02f86710b320e6c16b95ef2b36275216bc71f242a49549578a4684b304ac0498a411282115c12c875121660bda12cc12b0cb6190c7b4805f0ce216640498a4108ae25049b689bd13d60b5c4fb82590efe4d6c1694259812629044a0812b08ae3da44f582d713ee190c9b689bd0cb6017c3388599092a078434b830d04b2275437c82d385a6291a12cc103025625047b486430cb6017c33a867104b20784136831e85af190424a865105d60b5a18fc67b04024cac3c784d70eb615f2186c9411482040c510895f26c608044fb83a513a90bde3a88a0326f227aa168d00b037a42b20d3c57d23921de20d1d03120b2068c0d38f4f1c36472435f857c858b136c268870c815b02b43a94103820604ac57789a310623da4b058e3f24fe0e0c28f8aeb153a2a142ae864d01261b640b98751058a0ac456a42c5892617143e18abb2bda29ca158c6430cb6062c02f849909aa1ec415893dc820704ac57782d1153a040c1628a7282072a144d18093023238fc57586430cfe299412e82d904362a3c32e927d02060b4c574821103fa47447b58f77155a1ba4a25958a85a719747b485a5255e15e4964805f069613f2162ce3f15d61934b0585f71a56024c542851f14ca))) (q (q (ReplayFast.packedGroup 6 0x7740b781e31659015e37f80eb00ae0772040c4a9089a088a02bc1490dfe05847ea8f4d1c32020407c812f026a1b1c3b2816f165a05b445981ad11c2015c05f80d4825f1bfc0b78b2d02c215fc7ea40bf80ee090c11c823f048a410481b903320e6513405f405780ae13aa06ac1490dfe05847ea8f4d1c32020407c816f165a00bc40a841720d102fe14b93092a121a0c3d140818226026c0ca823b0101029e0758d72810304bc089809b0dfe065448d84870102159c7ea859302960654089809b01020c4c48d80d5008204bc35986c10f42029c2bf8b2c814f044c04d86ff032a00c447891e501e653bc7c6866f0b16554c8394081832a026c08988b30dfe121c0538d731faa246c04080d5025e0c4c0ee816f165a0a3435980bf05520eba146c195062a40dc06a8041025e0c4c04d811300621b042c387a1051a13d2053c09b022622cc0aa86ff090e246c04080d5008204bc1898195006203cc7c688f10b16164481b88c1055a4e3c15c84b90d66029c34f8b2d081a133c49345918226026c0ca83130b1623c40aa891b01aa010409780310b3e1acc357869f10ea164434d840d20e63f545968927099e479a2cfc09b1236164ea3e892520e116460aa80d5008204bc18981950136044c01886c10d3e21d43d0840d09eb16448394487813613d2097c09b0226121c48d80d5025d121e089809b032a08ee37f80eb0626527c0ee91e502c222cc7ea8315206e164c16486c8825f0c4c0ca8113013606b447086ff123604bc596873d039e24947ea85930ace4e3c26788b300be1204451412f8226026c0ca83131236020402086ff025e164c05384871fa9029e089809b0dfe4a6c0ab8195006205842b3813f299e22cc01388f11f1a090c30a823b0d4241cc93d84a923960f9c9e88445014e40ca097c4b9062604bc9c78fd48b23249c25c91e68b171bfc121823d11661e04819457f897a41c2243c1cf20e1078e0e581e282b74aa4096868f279616444df40e582b6039424343298cda0ca41624579a79a0de22b3c78f00e6479211dc1570062105c11d4565820e122a2acc557002514f62a692988a3745547ff81cf1e051186230851b038a071c6fc86bf1d6d146e48786bf1cf5118685a8fdf1c4a073c35f8edc88b70af42644437a26e073c77d43eb829600c4021840f27290e1e1c381cd03963ada1c3cec9039e3f32078cbf52295004e0098a4c81631f5c0588437004603c414d931b11ea118481f83ea86b30a6c98d95030bee116a130ca01147e098451e8a372c16530402a92430a5607bc5148a390b3228d42b1844684c30d6450e89e704c216dc4ec8a3c84c317c423582610c1a28dc295960b14790986130838528b6253438f864d070e1bf46e38a3a8947181c2f98609006e511c2138455a536155a213c037195906de0db812b036e0bbc2868223084e019c59084a308aa0764567445588aa05dc567450d8a5e272421285f70a161552251c1b714610d8e2f783630fb1109e64581b7836e024c004938a836f582c28f8f69070649fc71f864300ce024c01b80090446128c0db89b7145e14342db85e3084d128e1c184a30a3627941a58a290a1a27d42da87b48a37088c0dbc1b709fb13f49678497158906de3b886950d9e1ee418881b68947197425141b7963e2b3405081d902ee06da286c311145d142ea8494ce8a1302f477b450197e645ba0e8c50103a22a0a280c54312e913f60bb870489cf18d4303413382fe04ca1c6c38d25d913760cb90ac89b706c42c744d3875a4d82268c61b2961132e052945b140d12de1c98db0895b18f4a9a84ac896b4d34285842d044512ce8f983090549115e05e85eb0b0211d42cc85c7266e1822111cc21183e088c5a184b3183a17ac5b78457096a07ba22bca0d154e1fec36b8bd70f6e49fc37a86fd16164d8ca368c0b00aa306a111c4b3183a12dc60a8c210446019c2f38a0d154e05dc3c38457183d088e5b784b7182a12cc60e85e7141a2a9c3fd854917ae0c4441487b504461c4418c8bac898f1b4cab283a2896f307c25ac009012512ce71f8c1e80cf019c5f18c6d012638fc0048c6b145631842f38ac70ff62e22033c4b3145631b40338b5518de0e6471f8b1918d619340498009006e4e2c3ec8c1680cf2b1c25a8bb926ee501c637882900ce1d4c63644b58ca22e2463680931c7e00246358c612716179c18c88ad0d1912ce6378f6918d912be24c849b92b614720b2c40102c90d2e4d58103093614ac4d0899d0a5e0d2c4cc44a389ee4dda24dd60b13510d2e4d48e3f0012269c57e899e861f0c3c8df4017802e0d2a086c01702190b6600b82d88563005c1584265802e0992248c01709b9123600b8b5e8867005c4954419802e15fa1fdc0170b4d061e00b8186873b005c1ce430b802e0c2a1f1c0170d550dc600b87f686ab005c3de4353802e10621a6c01729290b9600b86a48533005c4314191802e21820c7c01710b9062e00b883282b3005c1f1414d802e2152099c0171081048e00b84e681af005c9b3407d802e20f2033c017104d019600b882280c7005c40f4061802e205a026c017101d012e00b87948093005c400403f802e1ff201cc0170fdd00ae00b802a805b005c03e401d8dfe2a7c42f401b9c0a07246e74019838a3b7200bc299002e012400c884524c2166c498854b06a607642574019802e) (ReplayFast.packedGroup 6 0x5374094839b06d60802094c64f0c8613841cd81b709264e6c1b6815d0d1a1ed493284c5025223dc19b415d8702064c315877a81ff0c2ca6e835b0cca17fc45a812701fe05740c9839b06ce0da431c92bd11e9064e0fd834a82bb02ac43c879b11560f54221412f9c7e13e427d8009112e22d4921412389f213ec01b80090a6e0574185812f25660e742cd843b116a03b4264812312e214720aec0370a6e00242a684f90c1219a4a4586650b460a2c00492b30fd2101c20c821d086504be27d80370a3e13e42708009025e28cc51f89c51432193c249815d073a16dc59e85ef2706084c3db87b521121bf49328a55190e11a405c8897144d057636f860905662942097c4fb006e14dc9cd854d09f21384004812f29ba157c36f860915ba2bd45598ad10b321fd2097c72706da1444097814f87c61822097c6690cca22ac1d04061829e04bc56981890502158c2f081d9072a320c648806103de2ca45e080670a4e074449f811903721c2a0a7cad3031217d414086070c02158c641806105de27245ff83ab11a22fb40c281ef02ea1e32030cad3031232045db85f50c02095c33d8e3f1ed2190c32e8d5d09ee0d0444b80610c6a05aa097c12f0a861524592412f94c614ec53041258012004a059c9f10166278c2f680b113d2004c05294c1001227844f289d713cd02ce00980b3016227a42fa89f10a5e18044f289e10b3204944f3853b088e27b402a80a4824b002405240b393e2582c05240b193e20294b05852b00250236291860a80eb16acaf98687109216ac33d842500af272496586e501610016019822328961a1c0db839b0066088cb05812b0d0e16ac002949f2536287c2134005836e019c4a281852c16023402b80051a622192002c1b700ce25140c2867b0dfe1afc76083bf2046409c1a7832106460c4c80f8fc516ba15f40024057ac16019c02b81b7128a1a1c1c185ab0b7a01d2046d60b00ce015c0db89450d0e0e0c2d585bd00ea00cc1118067036e25140c286870b56287c8104075834a07641e08a7f15320bb4a29838c80af06dc0338945030a1a1cb05867b00ae01d41e083c3209a41046988cdb06b21bfa02bc1b7030a019c4a286872c16542c6a2904d1e9a029418183bf20660a5c82040338b5619ec22280570d0e582c1cc812f02ba1afc14d829d00660494ad680ef2536542c11081dd01660fbc0b0808d196e019c29289451da2410481990631e9a41348368fd501b2104c0a74125ac1604562aa812a80eb06140338945205d00ce02b868702ba0a7414d867b0d7e04bc03a960b04ea11142d5852703263d8c77190970066420408a81190082036411e81a92172108c09241a987be0f7410241938a4e015c343815d053604bcb0584450b564a6ca85822107de12ac1df911e82bb01d402b8687073211142d5815d2a2a0fb40c981e108a1064e0c98075088a015c2d58687073215fc0ae419380ae1a0c3108687073205740c28951293e4a6c985854f0a2a0134aa5415d8b56015cb05812f03261bfca8588b3088a4a6c1f7949f0d0e0e64108815d0352472a0aec5ab00ae582c3438399025e1bfca4f929b2a1622cc0c9821102ba06a629295d700cd05762d580572c161a1c1cc812f0dfe527c94d950b1166064c108840103522cb40ae8413014a2ea45f483450ec605d438a8e18842311141f7852724f2472c0d48b2d09523d340ba8c02835311141f786ff009a0efc21441938dfe111494d83ef15e649e4567412fac1635149cd81258aa604aa03ad60b0256075c2aa4057888a015c03a83c31ea901d602b81d7024a111403a85ab07822c04952819303520844211812e8423084430b838f14b1084605085fb1cfe0f7c54341a994be29fcb038aca8327149c0d281a914be29fc56581fd1bad0496677805703ae34c40c9407583b2015e02b8527088a16ac09280750126582c129855308461f4203ac0a10a4a149c03395d70d0e31e41cd836f088a4e44b0585270b56542c34180750c3635cc19c88df1cad049602b85272c162c8202bc0570b560784b05807501ab07740b7854e80af084406a8057013633bc00e40578422026c22286ff024a0844050809b00ae1bfc8e4856b0b56159c30b40d58422028404d858700ae1bfc06a91c90ad6296a2c3c5ab0422026c222857faa2a0fb422840d58b5608440508617088a40bc0ba80d527c20fb42b3d59914bd08462d584452c16094c716949f0b56582c03a8d451bd2084471b81dd02da398418180a480eb01d403980f31959094ea6e80b72b2e182403a807304a513d6a05860889d7033c2fa8632890f127c1eb42d386da004a0ddc67d05a5053e0a781ba89070574275440d8fca22da200c057123504ce01f8132849b4d7491b824d0802059426b832f0bf2120c16482290cbe4a0c03893ba8793057430a41438cfe050a155c08f05550cde2be834a85cb0854311862b05ca19ca15cc2e50a9d09161229154851b186c19b419d833a238212fcb31128e05d45fb4245a2a2453c7cf914d2296055c07883c919f504d68aa825f20a102fe68f867b017d015e02b81350d7e231c05fc67f0cfa23ec05f413580ae347c35f405780ae552409a423b857a484a09ac05723924e6c477812f8aa6040a06ac6f702f205d453140bf92062b9a02bc73d0dfe03ac02b80a701aa02fc47840d59e6e065470140bf8dfe)) (q (ReplayFast.packedGroup 6 0x844a67814f033a064c8a985370cba227c33b81e1293e4a6c00485a30b3604dc204896303e2048c3ce892f03de08845878b1703661162110c0a11caa0efc723419383c20844a6781dd2536527c06b814f01d60794278946111ca064c4bc81f100ca0fcc151879d256645ba0f8c8af0431064e32e81930cd218220cec03703c1053e32e929b293e035c0f08211299e06740a791530cea19142518536829f078439e814f0a9d067632e8221033a47f4178814d074619f420c85190a2e110431084a10faa00ac0f8833a8443454ca5f849a8423533c0f0949f04220d5a0cec39f0caa067210ec05f0cda13da10cc185073e14ac47c42179c8e06bc7c2421192760032102c185296a023c47441ff865e271a0f9c3431f39046e133811b06fe0be417893e903e607fcab0837083ff046c0ff9397029a14da0ffd26901de07740b781e58a9e078208dc67f04ce49a4ad681f303c203bc0ee816f1092046c9d3929b293e35cc1b986bf011207fc102833b193a258c314866103ca4b3401386bb090206242a78609105e16642338a56840b1b4c33f82050be62462102c64b0a9d07fe0f981f9ab360eba0f9d26927324c8c04495ad0c6e0be40f2c183259a07820e8cdc11d4606b477c41b9a25e3fe40e78ef8835724cc0d5858e823b03e408e41a9a9ee21ec74d81c508a50696ac5836c8347187c0d181a7031a13720c9c1850cae1cca0b4c3d90a090576a3586748247566c25940bb877e021e21b8ffa80a307bc2a4853b155500362ab8009001a014407980eb0b4101462fa816d05321802006c55702da07742ab854f01e603ac0438123001a0d2c00480370c121b7c2d193d9081601442cc8d310c9a02eca058459158a2b4411189d10a56019a05dc03714e22a9455e93830f6e485492a8ab480a3062429592b2801b048c2ab80f301d6021c304866b00120d6c33383410b4601449ec80d31a6200342a5887d0b32464c0298fb902a202ec0ae832b07d608dc1cb415da22e46448788237082e529205dc5e917c21e143da86d6801b153c004800d031215242958c4e801b048c326855701e603ac2a7808708161824335800906b6199c1a085a300a2166436f83f301de034c01b800d03de28745a58c4b0fb24e0c2ef8b0f0f6e0a8490a81f90ada18fc5be400d8bce19340328037001200342db8b410d1a2d4c3d9852b2456064c5a6400d8c9a0ba43db925f0b06160410b821907ea0fdc0ae82ad017600347fb415d87c23afa091c55701e603ac043840b0c1219ac004835b0cce0d042d1805127b21b7c069807302da34c401b812302ba2d446088a23189a0ba42a4864f0f661f648d48b1306c20d7c62e415d90fa152c8c980531f7203e40a8815d075e0c6ca2c8459179649c4a1984bf222e08dc878415d8a9640a2091c34b14ea2b6455f8af1155e15142f6855b085640a44cb83ad15f249fc53440878aae153c07986090cd600241ad86670b464f64077807302da34c401b81f310a250f41ad86090b4607cc46186670dbe0fcc190920724a20a8404385112369021e1c0839b02d20912032c0650b4618240329089010e092c0ae855701e606e2043c51f2c16021c03281a900ce0024633864f2112084c2f985a312e219dc8d784fb09f206946228123073a15145918b3d16b106a628f960b006e140c90840658a3e582c03281a903c9019628f960b010e31ec0048c67188a1514032859917c21e143da828280cb147cb058009010e319c2a28037044610ac0328c7b0ca61574304867709f613e41ce830b16b22c8c9c185e324161eda032c1ff0a3e582c043800918ce31ec3298037035231142a285e707f201945c78a3311d61fec5f58283098e1edc5ac86fd0e7e497c22b41b98a3e018c2a74065810e147cb0581a9188a31ec2f3800918ce0fe401b82230856151437395d50c221edc109873f08ea02e420582e104aa479403241a9801217d43f4854f2926269420341a5aba211f2097d213099254e2043c087025e057627d94cf0a3e1552097c12f0a3e582c01b80092be2069404385490c260a2a097c0370a3e582c0d280092be20574043842309f213eca4f81dd273618241f9834d01d6522c2d0812f05462de4a0681a90f3a4acc30741a98a3e1524225827b136504be01b851f2c16069400495f10a9204ba0d2c8eb0695057601b85d90a3e582c0ae94932421057689d854e825f01bc07f84fb0aaa0884a6780ff2c1600dc30486df2816112c50c406f89f601bca67812880df01bc097814f81fe13ec00486090aaa256c14c851901d616840c4412f80de002430486690cca13dc07f88e50c12168c004948d2c161fa4959412981fe1552037c0ff2c1613e427d814f01fe13ec03794cf0aa901be27d829906b6199400486690b4a00dca0585a3025e04a407f960b09f2256c28a85550a3218dc0eb95ad01d605cc444844b00dd04be27c84fb091904a609480ff11b904a607f84f909f6002418586090cd2199427b81270f82088439e41238616181207fc4f909f600dc004851f0a9a048c2958e3f091a04a40c480ff025e262c18594dd03de05745698b2903b238ba0aec15d0f6648ac0c9d21909f905760ae836306222c9a0aec31116b504be51a8a291476238c50e4129825e2eda07fc54d0012262c09184fb09f214ac7b486430a9a00dc004830b025e03fc2e586010bca) (ReplayFast.packedGroup 6 0x50b433e8461013630e452b826f11ce11340ac8fdf215e073c1f38edd004610cc246801701a105660e28bd2829f3fec84e81c5226d050e14894450aad04c63318856825b072c0e68ebc824f3c040e48ffc82470c841d3411f881a0dd4055c0ab0c76177207ec1c51bd903ee6a280ca80d715a4035803881d3076408140ddac16190c32e80ff001a19d2066ca91179e0024032803717862ec42a480cd178e125c96786950f7238fc1888bcc819b2f3c6948bd0811b09cc015407593be1a12019cafb014a0e4c08185030066147c2978acf156212543208119085a03344a78a6b10e21bc40b980db0aae1384046853b17f601d456d40db80de4e44003407582321904270816509622bdc2ea874d0aba2a243ba8a7705d64ddc5494033814a040c2818acf0a460464019818504be3d349cd8d450aa100ce0198075020500ce0198ab0819b140c12f8aa1140a3aca060c16d04210216a16843b0cfa14a4a0992cd237e03a423294930112043c1f286bb02b247d413592f880db003433b405b82da05846fa805b076a37da02dc161000e37b402d94f11bf1016e0b080071bda078402d806d07320864052406d98f237e202dc05b02da05846fa81671ba2001c6f6807100ee0c041818df71be20a5c17384e318f2509c41d85f705aa52d43f3940680b705840938df280b30aec3b782b527860a92003c007028605840b3816f0696016402d8de71bca078c6f5405b82e6065c5df8e6903c639ba02ccdd1032e37da003c14302c2059c0b7814900f203ec0a780071ba238046ff8e05082e01646dd808501b611c406084850d6611143958757024613b202cc15b1bf1001e0b7816d02c203ec0a7814302ce05240038cb31bce3a54018805909721304742805b078a11dc1ed405b9d16397c0218dcb01ba016c23886b3280a21d4189888123ce3a5a02cc7a10d861ad402c805b9d16372c06e847128c501660ad8e76800f05b40038e5d03c6398a003c0fd02de05b40b080fb029e050c0b3814900b23a3c6f58417000e12e425f8e8900b613b43ae875f0d7a1adc098811f1cf60c543a785850576390a02dc4a91d0204b44d6935280b303f40b7816d02860d2c0b3814900f212f403686c50d8e1c5c3b281b31bca0334241805900b6106c17d81191d224d4c1e583470ae6057418f41b3828603f425e806d0d8e1d9420b8482829f37cc7278e4d03c6394a093c16d02c20efc6fa40fb829e050c0b0816d02ce05bc03c83bf1bba397c6fa80fb082e398c25e84e900da1b0c398872f0ae21114093414f82da0efc72e414382c2053c0b0816d036637d46dd8df902b6050a0e1c417294a151c6be41b3839606ca0add1ff02b506ce0b68e631b9e39ec65c815b077e394a0adc2bf0d51053e0e481cd1c09050e1df8df2824712a46fd948507ce048c6fe41279bba12a472c948507ce396c091c3c70e85001e0038e04819b397473e84130905030e238846d1e2102ee9958185249a2562037c123024e01bc0ee80eb2536527c06b81e10422533c4ad860907e62edc18385b30c0e12342d591cf0bca454c297852b029e056c06180bb265631fc2a18c548177191c1f981b3249a52ec4ac857b2842214c1c083cf019a18ac26a8143017506ce0c28efb226e073482340c38c8e030c90484052ade00a491181c307320eb418e8efb08e244da0adc6471582030c90484052ade00a491183090386214c1cc83ad082a29da0a7c52b0a3e256c1f98307176e053c5678ac115ca4b1c29f8695130a1ee41d685d50d19053e2958bb7029e152c4c2932b077e26020a7c0a518aa143c6214123824e01bc0ee929b293e035c10894cf15f6048c0a78bb7091a02f65b080bd18bd053e075814f077e36fa0a7c0eb02b6053c1df8ef082b7056c5fc8ea482b706b41df8eee829f03aca7883bf10b1048e07581231d4607446e08195073e3b141b58efa82472bec0918e63039a383472b94f117f23952091c95b15f6034c0919419029e056c7cd844f1871056e45981ad035e2ff4a789134829f450c0d78f968247454c0a78123228a3e5c0e681ad209644cca789128829f214c7c181ad21ee53c487a412380822fbc09183a30f3a44ac7c8912f082e055c2388d7d046e328ca1390dc82470fcc304827505460a8430385f31fd2048c0e6847109124124a78913082473e7489b819529e2413a054ced1039e3f52037c12700de048c0ee80eb01a64a6ca4f80d70422533c0a780a91ed22fe2054c67703b6056c054805b036607ac0e8912f1ff23e4425e80f9039e15ba0f5c05b048608fc11c8eef220a3e147f78e47218a435c41f81eb275a43f20d9d101048644aa0adcb3512c244aa054c1e103b630d42d486770366056c20b840f0152459c783915f039e479c5cc41db83c200249c7415b986a2f14a529271125e056c39284bd1e6212a480041b3a2020efc895414f8422533c94d8123029e12340ed419393020efc63f414f83c20844a67814f032631d45db8188832707741d18193254606220c9c00903c1053e0f0800903c2053c29581dd07464a8c959414f83ca01be091929b293e035c0f08211299e454c093814f032601bc1d592690f3a2ff43f083bf042d06762808fa9035e39ba0c9c1e122a6064c0328aec832701bc0f0414fa2a6582a091c2110cba048c321867522a61a0a091c12703ba03ac94d949f01ae)))) (q (q (q (ReplayFast.packedGroup 6 0x16007852f002a0012007c0512bf2005402b80a1006601d450b800f01ba026465883ef019a456a04cca4f0bbe148400787ff100602cc24a81051386094c05d81fd1cce449c8ad8099095a027c1a2853b07910416290800f0ffe293c40184952b3604142db8a250bde17d4951924311b6275cac685991cce3e848939157043e038408b83451792529206ec0150166015c2818189070a270c1778a0680eb01d4019c01500ae140c0db8a31044614944a280a500662fa41c981d080a3005402b838301ba01441118a31128a149401981d117d1014606e839b0142005402b8051085a01d45038a4f2b3616dc26595e70e3d01d603a805680a3005402b8051142d05e60ea80a481bb005406e8a1700ae140c0db801503b5037602b8503036e00540ed80150142293c05980570a0606dc1cc801507be03743b69215234a270a06ec0570a0606dc90c80cd8a860d2a03ac01500a307540528015a982028402880150166285400a80512982190c03a936d1366582c07f80dd00da489c4f9407580ea015ca6080150446125402885030a8623e425b89fd04ee147c176871a802b005403a80570a86486434a87b90622015c2a1849500a2028405987e310fe38fc06e89f880eb01441a5401581ba014402b8503036e079c02b850300a206dc3218e3f00ea27fc4fa8a2f002a16da028d4c100ae140cb05806501fe00247b48e3f01ba0034afc855700da0e0c0eb859900a207bc06681b7128a078a066c0570a0602840da8179019a08b456b8a81153647441778a60819b12543b6876b242a49545438af1149603320daceb30eda1dc490a86cf24aa25cc0da41ef80ae02840bb81e31d661db43b892150d9e1b5492a897b172a46cc06641e38a0606dc9c58185120d0146281822300a207bc0f18a7b151a04640f941e382ee143c3c385e716e907462a187690e4612d20c4c395072202ca02bc1e303120744050867b14862c1c90d852f084a015caf941f18bee25b20f1c129253653040c481d10142078c0338d4507de582c2a680c10cee31d47b48e3f01ba1664030839b12d60ebcab0882909ce22541e8845916fe2c4462987611765078e0f18066825304a42ab41e3950657d41a5418983c6582cafc94c103a2019c17780a10cf6566c0048e3f01fe155c1d6806d2536502c4b58189112e17d447941e3ab3657e40e8806705de290c0f181eb823202920f1c18504be0eb47a241d18a5657040d9c55512b60ae44bf4005800a28c205dd58d07de1b9427a40a18142473c1c185ab0a56191c4d68173017602cc03a85b71486036e5298a0714621574326830c8177191c2d5852b0a5e473c05d8173014257e403a83ad014a097c7a290610232322a050d1cf073206cc0e880a50b5614ac8e783990366028457285ab0a56078a050c5ab0a5606dc08c81eb0c8e14bc8e780bb073206ccafc81d90a1e036c05081f081b7036c79d93911ba507c68e783990b5614ac59740db81b6069c4638dd483d716ac29591cf073206cc2978c2f0b5614ac8e783990366078e0db81db8d320756287803283a316ac8e78399036614bc50b85ab0a56473c1cc81b3148616ac29591cf073206cc4d681b70a3e1254216834b0a86141c34a87b90622294a0d9c5ab0a5e03fc10341738b4a03fc03640618a92150c030415d81d2004a08ec0ff0aad03e607c854b123e315a07cc90d15cd000e00180f90a5e295a07cc003176e289407c86070bee16dc08e834b0e5a142208ec00301f2285c30385f7176e289408e83f312b61824192817302ba03420b9c1730e5a44720b9c44d1ca611b472540f9800603e2007c00f14610596012801f02c905b630486a70c0e00a42c441658dc600e20aec4210046023ca188405060e0d4429b411d8006256c08e911502ba5214192923d06ba289208ec003023a2edc512411d8a7e04720aec003142e28c41f986091ad2447488a8e5309ea15dc22482a12196181c4e185e504f21db452b92190a56290a08eca4301f314ac52b400392b603fc2ab800d0dbe002401b94bf09ea0d2c0ae852b0a3a56b49d3813702ca03e43e28003222212f451f4003800644642268e4e81f315240f740038826000c7c58ff509520472001c0031bb63cb422684bd03dd000e00181d501f237ca0b2d121223a445472980031f1d057607f80370012003429b856301ba181cab08984813b19fc04e83af05e20dfc2e885db0c6611fa04ec37d051217442ed847e80b342bc78781c722e9005e00480170932050c28e85cf00b2058466540598932005c0a187ed277a155c27784f3013a2bec24689c0802f005c02c843b07561e0c1d74059802e016404ec3af0aae13bc279839d013755843034059802e0eac0c7942d093219f40ac929b013601648fe854d17cd016652b8c39075e566c9c8929b069e558425c93a7264a01bc3ce8071029205bc2d48bc52b92135c5ed8607290a0f44014805911ea138c48980a517aa09041828789013a185204dcc8906d61fb200bc017013605740b292670b9e524c24c929b293e181c0268bda82cb14ac57d415d8b36026c00b849902b24b4457d415981d652d445e409b802e50b404d854d2536527c26b8be7266252149d381bb296a021c45188df0a9625aa04dc0170932499c8d89493293e4a6c5ed84ef009a256a00bc5550a562bec2ab855502d6507c29584f309de) (ReplayFast.packedGroup 6 0xec20ead23f0c5e4ef20dec107270906967c0830121d5063e08792cc831305bc0374171970e2b1461d854b0c1d04be33f867d06b61f9412f8d10809732c45db804b02e2155a05bc0b7006e002411681a50442193c0c4806d09f603fc27c825906160e740c7821b0bc617bc12e89d703aa04bc2cd821f051210acaea8b3d0f6e084ca979089037908b630481898b4616942cc8037001209640c481a5044206f492a8777248e1d241168be10f3e075410f83f10fd109262e785db0cc6137c26c84ef07a223642ca41f590da248c46a41f381d61b2a0f6c621048a1472096c23b01da0af41248225277d02a60fa812d015102be057902f1dc6073486040af925a150201ec219002600dc0f181f30012098413c81e7007a197432c80af03da16dc2ae82b484f3078c0048279041e07bc130803d00aa17d42cd86290cba05e41e683ab277a46bc1ef8fe101fe45d480784bd22e109e6130842d092e14ec01e80650cb2141c34881ec807b0024130803700ca07cc01e812903c605e4059810504f20bb431f864f05721534211915903dd0ae62ad803703c6003433b859929be07ba15ac5ed2baa1edca82959b040d0ace0068218837f429c7819371037e4a4c82841ab8afa0dac0d542b1854a4bac1c0413d804e007c09e884e855b0bc41bd4019839e0062152c26d26390a8e4a1826f2392243a14cc3ab052f20a41d740f987120b4482c4005800a03e20b4c00502d10a5600288d28517001461c4289800a4aca141c005105509ee00284c684f30014af44277800a0b5a057c005015d09ce00294ec84d700142e14265800a0eea131c00516c109660028ad084af00143ce4255800a1952129c0051175093e00283e2848b0014a784241800a52a211fc005240108f600295ae8473001458a4237800a210a111c005100d08860028adc843f0014561421b800a29e210cc00514ad085e0028c8c84230014604420f800a2912103c005138907f600289fa83f7001451f41f3800a28220f7c005146507b60028a5483cf001451341e3800a28620edc0051015075e002853283ab001457341d1800a2e920dec00515f106de00283a2836b001429c41a5800a2aca0c7c00514d906260028af482f300145284165800a14d208bc0050c9103f648b8117038203f208bce05037a386a082c005073d037606e810522e6129c7d54105895212947d840dd8c6245fa056c0ad0301036e36d834a819b03348aa90a703824142066c93503f61afc0b591c90db60014af488d327322822061c0050a6d02fe1799540817b508c4a840bb8f164bac0b5408b87e6022ca0740b7800a2bea058c7e5017d028600280bc813f001464a4099800a31f203ec06f09e64f92035c00518bd019e197813e80bf198c19784d880a30b9409540498e825342019c0050dd900568378fc1032a3a52002c005020601440028033072a04ac028807d000a0784024805f2c163da42b08b9b002a080463c805100fa00140f0805f0cf614c403383a902323d940d38caf059a139a00ac05f002900ce024805f000a00cc595800502063da41c1805100fa00140f0805f0ac10126024803300be49fc0c24049809200140f040498066012402f800524fe0a0403e80b68093014404c862300be01249b681848093026431186850132188c315863701420e64035800503c2027c02483b2814319ec10d4049875a0eacab882f305ea012204fc05f000a0692035c399000a078431b862300be19ec14d8bb72b1601ac145831b0755026604c849d006619ec0584099800a017c4dd8099014201f400281e100be19ec04f83ad0fd6562c05bc7512061027e04c80a100fa00140f0805f016e098c04f40b78cf61e9403540b18c86196c31340a184ce117204fc75109a5026602f8185280e4f340c1839901121efc152824f0f2d01ae02f800503c2562c0ae90b480bf00140ae81e100d619ec09586432c163da471f80990a26017c7a990b518f20dac050405f885e196c02f89d306de19c421095ce8133001409580932c1614b471f8f69002605740f080b700d60ac40658f5306da3d94818855f023205d41cc8b6480fb00140ae406b8876027c03580990bea1e6a035c0331436027c340800503c219ec8d693bd0c520d04035816b020501ae04f843b0186286c04f93bd006601aca5f8d31295619ec8d686810c520d0420c800503c214b405d807d073202c405b8ca10abe523425d8b9280d719ec04f80050876083c066806b075a01f445c40b7800a040a035ca1b0a5a10ecab880b700d5033650d93bd2736001404f820f006619ec8d686810c520d040f0852d02d60d2c1d982d9016d030e061839a80d710ec03540c3aae20eb205dc43b0cf617d42ee800502ba07842e4809910521eb4138818f00fa04cc677879b06ee127c7b4867b0bba473c34283cd03da186c38c83d705fe0ffc1a78809067d026621d867b0bea177421980990066190c7b4865d0736059413240a18fa60eb204cc099013f3da401940998876570400283ab086619ec2fa85dd03c20e6c1498883052a0b640008f7904d2144408688c3069d023681480c31e2611cc8bb407592ee02341c040578232024a028c005002500ce002812a802b001433d89af2b160ea4298400f89de1152002c01500ae003c90d8383000a05e4059803310920964acd80db0b6d00ce00a850d001d)) (q (ReplayFast.packedGroup 6 0xf40c48085274e0304a8a81850fca041412a929b00de058400595ad031e01a2005c19d008a002c05b91af012902de31086370c5212641e9951f0755002e00580b7039e3cc40d78df6816f3a940d78dc2801745ac73691631f4e3c2c0059008815b01ec0c280850a261f940f8409597b6100a042c07b00ea4e9c01e9515030a041412a81e1253601bc0c4814902c2025404295ad07ce11ac8aa9151229e3ffc732914b097a03c405e4095807a01ec03a810504aa01bc0b08045296a146a03ac075020a01ec01e82550fca011405b8b670d7e04041b24075820a01ec3f2803d008a095403a891d0d7e163a03ac10f020a00f403d80ad0e4e09544a8804500ea2ed42c781c5012a028c12a90911c46037c128812304fa41ec5ee8235075a0eac154831305b61bac394409580f600f412a8105008a01d42c780a3110901d6087807b007a02b412a8fe125ba53fc04a8075075a0eac19795e080eb00f4082807b10be1c9c4a8804509c601d40e8811d0149043e08285b9075902b601e8255020a01ec02291c9020202b2081c1c71d4e06846e240d9976e4baa03dc0d900f6040c13b803d020a043c08880c3000a04bc105410381b200f408180d9239209dc0228121020a0e22090c1050223036413b90ad01b209dc01e804502221b6c0d18d8b0d7d044606c939b0aae0572087c0d904ee00f402288990222067c8e486bf03e9036613b8045021e04f408280d9299e05840738ec703963ad2073c1cd039e3f2a06cc277020a04f4060804501ce01040e681cf208a40f47e5824301b247247a1803102aa414c2388d7d082e048482a40e784ee041409e810f026a00f406080451df23bbc763824303963ad48e48ea5006205540ca80e71e0e370c5db80ef227214f47828f0902da2ef40e1413d84ee04f4087803d04ee01140828f0d0392402c0afc16100dd043e087815b24a20eb209ec10520b104ee0c4854e826b00f40c481e4825b01940544121831200f2087c277007a0114082806f02c204d203dc67d007a011407d810504aa1b6c35f81a3169e071c03d4103820a1b6a03dc03d008a0e2448291c90d7e1b6a025cbb70096062c171807a81ef3fdc82181c91ded036ea03820c8197165c00b40c784ae0a52062c43f090d02f607084e4810b14a4042830e80fb13c432d807d018252fa05bd0a72b4e455203dc107021e189419a84d1233d01d617f830503420bda033c3031dcd01260db86d280671afc07c80330db5011e06581d6806755241c186bf00662264472808f020200ac0c080bd014649a42aa8afe80675524019941f0aae0a0a019d5492736155c019812b1a6252fa022c0b70205010e051926880470bd40128663044a0cfa010c02300f6058c0118021047601ec0218619271a0cbc3cc40438046008411d82c91309008e0108023271a011484680210046484c06890db003e011403d90ef294e01d2011c04521de011401182bf21b601141e1908c8047029c03d4021808a008401190ef057e436c1e180450042008c06280672119008e022802121de008c1d6402180f6010c16480208087008c090804900f6036c19380c702be04ec02182270259010e03d815f046e010c0228047027a1dcc46788d70bce125c07b413da0c21cec0bd889a827704f4062824700f6048401180db064e031c09d879902c24a6c016413d80f6048401180c702be04b697c812d01d620d44ed413b82be03b415e883525f2276c096c36d0079031e03d81a508f2036c1938333027a04b4112813b0922031c7ba8608827701ec06d8327025a075206dc04722f601ec06d91e7028e0094439860881b7036c0128873275a182206dc477262601ec994848b027e01dc11782bd0f31008e090807b00464ddc063826d01b60b244bb838105f256f401583fd0f25036e011826d0bfa031c090937700f6036c4bb838105f21244ade40679ae601ea011c07b004604ec010c32f00ce0324010801f087a08c4126814680cf0cbc039807104520094033413b8046036e06d83690cfe0114023875b21e101d61de90e28047048403d8045004606f4877402381d60324011801f027601d20dec07b024225dc0f680db034a06f43cc41ed84960c9c11441bd8cfe03b41479586834b011c8bd413b85e24ca206dc12100f6036c075809d26ee4ca417c932081b7048402280db018e53ac16486b1211a43ac1db90da81b701ec09092f901b60ab404e832301da0ec206dc07b1666036c1d780cc824301240de807a80930124023917b00f604848d6813b08b60694024808f020e11e424881d5a7e61e6209dc049027604848d6808f00f6041c21d867d008a011c8788479092202f40fb8293036d069609d8121235a01ec33e8045008e159487883fd06a61d6a09dc121235a3f8403d412180f60754024807b02420ccc193867d23921afc09d813708b61e6209dc67d03224ef401e86210faa0db2090c0490876011403d91c91f0219f409086bf0a3a390c09b9461211a155c0d08012809310ec33e807b008a04ec0af8cfd03aa0cc41978f8104260e9497c8e43034a0dac0f69039014e01240ca8558834b3e0487190eb034a06b4059421380f604ec0ea832f0cfa01ec0af80451f021afc01e8fe11c86065481c413b80f601148d680a329fe04ec1a482910592423487183bd21b504ee03d94ff014604ec7f0919506d6) (ReplayFast.packedGroup 6 0x5d404f821128260244007828b23164e4497f402f8042009c01580450a9a08640bb81b30a32027a010c02700564a6ca4f804700b60084837854d069a41c48358e1b089e0a2c0d984648043008402d809880430104017803100410106023815702a23d3c8e48fd68063011c013929b0056034c0ee81671e9e129c254907120ca024483580c301c2117c70d402f808e105c835402180b6011c010802f1e9e07ac10c402f808e009c022816723925524a6780f704860102010c027008e00bc010929b005601743a580311a8a3d3a020cd31209d00c625384a920e24194048906b091e1114061402f806200bc7a782331c35008602080211da5016e0238027006600ac8358065006e41c42a6817300da0034837904f00b6533c2ff81670dde3d3c70d940b0102419202dc3bf2085011e030802b008a011c00481690012166c132404780b6009c015804702c24e3ca67801700f72edc0024047804e527c02d933100c20114139804680c301ec0304091a826080a03dc02701d607740b78145014e52fc0f9807302d1018602d8033005601ec048801700c20012048c0450a92085a03ec037018501ee015802701d6035202dc02700b60584a67802b008a057c10c8bb700120aba030c3a90185016e1898027253600ac022806900020244007806100fa504c20c93b507ce101c02d95390511016e0348091001e4ed46a282750a9a1204157806f018252fc28e84c300b6073c03d8e9c80b73abc7e78fd318b6016a03ec06100d201140008091001e009c94d802b000a0274054854d112e4a7c03e82b2813b0194015407b829615347668ecf082e12f49b94061800201ec0304091836e031c0738ec680c30114002822500c101ee0348027253600ac20c814d036e003c9da807b08060b2a03dc5f92855000603482f126ee009c01980eb271a0324048837f000206da039d3bd02b1011eab48ec4806719fc0344027808a009c4a585cd09ce24d2013c02b0aae00ac2aa802700d2053401581b701fe003a013c0c3008a00cc2be8069008e01cca6884812516009c20f85d10d7501ce015851f008a00cc2be80470e1a05a49bb826b01fe03c2023c045006615f405e81a7022600ac278800f036e0dfc10c808b0db500ce019939b0aae00aa019c069006600ac426800f008e155c05e84cf036e02b41bf4047806600ac4268045001e06dc06d40338d7e0114034807300f603f402380f900660274435926904fe081a04ec8f7057e03b404e407380d21afc0228047029a4fa406686db021233f4059837f0ba20b1c1338633018e01cc20e82090c1d011e034802b036e04a4007402b808e02c48e480af017200ac12086bf03ae100400940bd8c460bc416240af8056075c0f080450056090405740b18bae173433f80470056004c3a88d231a320a04ac584b908d625f423d84cf1a3602f468680e5088a059411c80b081b7031c07c4047805601140f081d7048223ba015c02b0a3a128424c8047028201a428e86290c4205340db9295001d011e01581e10a3a126428c867d008a15f435f80db029a06dc02387ad1ea60b4a06dc1e1008a15f433e803d020a00ca015c1e1087600ac022807b0afa23dc4ad402b81b601a420c84410056038c21a8191065e07dc0f0814d239206dc14e81b5003a004a071c23d028d036e0858252817b05840ef40ad8ba2176c23d82a48033006475b81c71fbd02161c3896680eb0114140890e805b3d4c022802d04561ea403a80e910ee0212025c36b06de003c133867f0d7e02b42e7804b09d61324975807328f60a841dc80da80970b7437d82cf28f6481a007c0bd001e0d3c139804b04ce011404380e3029e03ac04a40e384ce003c0258273069e02f404380a70cfe1afc07180451f26427472b81c10342411ca228558810f011404381012a1a3bea080c2912bfe4ca2071c0452392053c9d39549070d02f600781f88097040410c8045001e19fc139834f009601bc0b381611f3a3ff40718f01017a44dc89781b1035a452473184c3056d040610c8045001e19fc139834f009601bc0b3816102363ff405e8f0101c71afc63f959b282d02f60e4904f048a44da025c219001e09cc1a7804b214a02f402291370086050c2dd404ba14a012c02240bd869e09cc0ae90a480970a1482791c9031a3e72007c00f017a001410c804b07260292025c04b074a02f4071836b25d601140508f0c81c7086400780bd00960e94022867f01c60014078c09f02ee028476940e38d7e4e34657800506d9003e007821881bf00748e481aa819f136c499400f817a012c1d2804500d60284007938d015701bc0b38099014a152c08c8eac801f04ac05e804b074a011417882670aae0264055837f001e22fc06781eb034d003e257800f09e6093a055c0450256045407d85570a52012c1d280bd01420bc4133867f06d64bac0be829f015617cc06f81d90659037e60393cf0c1201cc45f94470aea04c205ec267077204ac133867f11721e9406181b2816f0a0c009404386d619fc35f8042809702dc15482f1008a012c03582b12b8d02deacd8262809719fcacd812b05e2099c1c0804b077252ea056c2670cfe22e43e982b0812b19fcacd84ea810b038c34f874703b2123c3e4407b82d6011203ac045282a152c2a48543169a005c5a5406980ea0784005c085075a01ec03a80ad040a))) (q (q (ReplayFast.packedGroup 6 0x4e4c000945d03c20114021828303a2024c08c8fa905ee3d62010c021001e01a2014c00f001500860148021000201a41b5802b0502012c00081e1008a0a8c03a402b804200a4034800106d6099c0f083b91ea60802014c02900420004005836b026e03044c14029804219740058001001a0dac2ab9461043a260a010c069001207840008bf106d6024c0e8811901d23d6a00ac12b005633bc0f08069002a00841b58013016e024c0e880e92c05008633e865d0056144403482f107161a740be817f19de004c21a8021051a481c41483a925d600b422f808b005223d4134402d808a118c18b808d04de040c3498b80804319f421a80210cba0bc4015817d02fe0ca4461880913a60c5c014c4630c12172cb0289c680431a7417889dd004219b4a73401580d200ac02281e1086a19f400a8027000620a415580d8804f01a4022802b02fa33bc0098435088a19f491f944525ee04fc3d381d302a6085433b807900ee01c40498e3f10520ea42318349080a022ca5682c312d624a402c8029010e090c01a841100590086022800310520ea405d4015886a0a62009c219002606ec09281fb002600f40228021040e079caea87b70f6a1bf43889363002a16da009c20f0432004c004806503f6193c24b9591004e079c02a8178804f083c10c8013006e078c022854300ca00240fd8497259e1a543dc864f0446076c34685c105fa07ba010c03d00260034107800f004201940094021801e004c004803703f6078c32784970a764b3c34a87b92706013a00fc01f0cfe006c01080a3008a55841d782dd099a004c2c780df020e047a012c045036a037a010c01b25de4c8ca84804509924a4c9b8401f8cfe006c1b98377008a04ac00f944526e2023c07684c925be043421c88f505be4a4200dc01b00d2008417881e900a2006c034802105e20a4417c80450a3600349c2402180d24bbc991850a803f0854095401b80d201140798d7323ca028c0dc801b001e09cc369850a8037078400692230fca4a6c07980a300361dbc2858009006e42240f88897012d006e0f0800d280e533c0b780f31ae6479400cc2dd00da16744b183ae802f17d42188286802b02cc13d831903f9003600c8015002e153403685af001206ec2d18409001a000409b85292b5a144c9d3804502e6502c062867d00d204cc1a988f5003619744b28963017e091415380c7125e05c41328724803701a4000804500360dac1328984803701a414b9422803300540dd8001296a0114034950b001e086403581b7018e057c28d80ab01420e94139912908e244ba00bc1bb002a0004a5a929b292606cc2a7926702de51dc0c484ff00ca0cf40f34015802a213400a801700d21fe408b800102fe50b400780b5008a0bc43318139093206ec33e855709e613bc13d92eb003226b400f8133004a1824010801a804b045c1fd857301ea0f5c010d24b285e00ea00fc9ad00d200a41388405003623d407a83fa803701a40078609049e031c10c806b01421c9c48887008033005403480170ff2045c000800f093206ec2ed803f049200640fb857512fd006603481b703fd005600a81bb00024b7c2ab855501fe22fa00ac015008a000c2ab80150afa06ec98a855501fe507c13288bf04324f3c1228726802b0004a308556800f061401340038032243a000c0450042000c0e581cd004e00ac0348001001200540a680fb036e0b64157818902be01bc0608071297e025428b851d1d36130c0ca8dba800301a402280210006072c0e680272a16003c00381b7018e029c000827304b500560048168800f01a4a4f950b001e06dc0638eb527d23be48e4815f04123a9403380b28007009c001815f000e00ac00a84e1043200dc11f40078056009c003800302c2077494d8121002a13840a6801b13b6009400f8039036e173c6ab401b829a032c24c8017036e1ec402f9089001d001e0038027000605848e491d90e0d001e01e8003004e0584a6783f32a860402001c007008a000c015801b008224da00dc007000601140178084800f011401080030066021435f8e7b004e0654aa48fb2800700840198027005600c41c1801b0d7e03ac0ad81dd000e066c001827f040e49a4034400380060104891401b806200840138045008e065c0cd801a808f00c400a84e1004200ac02282b3076a049a018c02725360054270802100560114018804700b60acc10c8127186a19dc01b81730b46225c9ec81e700a607241df8f211dee03cca05861d297a116202dc02b008a02a4020c0650431006e00d82330081011e0188027293e4a6c0108033008a011c00d80ef0466035c8f28041024e066405484c300ba402c458805b077e03da02ec4c301de072478688b1077e3bdc02dc2c105365422023c031004e008402281950082059c03740419d5a072479c4031804e00cc35f9549028a056c0c9801509c200ac2a7802f802a13840158027028a0864a5f807300f900560178027293e4a6c019802b008a00542a6806309e2013407586090cca19a43ea812c802b00840198027008200c402391c9002900c68cb8021004e00cc0208e95010600bc015854f056619dc01b817300fe502c8c5402f806200bc8cb4047804200cc01380450082406c00a81c92a923c92018c027253600840158045005e00c2020d49f2536011406b86bf02c211ba018c21902ee) (ReplayFast.packedGroup 4 0x6dc1a78273018e4492005c00d00020014995800b0146026a005c009001a001c002811d001e00040a18045018e163a004c0010012507c2ab400980020014034800b006e01940048045247e005400e8f1503f2528200ac67f0d7e0072005c069001e00141a78273036e031c5b54005800a005c0eb8005036a00640058021018e078400a8fa32152015c1f44017801600840348001003200140f0801710be5284acf8186804300640db400b99de0002002c00d003206dc00094070042527c002865d00160bc436981890182057c19d822b0596197419d858d00d900860948005800a000200bc045002e00744a1800303520dac067401780324f2400e4005801600841d280050032142ca4f836b001a501c06093a7018e082403d860f01490016011800b00420e941b5800d0fca00642ab941f018e001497580170185001600680450b1e041c4a193f10e4e1204002402382761552010c00d00160bc400c8021020e06dc2bc40218042155c00680450006023c0c1802901a24bec01188be80530064024800a8043002c00c8049001a0114a0b850b176e01ec0508f16803300ac014802b0042002ca2e802d293e4a6c006811b29021a8c026815f003100b6000802b0016099c010945d001a010c9c9811d008a037c4a180cf035100ae03482670042)) (q (ReplayFast.packedGroup 3 0xe0348005000607e4003812b0002000c1b580c7000a0ebc0058375008a001c00b801f0022163ca2292930cee01c42d194a3295a501c3d78024802f0004001836b018e002c022800525ee163a005c0010006028c004c95b000a0a62001c00119de0024003804502560004002800b036e012c00181b503ae0744049802702323eb2005c007008a04ac000800b2b364c8c1aa92eb000618ac3118001000a4a54949400b80021f940228005018e0d9404486bf23ae01c40df4009800e011409580010fca002400186bf19de3ef2004c001000a2ccca2292f7247e074c06e8092800f002408e800d000e003c0058015800a) (ReplayFast.packedGroup 2 0x26000c003800900d200040038005075e0dac00d82dd018d001e0f080690016003c0038001036e031c00d400b800e00dca67816f001a08fa003c00103c2001c01b95ad0dbe527c1f980c100d2062410a8379036e0a8400694bb0419001e034800f0029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28734 : (runProg 6 (evenMask 217) (s28734,get4 s28734 0) p28734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h31 h32 h63 h64 h78 h79 h90 h96 h104 h106 h111 h118 h120 h127
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s28734 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u60 60) u78 78),Z7249,(R u1 Z5 1)⟩,⟨Z887,(R Z4817 u78 78),Z887,Z887⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),Z6759,(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4228 u48 48),Z7407,(R u1 Z176 1)⟩,⟨Z1093,(R (R Z4943 u79 79) u90 90),Z1093,Z1093⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5793 u60 60),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3203,(R Z6860 u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z418 65),Z4482,Z7647,(R u65 Z418 65)⟩,⟨Z1300,(R Z5082 u90 90),Z1300,Z1300⟩,⟨(R Z2294 u106 106),Z6206,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3547,(R Z6989 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4682 u60 60),(R (R Z7788 u31 31) u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1499,(R (R Z5366 u48 48) u90 90),Z1499,Z1499⟩,⟨Z2634,Z6542,Z2634,Z2634⟩,⟨Z3784,(R Z7104 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u79 79),Z7295,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4852 u48 48) u78 78),Z941,Z941⟩,⟨(R u68 Z1854 68),(R (R Z5670 u62 62) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z248,(R Z4290 u90 90),Z7439,Z248⟩,⟨(R Z1125 u118 118),(R (R Z4976 u60 60) u79 79),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4526 u48 48),(R Z7679 u111 111),(R (R Z487 u78 78) u90 90)⟩,⟨Z1372,(R (R Z5154 u60 60) u106 106),Z1372,Z1372⟩,⟨Z2353,(R Z6282 u111 111),Z2353,Z2353⟩,⟨Z3595,(R Z7019 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z663,(R (R Z4743 u78 78) u79 79),Z663,Z663⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5398 u48 48) u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2696,Z6622,Z2696,Z2696⟩,⟨Z3840,Z7129,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4114 u62 62) u79 79),Z7339,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4876 u48 48) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5712 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2956 57),Z6813,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z303,Z4373,(R Z7483 u111 111),Z303⟩,⟨Z1164,(R (R Z5009 u60 60) u79 79),Z1164,Z1164⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,⟨Z3425,Z6917,Z3425,Z3425⟩⟩,⟨⟨(R Z541 u79 79),(R Z4569 u106 106),(R Z7715 u111 111),(R Z541 u79 79)⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨Z2416,(R Z6338 u111 111),Z2416,Z2416⟩,⟨Z3686,Z7057,Z3686,Z3686⟩⟩,⟨⟨Z709,(R Z4763 u78 78),Z709,Z709⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5473,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u53 Z2729 53),Z6720,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨(R Z3966 u62 62),(R Z7164 u111 111),(R Z3966 u62 62),(R Z3966 u62 62)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4158,(R (R Z7367 u31 31) u111 111),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4912 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5753 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3040 121),Z6835,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4398,Z7580,(R u4 Z347 4)⟩,⟨(R u120 Z1218 120),(R Z5030 u79 79),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3493,(R Z6940 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z577 68),Z4630,Z7749,(R u68 Z577 68)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5310 u60 60) u62 62),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6458 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3727,Z7077,Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4787 u78 78) u90 90),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R Z5540 u62 62),Z1734,Z1734⟩,⟨(R u53 Z2760 53),(R Z6739 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4006 u78 78),Z7194,(R Z4006 u78 78),(R Z4006 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4042 u62 62) u78 78),Z7253,(R u1 Z15 1)⟩,⟨(R Z911 u90 90),(R (R Z4824 u62 62) u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1816,(R (R Z5584 u60 60) u62 62),Z1816,Z1816⟩,⟨(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),Z6766,(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4245 u62 62),Z7415,(R u65 Z206 65)⟩,⟨Z1100,(R (R Z4947 u79 79) u90 90),Z1100,Z1100⟩,⟨(R Z2053 u56 56),(R (R Z5800 u48 48) u62 62),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3209 u118 118),(R Z6866 u111 111),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R Z7656 u31 31),(R u65 Z427 65)⟩,⟨Z1310,(R Z5113 u62 62),Z1310,Z1310⟩,⟨(R Z2318 u61 61),(R Z6224 u111 111),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3568,Z6996,Z3568,Z3568⟩⟩,⟨⟨(R Z650 u78 78),(R Z4697 u60 60),(R (R Z7805 u104 104) u111 111),(R Z650 u78 78)⟩,⟨(R u32 Z1503 32),(R (R Z5374 u90 90) u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2646,Z6556,Z2646,Z2646⟩,⟨Z3791,Z7110,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u79 79),Z7299,(R u65 Z33 65)⟩,⟨Z964,(R (R Z4859 u78 78) u106 106),Z964,Z964⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R u121 Z2937 121),(R Z6787 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z254,(R (R Z4305 u62 62) u90 90),(R Z7447 u104 104),Z254⟩,⟨Z1129,(R Z4993 u79 79),Z1129,Z1129⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4541 u60 60),(R Z7691 u104 104),Z493⟩,⟨Z1377,(R Z5163 u62 62),Z1377,Z1377⟩,⟨Z2376,Z6306,Z2376,Z2376⟩,⟨Z3619,Z7037,Z3619,Z3619⟩⟩,⟨⟨Z667,(R (R (R Z4748 u60 60) u78 78) u79 79),Z667,Z667⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5410 u62 62) u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u120 Z2705 120),(R Z6642 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3866,(R Z7134 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4125 u90 90),Z7345,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4884 u48 48) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R Z5718 u48 48),Z1928,Z1928⟩,⟨(R (R Z2998 u90 90) u106 106),Z6821,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4381 u106 106),Z7504,(R Z328 u79 79)⟩,⟨Z1172,(R (R (R Z5014 u48 48) u79 79) u106 106),Z1172,Z1172⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨Z3451,(R Z6923 u31 31),Z3451,Z3451⟩⟩,⟨⟨Z546,(R (R Z4582 u62 62) u106 106),(R Z7727 u111 111),Z546⟩,⟨Z1429,(R Z5258 u106 106),Z1429,Z1429⟩,⟨(R u63 Z2420 63),Z6362,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3692,(R Z7062 u104 104),Z3692,Z3692⟩⟩,⟨⟨Z716,(R Z4770 u78 78),Z716,Z716⟩,⟨(R u1 Z1663 1),(R (R Z5491 u48 48) u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6725 u104 104),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨(R Z3977 u78 78),Z7177,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4170,(R Z7384 u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4916 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5761 u48 48) u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3092,(R Z6842 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z361 68),(R Z4409 u60 60),Z7592,(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5036 u48 48) u79 79),Z1235,Z1235⟩,⟨(R Z2266 u60 60),(R Z6134 u31 31),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3500,Z6961,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z586 68),(R Z4642 u62 62),(R Z7757 u104 104),(R u68 Z586 68)⟩,⟨Z1475,(R (R Z5337 u60 60) u90 90),Z1475,Z1475⟩,⟨Z2576,(R Z6481 u111 111),Z2576,Z2576⟩,⟨Z3735,Z7082,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4791 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R Z5548 u60 60) u106 106),Z1761,Z1761⟩,⟨(R u53 Z2818 53),Z6744,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4014 u78 78),Z7205,(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u79 79),(R (R Z7259 u31 31) u104 104),(R u65 Z21 65)⟩,⟨(R Z916 u90 90),(R Z4841 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1831 4),Z5658,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2921 57),(R Z6770 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4266 u90 90),Z7424,(R u65 Z213 65)⟩,⟨Z1105,(R Z4960 u79 79),Z1105,Z1105⟩,⟨Z2083,(R (R Z5821 u48 48) u62 62),Z2083,Z2083⟩,⟨Z3331,(R Z6872 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z436,(R Z4505 u62 62),Z7662,Z436⟩,⟨Z1314,Z5140,Z1314,Z1314⟩,⟨Z2328,Z6256,Z2328,Z2328⟩,⟨Z3575,(R Z7002 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z655,(R (R Z4721 u60 60) u62 62),(R (R Z7820 u104 104) u111 111),Z655⟩,⟨(R u32 Z1511 32),(R Z5382 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2659,(R Z6582 u31 31),Z2659,Z2659⟩,⟨Z3808,Z7118,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4096 u48 48) u79 79),(R Z7304 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R (R Z4865 u60 60) u78 78) u106 106),Z969,Z969⟩,⟨(R u117 Z1900 117),(R Z5685 u62 62),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2941 121),Z6794,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4328,(R (R Z7455 u31 31) u104 104),(R Z275 u78 78)⟩,⟨(R Z1153 u31 31),(R (R Z4999 u60 60) u79 79),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2159,Z6010,Z2159,Z2159⟩,⟨Z3384,Z6902,Z3384,Z3384⟩⟩,⟨⟨Z514,(R Z4548 u62 62),(R Z7697 u31 31),Z514⟩,⟨Z1386,(R Z5172 u48 48),Z1386,Z1386⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6314 u31 31),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3647,Z7043,Z3647,Z3647⟩⟩,⟨⟨Z671,(R Z4754 u78 78),Z671,Z671⟩,⟨(R u32 Z1617 32),Z5448,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u120 Z2710 120),(R Z6666 u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3881,(R Z7141 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4133,(R Z7353 u31 31),(R u4 Z148 4)⟩,⟨(R u68 Z1010 68),(R (R Z4892 u62 62) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R Z5725 u48 48),Z1942,Z1942⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6825,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R Z333 u79 79),Z4388,Z7523,(R Z333 u79 79)⟩,⟨Z1178,(R (R (R Z5019 u62 62) u79 79) u106 106),Z1178,Z1178⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨Z3462,Z6928,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z555 4),Z4598,(R Z7736 u31 31),(R u4 Z555 4)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5263,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6378 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3712,Z7068,Z3712,Z3712⟩⟩,⟨⟨(R Z728 u31 31),(R Z4775 u78 78),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u65 Z1698 65),(R Z5497 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),Z6731,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R (R Z3985 u78 78) u90 90),Z7181,(R (R Z3985 u78 78) u90 90),(R (R Z3985 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4182 u62 62),(R Z7392 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4926 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R (R Z5768 u48 48) u106 106),Z1986,Z1986⟩,⟨(R Z3099 u128 128),Z6846,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4414 u62 62),(R Z7615 u111 111),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R Z5042 u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨Z3527,(R Z6973 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z592 68),(R Z4653 u48 48),(R Z7771 u31 31),(R u68 Z592 68)⟩,⟨Z1481,(R Z5354 u90 90),Z1481,Z1481⟩,⟨Z2585,Z6502,Z2585,Z2585⟩,⟨Z3741,(R Z7086 u31 31),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4797 u62 62) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5557 u62 62),Z1765,Z1765⟩,⟨(R u53 Z2822 53),Z6750,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R (R Z4022 u48 48) u78 78),(R Z7229 u31 31),(R (R Z4022 u48 48) u78 78),(R (R Z4022 u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4068 u79 79),(R (R Z7280 u104 104) u111 111),(R u65 Z25 65)⟩,⟨Z930,(R (R Z4847 u62 62) u78 78),Z930,Z930⟩,⟨(R u4 Z1837 4),(R (R Z5665 u48 48) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6775,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z225,(R Z4282 u90 90),(R Z7431 u111 111),Z225⟩,⟨Z1114,(R (R Z4969 u79 79) u106 106),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R Z5841 u48 48) u62 62),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,(R Z6878 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z459,Z4518,(R Z7673 u104 104),Z459⟩,⟨(R Z1364 u31 31),(R Z5149 u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2345 u111 111),(R Z6272 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3589,Z7009,Z3589,Z3589⟩⟩,⟨⟨Z659,(R (R Z4739 u78 78) u79 79),(R (R Z7837 u104 104) u111 111),Z659⟩,⟨Z1535,(R (R Z5388 u62 62) u90 90),Z1535,Z1535⟩,⟨Z2666,(R Z6606 u104 104),Z2666,Z2666⟩,⟨Z3833,Z7123,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4104 u79 79),(R Z7329 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4870 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R (R Z5705 u60 60) u62 62),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2945 121),(R Z6803 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z281,Z4346,Z7464,Z281⟩,⟨Z1158,(R Z5004 u79 79),Z1158,Z1158⟩,⟨Z2189,(R Z6020 u111 111),Z2189,Z2189⟩,⟨Z3417,Z6909,Z3417,Z3417⟩⟩,⟨⟨Z523,(R Z4558 u106 106),Z7707,Z523⟩,⟨Z1390,(R Z5181 u62 62),Z1390,Z1390⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6326 u104 104),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3675,(R Z7050 u111 111),Z3675,Z3675⟩⟩,⟨⟨Z677,(R Z4759 u78 78),Z677,Z677⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5465 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u53 Z2724 53),(R Z6702 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3885,(R Z7155 u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4149 u106 106),(R Z7359 u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R Z4905 u79 79) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,(R (R Z5735 u48 48) u60 60),Z1955,Z1955⟩,⟨(R u121 Z3027 121),Z6831,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4392,Z7570,(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),(R Z5024 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2238 u111 111),(R Z6092 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3470,Z6934,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z563 4),(R Z4622 u48 48),Z7744,(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5275 u62 62) u106 106),Z1447,Z1447⟩,⟨(R (R Z2506 u104 104) u128 128),Z6418,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3721,Z7072,Z3721,Z3721⟩⟩,⟨⟨(R u32 Z761 32),(R Z4779 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R u117 Z2750 117),Z6735,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3993 u78 78),Z7190,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4210,Z7400,(R u68 Z172 68)⟩,⟨Z1082,(R (R Z4935 u62 62) u79 79),Z1082,Z1082⟩,⟨Z2022,(R (R Z5776 u60 60) u106 106),Z2022,Z2022⟩,⟨(R Z3104 u128 128),(R Z6852 u31 31),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4473 u106 106),(R Z7640 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5049 u62 62) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6174,Z2285,Z2285⟩,⟨Z3536,Z6982,Z3536,Z3536⟩⟩,⟨⟨Z609,(R (R Z4664 u48 48) u60 60),(R Z7777 u31 31),Z609⟩,⟨Z1495,(R (R Z5361 u62 62) u90 90),Z1495,Z1495⟩,⟨(R Z2607 u118 118),(R Z6522 u111 111),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3778,Z7093,Z3778,Z3778⟩⟩,⟨⟨Z864,(R Z4808 u78 78),Z864,Z864⟩,⟨Z1782,(R Z5564 u62 62),Z1782,Z1782⟩,⟨(R u117 Z2844 117),(R Z6755 u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R Z4028 u78 78),Z7238,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4039 u60 60) u78 78),Z7250,(R u1 Z12 1)⟩,⟨Z888,(R (R Z4819 u48 48) u78 78),Z888,Z888⟩,⟨Z1813,(R Z5574 u60 60),Z1813,Z1813⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6760,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z4230,Z7411,(R u1 Z180 1)⟩,⟨Z1095,(R (R Z4944 u79 79) u90 90),Z1095,Z1095⟩,⟨(R Z2029 u111 111),(R Z5794 u62 62),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z6863 u104 104),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4486 u48 48),Z7648,(R u65 Z421 65)⟩,⟨Z1302,(R (R Z5085 u60 60) u90 90),Z1302,Z1302⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨Z3550,(R Z6992 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4685 u62 62),(R (R Z7791 u31 31) u111 111),(R (R Z647 u78 78) u79 79)⟩,⟨Z1500,(R (R Z5370 u60 60) u90 90),Z1500,Z1500⟩,⟨Z2635,(R Z6546 u104 104),Z2635,Z2635⟩,⟨Z3786,Z7107,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4082 u79 79) u106 106),Z7296,(R u65 Z30 65)⟩,⟨Z954,(R Z4854 u78 78),Z954,Z954⟩,⟨(R u68 Z1859 68),Z5672,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2934 121),Z6783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z249,(R Z4293 u90 90),Z7440,Z249⟩,⟨(R Z1126 u118 118),(R (R Z4977 u62 62) u79 79),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2131 u106 106),Z5966,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4528 u48 48),(R Z7682 u111 111),(R (R Z490 u90 90) u106 106)⟩,⟨Z1373,(R (R Z5155 u62 62) u106 106),Z1373,Z1373⟩,⟨Z2355,(R Z6284 u111 111),Z2355,Z2355⟩,⟨Z3596,(R Z7023 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z664,(R (R (R Z4744 u48 48) u78 78) u79 79),Z664,Z664⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5400 u48 48) u60 60) u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u120 Z2697 120),(R Z6630 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3841,(R Z7131 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4115 u62 62) u79 79),(R Z7340 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4880 u60 60) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1919,(R (R Z5714 u60 60) u106 106),Z1919,Z1919⟩,⟨(R u121 Z2973 121),(R Z6815 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z304,Z4374,Z7490,Z304⟩,⟨Z1165,(R (R Z5010 u62 62) u79 79),Z1165,Z1165⟩,⟨Z2210,Z6042,Z2210,Z2210⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨Z543,(R (R Z4577 u60 60) u106 106),(R Z7719 u104 104),Z543⟩,⟨(R u32 Z1395 32),(R Z5248 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u63 Z2417 63),(R Z6340 u111 111),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3689,Z7058,Z3689,Z3689⟩⟩,⟨⟨Z710,(R (R Z4765 u60 60) u78 78),Z710,Z710⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5475,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u53 Z2731 53),Z6721,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨(R Z3967 u62 62),(R Z7167 u111 111),(R Z3967 u62 62),(R Z3967 u62 62)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4162 u48 48),Z7373,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R Z4913 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5754 u48 48) u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3041 121),(R Z6836 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4400,(R Z7585 u111 111),(R u4 Z351 4)⟩,⟨(R u120 Z1221 120),(R Z5031 u79 79),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6122,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3495,Z6942,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z580 68),(R Z4637 u60 60),Z7750,(R u68 Z580 68)⟩,⟨(R Z1472 u61 61),(R (R Z5325 u62 62) u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3729,Z7078,Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4788 u78 78) u90 90),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1744,(R Z5543 u106 106),Z1744,Z1744⟩,⟨(R u53 Z2763 53),Z6740,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z4009 u78 78) u106 106),Z7195,(R (R Z4009 u78 78) u106 106),(R (R Z4009 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4043 u62 62) u78 78),(R Z7254 u111 111),(R u1 Z16 1)⟩,⟨Z913,(R Z4838 u78 78),Z913,Z913⟩,⟨Z1818,(R Z5653 u106 106),Z1818,Z1818⟩,⟨(R u57 Z2917 57),Z6767,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4246 u62 62),(R Z7417 u104 104),(R u65 Z207 65)⟩,⟨Z1101,(R (R (R Z4949 u60 60) u79 79) u90 90),Z1101,Z1101⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5804 u60 60),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u64 (R u63 Z3217 63) 64),(R Z6869 u104 104),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R (R Z7657 u31 31) u111 111),(R u65 Z428 65)⟩,⟨Z1311,(R Z5128 u106 106),Z1311,Z1311⟩,⟨(R Z2319 u61 61),Z6234,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3569,Z6997,Z3569,Z3569⟩⟩,⟨⟨(R Z651 u79 79),(R Z4701 u62 62),(R Z7809 u111 111),(R Z651 u79 79)⟩,⟨Z1505,(R (R (R Z5375 u48 48) u90 90) u106 106),Z1505,Z1505⟩,⟨Z2647,(R Z6560 u111 111),Z2647,Z2647⟩,⟨Z3799,(R Z7112 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4090 u79 79),(R Z7301 u104 104),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4860 u78 78) u106 106),Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z5677 u60 60),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2938 121),Z6788,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z258,(R (R Z4306 u62 62) u90 90),Z7449,Z258⟩,⟨Z1130,(R Z4994 u79 79),Z1130,Z1130⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩,⟨⟨Z500,(R Z4542 u60 60),Z7692,Z500⟩,⟨Z1378,(R Z5165 u48 48),Z1378,Z1378⟩,⟨Z2377,Z6308,Z2377,Z2377⟩,⟨Z3620,Z7038,Z3620,Z3620⟩⟩,⟨⟨Z668,(R (R (R Z4749 u62 62) u78 78) u79 79),Z668,Z668⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z5415 u60 60) u62 62) u90 90),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2706,(R Z6654 u104 104),Z2706,Z2706⟩,⟨Z3868,(R Z7137 u31 31),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4128 u90 90),(R Z7347 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4886 u48 48) u60 60) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z5719,Z1935,Z1935⟩,⟨Z2999,Z6822,Z2999,Z2999⟩⟩,⟨⟨(R Z329 u79 79),(R Z4382 u106 106),(R Z7509 u111 111),(R Z329 u79 79)⟩,⟨Z1174,(R (R Z5015 u79 79) u106 106),Z1174,Z1174⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨Z3454,Z6924,Z3454,Z3454⟩⟩,⟨⟨(R u4 Z548 4),Z4590,(R Z7733 u31 31),(R u4 Z548 4)⟩,⟨Z1430,Z5259,Z1430,Z1430⟩,⟨(R u63 Z2421 63),Z6364,(R u63 Z2421 63),(R u63 Z2421 63)⟩,⟨Z3696,Z7063,Z3696,Z3696⟩⟩,⟨⟨Z718,(R Z4772 u78 78),Z718,Z718⟩,⟨(R u65 Z1689 65),(R (R Z5492 u48 48) u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6726,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R Z3978 u78 78),Z7178,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4177 u60 60),(R (R Z7385 u104 104) u111 111),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z4918 u60 60) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z5763 u106 106),Z1977,Z1977⟩,⟨Z3093,Z6843,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z365 68),(R Z4410 u60 60),(R Z7594 u111 111),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R Z5037 u48 48) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6138,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3501,(R Z6962 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z587 68),(R Z4644 u62 62),Z7759,(R u68 Z587 68)⟩,⟨Z1476,(R (R Z5338 u62 62) u90 90),Z1476,Z1476⟩,⟨Z2581,Z6494,Z2581,Z2581⟩,⟨Z3737,Z7083,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4792 u48 48) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),(R (R Z5549 u62 62) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2819 53),(R Z6745 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4016 u78 78),Z7217,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4056 u79 79),(R Z7261 u31 31),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4842 u48 48) u78 78),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5661 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2922 57),Z6771,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4273 u90 90) u106 106),(R Z7425 u31 31),(R u65 Z214 65)⟩,⟨Z1107,(R (R Z4963 u60 60) u79 79),Z1107,Z1107⟩,⟨(R u57 Z2086 57),(R Z5825 u60 60),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,Z6874,Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4506 u62 62),Z7663,Z440⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2330,(R Z6258 u31 31),Z2330,Z2330⟩,⟨Z3577,(R (R Z7003 u31 31) u104 104),Z3577,Z3577⟩⟩,⟨⟨Z656,(R (R Z4722 u60 60) u62 62),(R Z7824 u111 111),Z656⟩,⟨(R u32 Z1512 32),(R (R Z5383 u48 48) u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2660,(R (R Z6590 u31 31) u111 111),Z2660,Z2660⟩,⟨Z3809,(R Z7119 u31 31),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4098 u79 79),Z7316,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R (R Z4866 u62 62) u78 78) u106 106),Z970,Z970⟩,⟨(R u117 Z1903 117),(R (R Z5690 u48 48) u60 60),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),Z6795,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4330 u106 106),(R Z7457 u31 31),(R Z276 u78 78)⟩,⟨(R Z1154 u31 31),(R (R Z5000 u62 62) u79 79),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2160,Z6012,Z2160,Z2160⟩,⟨Z3385,Z6906,Z3385,Z3385⟩⟩,⟨⟨Z515,(R Z4553 u106 106),(R (R Z7699 u31 31) u104 104),Z515⟩,⟨Z1387,(R (R Z5175 u48 48) u60 60),Z1387,Z1387⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6316 u31 31),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3651,(R Z7044 u31 31),Z3651,Z3651⟩⟩,⟨⟨Z672,(R Z4756 u78 78),Z672,Z672⟩,⟨(R u32 Z1618 32),Z5456,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2716,Z6674,Z2716,Z2716⟩,⟨Z3882,(R (R Z7142 u31 31) u111 111),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4141,(R Z7356 u104 104),(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R (R Z4895 u60 60) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,Z5726,Z1945,Z1945⟩,⟨(R u57 Z3013 57),(R Z6826 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z334,Z4389,(R Z7528 u111 111),Z334⟩,⟨Z1179,(R Z5021 u79 79),Z1179,Z1179⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨Z3465,(R Z6929 u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z557 4),(R Z4609 u60 60),(R Z7737 u31 31),(R u4 Z557 4)⟩,⟨(R Z1444 u90 90),(R Z5266 u62 62),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6382,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3713,Z7069,Z3713,Z3713⟩⟩,⟨⟨(R Z729 u31 31),(R Z4776 u78 78),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u65 Z1700 65),(R Z5500 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),Z6732,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R (R Z3986 u78 78) u90 90),(R Z7182 u104 104),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4190 u90 90),Z7393,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z4930 u48 48) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R (R Z5769 u48 48) u106 106),Z1995,Z1995⟩,⟨(R Z3100 u128 128),(R Z6848 u31 31),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4416 u62 62),(R (R Z7620 u104 104) u111 111),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R (R Z5044 u60 60) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2275,Z6154,Z2275,Z2275⟩,⟨Z3530,Z6974,Z3530,Z3530⟩⟩,⟨⟨Z599,(R Z4654 u48 48),(R Z7772 u31 31),Z599⟩,⟨Z1485,(R (R Z5356 u48 48) u90 90),Z1485,Z1485⟩,⟨Z2600,Z6506,Z2600,Z2600⟩,⟨Z3756,Z7087,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z4801 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R Z5559 u48 48),Z1771,Z1771⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6752,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R (R Z4024 u48 48) u78 78),Z7230,(R (R Z4024 u48 48) u78 78),(R (R Z4024 u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u79 79),(R Z7284 u111 111),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4849 u78 78) u106 106),Z935,Z935⟩,⟨(R u4 Z1838 4),(R Z5666 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2930 121),(R Z6776 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z228,(R Z4283 u90 90),Z7434,Z228⟩,⟨Z1116,(R Z4970 u79 79),Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R (R Z5844 u48 48) u60 60),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨Z461,Z4520,(R Z7674 u104 104),Z461⟩,⟨Z1368,(R (R Z5150 u48 48) u106 106),Z1368,Z1368⟩,⟨Z2346,Z6276,Z2346,Z2346⟩,⟨Z3591,(R Z7010 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z660,(R (R Z4740 u78 78) u79 79),Z660,Z660⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5390 u48 48) u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6610,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3835,Z7124,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4109 u60 60) u79 79),Z7332,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4871 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),(R Z5708 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2946,Z6808,Z2946,Z2946⟩⟩,⟨⟨Z295,(R Z4358 u60 60),(R Z7471 u111 111),Z295⟩,⟨Z1160,(R (R Z5005 u48 48) u79 79),Z1160,Z1160⟩,⟨Z2194,Z6030,Z2194,Z2194⟩,⟨Z3420,Z6910,Z3420,Z3420⟩⟩,⟨⟨Z529,(R (R Z4562 u48 48) u106 106),Z7708,Z529⟩,⟨Z1391,(R Z5185 u62 62),Z1391,Z1391⟩,⟨(R u63 Z2413 63),Z6330,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3677,Z7053,Z3677,Z3677⟩⟩,⟨⟨Z678,(R Z4760 u78 78),Z678,Z678⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5466 u48 48) u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u53 Z2725 53),Z6714,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3886,(R Z7159 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4150 u106 106),(R Z7362 u31 31),(R u4 Z157 4)⟩,⟨Z1023,(R Z4907 u79 79),Z1023,Z1023⟩,⟨Z1957,(R (R Z5736 u48 48) u62 62),Z1957,Z1957⟩,⟨(R u121 Z3028 121),Z6832,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4394 u48 48),(R Z7575 u111 111),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),(R (R Z5026 u60 60) u79 79),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨Z3471,Z6936,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z564 4),Z4625,(R Z7745 u111 111),(R u4 Z564 4)⟩,⟨Z1464,Z5280,Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3722,(R Z7073 u31 31),Z3722,Z3722⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4781 u60 60) u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1720,Z5527,Z1720,Z1720⟩,⟨(R u117 Z2751 117),Z6736,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3994 u78 78),Z7191,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4214 u106 106),Z7401,(R u68 Z173 68)⟩,⟨Z1087,(R (R Z4940 u79 79) u90 90),Z1087,Z1087⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5781 u62 62) u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6853 u31 31) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4474 u106 106),(R Z7643 u31 31),(R u1 Z392 1)⟩,⟨Z1290,(R (R (R Z5054 u60 60) u62 62) u79 79),Z1290,Z1290⟩,⟨Z2287,Z6194,Z2287,Z2287⟩,⟨Z3539,(R Z6983 u31 31),Z3539,Z3539⟩⟩,⟨⟨Z615,(R (R Z4666 u48 48) u62 62),(R (R Z7779 u31 31) u111 111),Z615⟩,⟨Z1496,(R (R Z5363 u90 90) u106 106),Z1496,Z1496⟩,⟨(R Z2608 u118 118),(R Z6524 u111 111),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3780,Z7097,Z3780,Z3780⟩⟩,⟨⟨Z879,(R (R Z4811 u62 62) u78 78),Z879,Z879⟩,⟨Z1787,(R Z5567 u48 48),Z1787,Z1787⟩,⟨(R u117 Z2845 117),Z6756,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4029 u78 78),(R Z7239 u31 31),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4040 u60 60) u78 78),(R Z7251 u104 104),(R u1 Z13 1)⟩,⟨Z890,(R Z4821 u78 78),Z890,Z890⟩,⟨Z1814,(R Z5578 u60 60),Z1814,Z1814⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),(R Z6761 u111 111),(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4241 u60 60),Z7412,(R u1 Z186 1)⟩,⟨Z1097,(R (R (R Z4945 u48 48) u79 79) u90 90),Z1097,Z1097⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5796 u48 48),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6864,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4488 u48 48),(R Z7649 u111 111),(R u65 Z422 65)⟩,⟨Z1305,(R (R Z5086 u62 62) u90 90),Z1305,Z1305⟩,⟨Z2299,Z6218,Z2299,Z2299⟩,⟨Z3563,Z6994,Z3563,Z3563⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4686 u62 62),(R Z7797 u104 104),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R (R Z5371 u62 62) u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2639,Z6550,Z2639,Z2639⟩,⟨Z3787,Z7108,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4084 u79 79) u106 106),Z7297,(R u65 Z31 65)⟩,⟨Z958,(R (R Z4856 u60 60) u78 78),Z958,Z958⟩,⟨(R u68 Z1860 68),(R Z5673 u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2935 121),(R Z6784 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z250,(R (R Z4301 u60 60) u90 90),(R Z7441 u111 111),Z250⟩,⟨(R Z1127 u118 118),(R Z4991 u79 79),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2147,Z5970,Z2147,Z2147⟩,⟨Z3359,Z6891,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4529,(R Z7688 u31 31),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1374,Z5157,Z1374,Z1374⟩,⟨Z2357,Z6294,Z2357,Z2357⟩,⟨Z3613,(R Z7028 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z665,(R (R Z4745 u78 78) u79 79),Z665,Z665⟩,⟨Z1590,(R (R (R Z5401 u48 48) u62 62) u90 90),Z1590,Z1590⟩,⟨(R u120 Z2703 120),Z6634,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3854,Z7132,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4116 u62 62) u79 79),Z7343,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4881 u62 62) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R (R Z5715 u62 62) u106 106),Z1924,Z1924⟩,⟨(R u121 Z2974 121),Z6818,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z317,Z4376,Z7502,Z317⟩,⟨Z1167,(R (R Z5012 u79 79) u106 106),Z1167,Z1167⟩,⟨Z2212,Z6044,Z2212,Z2212⟩,⟨Z3428,Z6921,Z3428,Z3428⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4578 u60 60) u106 106),(R (R Z7720 u104 104) u111 111),(R Z544 u79 79)⟩,⟨(R u32 Z1405 32),Z5249,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u63 Z2418 63),Z6342,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3690,(R Z7059 u31 31),Z3690,Z3690⟩⟩,⟨⟨Z712,(R (R Z4766 u62 62) u78 78),Z712,Z712⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5476,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u53 Z2732 53),(R Z6722 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨(R (R Z3974 u78 78) u79 79),Z7173,(R (R Z3974 u78 78) u79 79),(R (R Z3974 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4165,(R Z7374 u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4914 u48 48) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5758 u60 60) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3086,(R Z6839 u31 31),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z352 4),Z4401,(R Z7588 u31 31),(R u4 Z352 4)⟩,⟨(R u120 Z1224 120),(R (R Z5033 u60 60) u79 79),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2264 u48 48),Z6126,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3496,(R Z6943 u111 111),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z581 68),(R Z4638 u60 60),(R Z7751 u111 111),(R u68 Z581 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5333 u48 48) u90 90),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6470 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3732,(R Z7079 u111 111),Z3732,Z3732⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1750,(R (R Z5544 u48 48) u106 106),Z1750,Z1750⟩,⟨Z2806,(R Z6742 u104 104),Z2806,Z2806⟩,⟨(R (R Z4010 u78 78) u106 106),Z7198,(R (R Z4010 u78 78) u106 106),(R (R Z4010 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4044 u62 62) u78 78),Z7255,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R (R Z4839 u78 78) u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1825 4),Z5654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2918 57),Z6768,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4248 u62 62),(R Z7420 u111 111),(R u65 Z208 65)⟩,⟨Z1102,(R Z4954 u79 79),Z1102,Z1102⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5814 u60 60) u62 62),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z6870 u104 104),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4501 u60 60),Z7660,(R u65 Z430 65)⟩,⟨Z1312,Z5129,Z1312,Z1312⟩,⟨(R Z2320 u61 61),Z6236,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3570,(R Z6998 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4702 u62 62),(R Z7812 u111 111),Z653⟩,⟨Z1506,(R (R (R Z5379 u60 60) u90 90) u106 106),Z1506,Z1506⟩,⟨Z2649,(R Z6570 u31 31),Z2649,Z2649⟩,⟨Z3801,Z7114,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,(R Z4092 u79 79),Z7302,Z35⟩,⟨Z967,(R (R (R Z4861 u48 48) u78 78) u106 106),Z967,Z967⟩,⟨(R u53 Z1879 53),(R Z5678 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2939 121),Z6789,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z264,(R (R Z4308 u62 62) u90 90),(R Z7450 u111 111),Z264⟩,⟨Z1135,(R (R Z4995 u48 48) u79 79),Z1135,Z1135⟩,⟨Z2157,(R Z5994 u31 31),Z2157,Z2157⟩,⟨Z3380,(R Z6898 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z506,(R Z4545 u62 62),Z7693,Z506⟩,⟨Z1379,Z5166,Z1379,Z1379⟩,⟨Z2382,Z6310,Z2382,Z2382⟩,⟨Z3641,Z7041,Z3641,Z3641⟩⟩,⟨⟨Z669,(R Z4751 u78 78),Z669,Z669⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5444 u106 106),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2707,(R Z6658 u104 104),Z2707,Z2707⟩,⟨Z3875,(R (R Z7139 u31 31) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4129,Z7349,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4887 u48 48) u62 62) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z6823 u104 104),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z330,(R Z4384 u106 106),Z7512,Z330⟩,⟨Z1175,(R (R Z5016 u79 79) u106 106),Z1175,Z1175⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨Z3456,(R Z6926 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z551 4),(R Z4594 u48 48),(R Z7734 u31 31),(R u4 Z551 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5260,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2493,(R Z6366 u31 31),Z2493,Z2493⟩,⟨Z3707,Z7064,Z3707,Z3707⟩⟩,⟨⟨Z720,(R Z4773 u78 78),Z720,Z720⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),Z6727,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R Z3982 u78 78),(R Z7179 u31 31),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4178 u60 60),Z7388,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R (R Z4919 u62 62) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,(R (R Z5765 u60 60) u106 106),Z1982,Z1982⟩,⟨Z3094,Z6844,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z366 68),(R Z4412 u60 60),(R (R Z7599 u31 31) u104 104),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5039 u48 48) u60 60) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6142,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3503,(R Z6968 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z589 68),(R Z4650 u48 48),(R Z7760 u111 111),(R u68 Z589 68)⟩,⟨Z1478,(R Z5352 u90 90),Z1478,Z1478⟩,⟨Z2582,Z6496,Z2582,Z2582⟩,⟨Z3738,Z7084,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4793 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z5551,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6748,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,⟨(R Z4017 u78 78),(R Z7224 u111 111),(R Z4017 u78 78),(R Z4017 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4058 u79 79) u90 90),(R (R Z7262 u31 31) u111 111),(R u65 Z23 65)⟩,⟨Z922,(R Z4843 u78 78),Z922,Z922⟩,⟨(R u4 Z1834 4),(R Z5663 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2927 57),(R Z6773 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4274 u90 90) u106 106),(R Z7428 u104 104),(R u65 Z218 65)⟩,⟨Z1110,(R (R Z4964 u62 62) u79 79),Z1110,Z1110⟩,⟨(R u57 Z2089 57),(R (R Z5835 u60 60) u62 62),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,(R Z6875 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z453,(R Z4514 u106 106),(R Z7664 u111 111),Z453⟩,⟨Z1349,(R Z5146 u62 62),Z1349,Z1349⟩,⟨(R Z2342 u111 111),(R Z6260 u31 31),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3581,(R Z7005 u31 31),Z3581,Z3581⟩⟩,⟨⟨Z657,(R (R Z4733 u78 78) u79 79),(R Z7827 u111 111),Z657⟩,⟨(R u32 Z1514 32),(R Z5384 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2661,(R (R Z6592 u31 31) u111 111),Z2661,Z2661⟩,⟨Z3823,Z7120,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4101 u79 79),(R Z7323 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4868 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R (R Z5691 u48 48) u62 62),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2943 121),Z6796,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4334,(R (R Z7458 u31 31) u111 111),(R Z279 u78 78)⟩,⟨Z1156,(R (R Z5002 u79 79) u106 106),Z1156,Z1156⟩,⟨Z2161,Z6014,Z2161,Z2161⟩,⟨Z3386,Z6907,Z3386,Z3386⟩⟩,⟨⟨Z517,(R Z4554 u106 106),(R Z7701 u31 31),Z517⟩,⟨Z1388,(R (R Z5176 u48 48) u62 62),Z1388,Z1388⟩,⟨(R Z2398 u78 78),Z6318,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3671,Z7046,Z3671,Z3671⟩⟩,⟨⟨Z675,(R Z4757 u78 78),Z675,Z675⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5461 u60 60),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u53 Z2721 53),(R Z6678 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3883,Z7148,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4142,Z7357,(R u4 Z151 4)⟩,⟨(R u68 Z1013 68),(R (R Z4896 u62 62) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,(R Z5729 u60 60),Z1949,Z1949⟩,⟨(R u57 Z3014 57),Z6829,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4390,(R (R Z7536 u31 31) u111 111),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5022 u48 48) u79 79),Z1181,Z1181⟩,⟨(R Z2236 u111 111),(R Z6089 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3467,Z6932,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z560 4),(R Z4613 u62 62),(R (R Z7738 u31 31) u111 111),(R u4 Z560 4)⟩,⟨(R Z1445 u96 96),(R Z5269 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6406,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3715,Z7070,Z3715,Z3715⟩⟩,⟨⟨(R Z730 u31 31),(R (R Z4777 u48 48) u78 78),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u65 Z1703 65),(R (R Z5506 u60 60) u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2748 117),Z6733,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R (R Z3988 u78 78) u90 90),Z7184,(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4198,Z7398,(R u68 Z170 68)⟩,⟨Z1076,(R Z4932 u79 79),Z1076,Z1076⟩,⟨Z2003,(R (R (R Z5771 u48 48) u60 60) u106 106),Z2003,Z2003⟩,⟨(R Z3101 u128 128),(R (R Z6850 u31 31) u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z384 u104 104),Z4469,Z7633,(R Z384 u104 104)⟩,⟨(R u121 Z1277 121),(R (R Z5045 u62 62) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2276,(R Z6158 u111 111),Z2276,Z2276⟩,⟨Z3531,(R Z6976 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z602,(R Z4656 u48 48),(R (R Z7773 u31 31) u111 111),Z602⟩,⟨Z1487,(R Z5358 u90 90),Z1487,Z1487⟩,⟨Z2601,(R Z6510 u104 104),Z2601,Z2601⟩,⟨Z3763,Z7088,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4803 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5561,Z1773,Z1773⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6753,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨(R Z4025 u78 78),(R Z7232 u104 104),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u79 79),(R Z7287 u111 111),(R u65 Z27 65)⟩,⟨Z938,(R Z4850 u78 78),Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z5667 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2931 121),Z6780,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z243,(R (R Z4286 u48 48) u90 90),(R Z7435 u31 31),Z243⟩,⟨Z1119,(R (R Z4972 u48 48) u79 79),Z1119,Z1119⟩,⟨(R u121 Z2125 121),(R (R Z5845 u48 48) u62 62),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩,⟨⟨Z462,Z4522,(R (R Z7675 u104 104) u111 111),Z462⟩,⟨Z1369,(R Z5151 u106 106),Z1369,Z1369⟩,⟨(R Z2347 u111 111),Z6278,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3593,(R Z7013 u111 111),Z3593,Z3593⟩⟩,⟨⟨Z661,(R (R (R Z4741 u78 78) u79 79) u106 106),Z661,Z661⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5394 u60 60) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u120 Z2693 120),Z6614,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3837,(R Z7125 u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4110 u60 60) u79 79),Z7333,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4873 u60 60) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R Z5709 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2954 57),(R Z6809 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z301,(R Z4361 u62 62),(R Z7475 u104 104),Z301⟩,⟨Z1161,(R Z5006 u79 79),Z1161,Z1161⟩,⟨Z2196,Z6034,Z2196,Z2196⟩,⟨Z3422,Z6913,Z3422,Z3422⟩⟩,⟨⟨Z535,(R (R Z4564 u48 48) u106 106),(R Z7709 u111 111),Z535⟩,⟨Z1392,(R (R Z5205 u60 60) u90 90),Z1392,Z1392⟩,⟨Z2414,Z6334,Z2414,Z2414⟩,⟨Z3679,Z7055,Z3679,Z3679⟩⟩,⟨⟨Z706,(R (R Z4761 u48 48) u78 78),Z706,Z706⟩,⟨(R u32 Z1623 32),(R (R Z5470 u60 60) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2726 53),Z6716,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3903,(R (R Z7160 u104 104) u111 111),Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4154,(R (R Z7364 u31 31) u104 104),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4910 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R Z5745 u62 62),Z1959,Z1959⟩,⟨(R u121 Z3029 121),(R Z6833 u104 104),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4396 u48 48),Z7578,(R u4 Z345 4)⟩,⟨(R u120 Z1212 120),(R (R Z5027 u62 62) u79 79),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2240 u111 111),Z6106,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3489,(R Z6937 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z566 4),Z4626,Z7746,(R u4 Z566 4)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5295 u48 48) u60 60),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6452,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3725,Z7074,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4782 u62 62) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1723,(R Z5535 u48 48),Z1723,Z1723⟩,⟨(R (R u117 Z2752 117) u118 118),Z6737,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨(R Z4002 u78 78),Z7192,(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4222,(R Z7402 u31 31),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z4941 u79 79) u90 90),Z1088,Z1088⟩,⟨(R Z2026 u104 104),(R (R (R Z5786 u60 60) u62 62) u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6857 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4480,Z7645,(R u1 Z398 1)⟩,⟨Z1296,(R Z5074 u90 90),Z1296,Z1296⟩,⟨(R Z2290 u106 106),Z6196,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3540,Z6985,Z3540,Z3540⟩⟩,⟨⟨Z644,(R (R Z4668 u48 48) u62 62),(R (R (R Z7784 u31 31) u104 104) u111 111),Z644⟩,⟨Z1497,(R Z5364 u90 90),Z1497,Z1497⟩,⟨(R Z2611 u118 118),(R Z6536 u31 31),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3782,(R Z7098 u31 31),Z3782,Z3782⟩⟩,⟨⟨Z882,(R Z4814 u78 78),Z882,Z882⟩,⟨Z1802,(R (R Z5569 u48 48) u60 60),Z1802,Z1802⟩,⟨(R u117 Z2848 117),Z6757,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R Z4030 u78 78),(R Z7245 u111 111),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4041 u62 62) u78 78),Z7252,(R u1 Z14 1)⟩,⟨Z894,(R (R Z4823 u60 60) u78 78),Z894,Z894⟩,⟨Z1815,(R Z5579 u62 62),Z1815,Z1815⟩,⟨(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),Z6764,(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4242 u60 60),Z7413,(R u65 Z202 65)⟩,⟨Z1098,(R (R Z4946 u79 79) u90 90),Z1098,Z1098⟩,⟨(R Z2052 u48 48),(R (R Z5799 u48 48) u60 60),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6865,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4489,(R Z7655 u31 31),(R u65 Z424 65)⟩,⟨Z1309,Z5107,Z1309,Z1309⟩,⟨(R Z2316 u61 61),(R Z6222 u111 111),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3566,(R Z6995 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4688 u62 62),(R Z7800 u111 111),(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1502 32),(R (R Z5373 u90 90) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2645,Z6554,Z2645,Z2645⟩,⟨Z3789,(R Z7109 u31 31),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4086 u79 79),(R Z7298 u31 31),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4857 u62 62) u78 78),Z961,Z961⟩,⟨(R u68 Z1864 68),Z5674,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2936 121),Z6785,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z251,(R (R Z4302 u60 60) u90 90),(R Z7444 u31 31),Z251⟩,⟨(R Z1128 u118 118),(R (R Z4992 u79 79) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2149,Z5974,Z2149,Z2149⟩,⟨Z3373,(R Z6892 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4530,Z7689,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2366,Z6302,Z2366,Z2366⟩,⟨Z3616,(R Z7031 u111 111),Z3616,Z3616⟩⟩,⟨⟨Z666,(R (R Z4746 u78 78) u79 79),Z666,Z666⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5405 u60 60) u90 90),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u120 Z2704 120),Z6638,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3861,Z7133,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4122,(R Z7344 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4883 u48 48) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,Z5717,Z1925,Z1925⟩,⟨(R u121 Z2977 121),Z6819,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z323,Z4380,(R Z7503 u31 31),Z323⟩,⟨Z1169,(R (R Z5013 u79 79) u106 106),Z1169,Z1169⟩,⟨Z2215,Z6054,Z2215,Z2215⟩,⟨Z3430,Z6922,Z3430,Z3430⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4581 u62 62) u106 106),Z7723,(R Z545 u79 79)⟩,⟨(R Z1418 u60 60),(R Z5256 u62 62),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2419,Z6358,Z2419,Z2419⟩,⟨Z3691,Z7060,Z3691,Z3691⟩⟩,⟨⟨Z714,(R (R Z4768 u78 78) u90 90),Z714,Z714⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R u53 Z2735 53),Z6723,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨(R (R Z3976 u78 78) u79 79),Z7176,(R (R Z3976 u78 78) u79 79),(R (R Z3976 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4166,Z7379,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z4915 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),(R (R Z5759 u62 62) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3087,Z6840,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z353 4),Z4403,(R Z7591 u104 104),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R Z5034 u62 62) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2265 u48 48) u60 60),Z6130,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3498,Z6949,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z583 68),(R Z4641 u62 62),(R (R Z7756 u104 104) u111 111),(R u68 Z583 68)⟩,⟨Z1474,(R Z5335 u90 90),Z1474,Z1474⟩,⟨Z2560,Z6474,Z2560,Z2560⟩,⟨Z3733,Z7080,Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R Z4790 u78 78) u90 90),Z811,Z811⟩,⟨(R Z1760 u106 106),(R Z5546 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6743,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,⟨(R (R Z4012 u78 78) u106 106),(R Z7199 u111 111),(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4050 u79 79),(R Z7257 u31 31),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z4840 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1827 4),Z5655,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2920 57),Z6769,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4258 u90 90),Z7423,(R u65 Z212 65)⟩,⟨Z1104,(R (R Z4959 u48 48) u79 79),Z1104,Z1104⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5820 u48 48) u60 60),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3317,(R (R Z6871 u104 104) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4502 u60 60),(R Z7661 u104 104),(R u65 Z431 65)⟩,⟨Z1313,Z5139,Z1313,Z1313⟩,⟨(R Z2321 u61 61),Z6254,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R Z7001 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z654,(R Z4704 u62 62),(R Z7819 u104 104),Z654⟩,⟨Z1508,(R (R (R Z5380 u62 62) u90 90) u106 106),Z1508,Z1508⟩,⟨Z2658,(R (R Z6578 u31 31) u104 104),Z2658,Z2658⟩,⟨Z3806,(R Z7115 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4094 u48 48) u79 79),Z7303,(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,(R (R Z4863 u78 78) u106 106),Z968,Z968⟩,⟨(R u53 Z1885 53),(R Z5684 u60 60),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2940 121),(R Z6790 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z270,Z4322,(R Z7453 u31 31),Z270⟩,⟨(R Z1151 u31 31),(R Z4997 u79 79),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2158,Z5998,Z2158,Z2158⟩,⟨Z3382,Z6901,Z3382,Z3382⟩⟩,⟨⟨Z512,(R Z4546 u62 62),(R Z7694 u111 111),Z512⟩,⟨Z1384,(R Z5169 u60 60),Z1384,Z1384⟩,⟨Z2388,Z6312,Z2388,Z2388⟩,⟨Z3645,Z7042,Z3645,Z3645⟩⟩,⟨⟨Z670,(R (R Z4752 u78 78) u90 90),Z670,Z670⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5445,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u120 Z2709 120),(R (R Z6662 u104 104) u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3880,(R Z7140 u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4130,(R Z7350 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4891 u60 60) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,(R Z5723 u62 62),Z1939,Z1939⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6824,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R Z332 u79 79),Z4387,Z7514,(R Z332 u79 79)⟩,⟨Z1177,(R (R (R Z5018 u60 60) u79 79) u106 106),Z1177,Z1177⟩,⟨Z2224,(R Z6078 u104 104),Z2224,Z2224⟩,⟨Z3458,Z6927,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z554 4),(R Z4596 u48 48),(R (R Z7735 u31 31) u104 104),(R u4 Z554 4)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5261 u48 48),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6370,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3710,(R Z7065 u111 111),Z3710,Z3710⟩⟩,⟨⟨Z723,(R (R Z4774 u78 78) u106 106),Z723,Z723⟩,⟨(R u65 Z1694 65),(R Z5496 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),(R Z6728 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R Z3984 u78 78),Z7180,(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4181 u62 62),(R Z7389 u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z4921 u79 79) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R (R Z5766 u62 62) u106 106),Z1984,Z1984⟩,⟨Z3098,(R Z6845 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z371 68),(R Z4413 u62 62),(R (R Z7602 u31 31) u111 111),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5040 u48 48) u62 62) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2273,(R Z6146 u104 104),Z2273,Z2273⟩,⟨Z3505,Z6972,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z590 68),(R Z4652 u48 48),(R Z7763 u111 111),(R u68 Z590 68)⟩,⟨Z1479,(R (R Z5353 u90 90) u106 106),Z1479,Z1479⟩,⟨Z2584,(R Z6498 u31 31),Z2584,Z2584⟩,⟨Z3739,Z7085,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4796 u60 60) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z5554,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6749,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,⟨(R Z4018 u78 78),Z7228,(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4066 u79 79),(R Z7275 u111 111),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4846 u60 60) u78 78),Z924,Z924⟩,⟨(R u4 Z1836 4),(R Z5664 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2928 57),Z6774,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4281 u90 90),Z7430,(R u65 Z219 65)⟩,⟨Z1113,(R Z4968 u79 79),Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R (R Z5840 u48 48) u60 60),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z6876,Z3339,Z3339⟩⟩,⟨⟨Z456,Z4517,(R Z7670 u111 111),Z456⟩,⟨(R Z1363 u31 31),(R Z5148 u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2344 u111 111),Z6262,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3586,(R (R Z7006 u31 31) u111 111),Z3586,Z3586⟩⟩,⟨⟨Z658,(R (R Z4734 u78 78) u79 79),(R (R Z7834 u104 104) u111 111),Z658⟩,⟨Z1517,(R (R Z5387 u60 60) u90 90),Z1517,Z1517⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3830,(R Z7122 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4102 u79 79),Z7328,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4869 u48 48) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5700 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2944 121),Z6802,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4337,(R Z7462 u104 104),(R Z280 u78 78)⟩,⟨Z1157,(R Z5003 u79 79),Z1157,Z1157⟩,⟨Z2162,(R Z6018 u111 111),Z2162,Z2162⟩,⟨Z3413,(R Z6908 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z518,(R Z4557 u106 106),(R (R Z7702 u31 31) u111 111),Z518⟩,⟨Z1389,(R Z5180 u60 60),Z1389,Z1389⟩,⟨(R (R Z2399 u78 78) u106 106),Z6322,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3674,Z7049,Z3674,Z3674⟩⟩,⟨⟨Z676,(R (R Z4758 u78 78) u106 106),Z676,Z676⟩,⟨(R u32 Z1620 32),(R Z5462 u62 62),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2722 53),(R Z6690 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3884,Z7154,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4146,Z7358,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4901 u60 60) u62 62) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1950,(R Z5730 u62 62),Z1950,Z1950⟩,⟨(R u57 Z3015 57),(R Z6830 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4391,Z7568,(R u4 Z339 4)⟩,⟨Z1182,(R Z5023 u79 79),Z1182,Z1182⟩,⟨(R Z2237 u111 111),(R Z6090 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3469,Z6933,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z561 4),(R Z4616 u62 62),(R Z7742 u104 104),(R u4 Z561 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5270 u48 48) u106 106),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6414 u31 31),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3719,Z7071,Z3719,Z3719⟩⟩,⟨⟨Z758,(R Z4778 u78 78),Z758,Z758⟩,⟨Z1706,(R Z5522 u106 106),Z1706,Z1706⟩,⟨(R u117 Z2749 117),Z6734,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3990 u78 78),(R Z7185 u111 111),(R Z3990 u78 78),(R Z3990 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4206,Z7399,(R u68 Z171 68)⟩,⟨Z1077,(R (R Z4934 u60 60) u79 79),Z1077,Z1077⟩,⟨Z2016,(R (R (R Z5772 u48 48) u62 62) u106 106),Z2016,Z2016⟩,⟨(R Z3103 u128 128),(R Z6851 u31 31),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z387,Z4470,(R Z7634 u31 31),Z387⟩,⟨(R u121 Z1279 121),(R (R Z5048 u60 60) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,Z6170,Z2278,Z2278⟩,⟨Z3534,(R Z6979 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z603,(R (R Z4662 u48 48) u60 60),(R (R Z7776 u31 31) u104 104),Z603⟩,⟨Z1490,(R (R Z5360 u60 60) u90 90),Z1490,Z1490⟩,⟨Z2602,Z6514,Z2602,Z2602⟩,⟨Z3775,(R Z7092 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z859,(R (R Z4806 u48 48) u78 78),Z859,Z859⟩,⟨Z1779,(R Z5563 u60 60),Z1779,Z1779⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6754,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R Z4026 u78 78),(R Z7235 u111 111),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4078 u79 79),Z7294,(R u65 Z28 65)⟩,⟨Z940,(R Z4851 u78 78),Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z5669 u60 60) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z244,(R (R Z4288 u48 48) u90 90),Z7436,Z244⟩,⟨(R Z1124 u118 118),(R Z4974 u79 79),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R (R (R Z5850 u48 48) u60 60) u62 62),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩,⟨⟨Z464,Z4524,Z7678,Z464⟩,⟨Z1370,(R Z5152 u106 106),Z1370,Z1370⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3594,Z7018,Z3594,Z3594⟩⟩,⟨⟨Z662,(R (R Z4742 u78 78) u79 79),Z662,Z662⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5397 u48 48) u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2694,(R Z6618 u111 111),Z2694,Z2694⟩,⟨Z3839,(R Z7128 u31 31),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4113 u62 62) u79 79),(R Z7334 u31 31),Z88⟩,⟨(R u4 Z984 4),(R (R Z4874 u62 62) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R (R Z5710 u48 48) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2955 57),Z6810,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z302,(R Z4362 u62 62),(R (R Z7476 u104 104) u111 111),Z302⟩,⟨Z1163,(R Z5007 u79 79),Z1163,Z1163⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z3424,(R Z6914 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z540 u79 79),(R Z4566 u106 106),(R Z7712 u104 104),(R Z540 u79 79)⟩,⟨Z1393,(R Z5220 u62 62),Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z6336,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3684,Z7056,Z3684,Z3684⟩⟩,⟨⟨Z707,(R Z4762 u78 78),Z707,Z707⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5471 u62 62) u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u53 Z2728 53),Z6719,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3907,Z7163,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4157,(R Z7366 u31 31),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),(R (R Z4911 u79 79) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R (R Z5750 u60 60) u62 62),Z1968,Z1968⟩,⟨(R u121 Z3039 121),Z6834,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4397,(R Z7579 u31 31),(R u4 Z346 4)⟩,⟨(R u120 Z1215 120),(R (R Z5029 u48 48) u79 79),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2241 u111 111),Z6110,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3491,Z6938,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z574 68),Z4629,(R Z7748 u104 104),(R u68 Z574 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5296 u48 48) u62 62),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6456,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3726,(R Z7076 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4785 u78 78) u90 90),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,Z5537,Z1729,Z1729⟩,⟨(R u53 Z2759 53),Z6738,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z4004 u78 78),(R Z7193 u31 31),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨Z175,(R Z4226 u48 48),Z7403,Z175⟩,⟨Z1090,(R (R (R Z4942 u79 79) u90 90) u106 106),Z1090,Z1090⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5789 u48 48),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6859,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4481,(R Z7646 u104 104),(R u65 Z415 65)⟩,⟨Z1299,(R (R Z5081 u48 48) u90 90),Z1299,Z1299⟩,⟨(R Z2292 u106 106),Z6202,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3543,(R Z6986 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z645,(R Z4681 u60 60),(R Z7787 u31 31),Z645⟩,⟨Z1498,(R Z5365 u90 90),Z1498,Z1498⟩,⟨Z2623,Z6538,Z2623,Z2623⟩,⟨Z3783,Z7099,Z3783,Z3783⟩⟩,⟨⟨Z885,(R (R Z4816 u78 78) u106 106),Z885,Z885⟩,⟨Z1803,(R (R Z5570 u48 48) u62 62),Z1803,Z1803⟩,⟨(R u120 Z2892 120),(R Z6758 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨(R (R Z4037 u60 60) u78 78),(R Z7248 u31 31),(R (R Z4037 u60 60) u78 78),(R (R Z4037 u60 60) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28734 ok28734)
