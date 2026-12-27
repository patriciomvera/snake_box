import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 108862389141536) (lf 90117)) (node (lf 15503515811) (lf 125351036878876) (lf 15503515811) (lf 15503515811)) (node (lf 6107521091) (lf 126459138850916) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243941) (lf 104463000387596) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3457383) (lf 107763951239216) (lf 1646761)) (node (lf 105015105904783) (lf 1080959575597105196) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 1022407285298987028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 107761669537806) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 102263507337260) (lf 127556637229126) (lf 1204243)) (node (lf 1405154423310975000) (lf 8043744282121173909550) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 1022435873675477028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 999903580813508628) (lf 2007267) (lf 2007267))) (node (node (lf 981886983751221386) (lf 14630469637) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 131953878499386) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 6493893502061884063756) (lf 123160269373654) (lf 123160269373654)) (node (lf 139104664395965) (lf 990882088310046746) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204359) (lf 3227973) (lf 8560081973902582349860) (lf 1204359)) (node (lf 12416524455) (lf 981896874993221660) (lf 12416524455) (lf 12416524455)) (node (lf 12248998395249496195084) (lf 9150621008329054142554) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404841) (lf 5682272792713718054926) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 999903583229427768) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 1135009369000722476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 1022408384944848918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 82473304375316) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182728842672787832836) (lf 102263507337268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834533905444192282) (lf 1080966172666970164) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048137830297584074776) (lf 1044959919931719728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 8559982887014198624278) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128795) (lf 16643981317) (lf 4228128795) (lf 4228128795)) (node (lf 918844288368394372) (lf 117661435084876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 8559955859918876213260) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 8560136011600552755226) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3211601) (lf 104464611000356) (lf 1220741)) (node (lf 12550758539) (lf 15033171996) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022401787203895308) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 990876589946519566) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 114361826410556) (lf 81605370723237347941498886)) (node (lf 1466515) (lf 981902372551442476) (lf 1466515) (lf 1466515)) (node (lf 132506252353681) (lf 846761398985261082) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 8560009907512451268628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 138547525812276) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 16107044916) (lf 68723570860061) (lf 68723570860061)) (node (lf 190221619183690) (lf 12617277500) (lf 190221619183690) (lf 190221619183690)) (node (lf 16712130775) (lf 7305658333195195957270) (lf 16712130775) (lf 16712130775))) (node (node (lf 123156108083344) (lf 1080989263955099748) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023044291) (lf 9298194953222417596492) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 14899429402) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3490139) (lf 103365233573926) (lf 598057)) (node (lf 34637904994319) (lf 1035951066443415580) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 1022399588314824718) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958059) (lf 91268994875406) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 117656804573212) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 12819259559) (lf 8043618181331607306286) (lf 12819259559) (lf 12819259559)) (node (lf 14698569875) (lf 1022420480244023328) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 6936804515414115024916) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 13691314252) (lf 14563877013) (lf 14563877013)) (node (lf 12819341497) (lf 1117024657037197364) (lf 12819341497) (lf 12819341497)) (node (lf 9224371956382669815962) (lf 124809469624400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 114359276273686) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1026913085091496068) (lf 123151745122332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 125358687682646) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 999900283083882528) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 118757993938976) (lf 548871)) (node (lf 2751782949) (lf 138546787024924) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 136354877866086) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243913) (lf 999913475881435148) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812045835) (lf 3391851) (lf 999913478297354288) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 112155286732844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 1022421578950361108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 108861181181966) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 1089580) (lf 14765654096) (lf 10403094675)) (node (lf 1515689) (lf 9298140893534214635566) (lf 1515689) (lf 1515689)) (node (lf 8191327264458147414166) (lf 1022413883576811558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 990906277163565076) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 15033171975) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 8855419042361449857082) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 990869992742436876) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 7969786158045244817434) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335435) (lf 3211591) (lf 990893084097576996) (lf 1335435)) (node (lf 15637749925) (lf 1080976068271767580) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531337228) (lf 8855464099248444571744) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789388489) (lf 7231799294908138962958) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217707533) (lf 3187075) (lf 118759604551736) (lf 42334217707533)) (node (lf 132503030849705) (lf 13825065004) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 1022431474689376278) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 7674539170375017906196) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 425989) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 1026932871938015284) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509721) (lf 1022420481854636088) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980582645) (lf 7010483406417541988374) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127759) (lf 16912523388) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878649892996) (lf 126457528238156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 6789095450437302304780) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293449) (lf 999903581216161818) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3424599) (lf 999913477492047908) (lf 188423)) (node (lf 33538393350181) (lf 16643981340) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629901) (lf 1022418279878557708) (lf 130306960629901) (lf 130306960629901)) (node (lf 909355) (lf 7010483402019495477262) (lf 909355) (lf 909355))) (node (node (lf 113811198697611) (lf 1089543) (lf 14899707964) (lf 113811198697611)) (node (lf 33538930286629) (lf 1117012562409111596) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 1022431474957811738) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488242360368) (lf 7010501419716539875348) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797333) (lf 12483338298) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 1008926169741606964) (lf 68723570745373) (lf 68723570745373)) (node (lf 1558295504352788506) (lf 1022431477373730878) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2023639) (lf 101165136543766) (lf 2023639) (lf 2023639))) (node (node (lf 12013838499) (lf 1080990363466727526) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 123159127523406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 87970325725196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 999889287967440928) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253511) (lf 3408225) (lf 6936804530807277813808) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1080989262411497500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 1022413881966198798) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 7305739393590442262542) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 126450682527751) (lf 8560262135479863541828) (lf 5436219409)) (node (lf 16577454247) (lf 7600977388355065577518) (lf 16577454247) (lf 16577454247)) (node (lf 12618104419557713788998) (lf 1022435873407041568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958563) (lf 990893083023835156) (lf 958563) (lf 958563))) (node (node (lf 7969822190145161576596) (lf 1080976068271767557) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308705) (lf 112162668904506) (lf 12819308705) (lf 12819308705)) (node (lf 139103322218701) (lf 124809469689944) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531562716496056) (lf 14899396630) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1368103) (lf 138546786959388) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 138552827412566) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 999900281741705228) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 999902482107170848) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 127554087092256) (lf 548883)) (node (lf 3288670245) (lf 981886979388424220) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 138555109113976) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 14765096972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3375473) (lf 122060556075056) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 131948911951916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 124809334915092) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399366860) (lf 118756785979406) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013723795) (lf 131950321729580) (lf 14765719640) (lf 12013723795)) (node (lf 16711622825) (lf 9298194936729743179822) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 1022431475763118118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 14765162516) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 15435874309) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 6493920523659648335884) (lf 193520556703776) (lf 193520556703776)) (node (lf 210014640652350) (lf 7969822186842263846938) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7969840206738331500580) (lf 1597603)) (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 9298240002412830916708) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 999881590177972238) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 7231979464182001549372) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 14362001452) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 1044959918186889238) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 8559982885914686996500) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 117653515960325) (lf 5838675991) (lf 5838675991)) (node (lf 9224218816401005428890) (lf 13825065012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 1022435875017654328) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 1288063580436119574) (lf 1080981567373705302) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 98531217785703672605851654) (lf 8855401037858544992332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013430876934635680) (lf 990876589812301836) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 7969885237237047148570) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3227993) (lf 1044956070835716132) (lf 1237127)) (node (lf 33538124849165) (lf 1035945568885194780) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 999887087736193038) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 102258473926661) (lf 990906279982137406) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 1135033558256893996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 138003608715290) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 990882087907393556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 1080966172666970117) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1026943867054456884) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1022431477910601798) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164312) (lf 7674701301061115166742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29140078338083) (lf 1135043453861691399) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 138552290541646) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 990882087370522636) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391773) (lf 8560036935707285307424) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1253509) (lf 3375461) (lf 7969840213335401267248) (lf 1253509)) (node (lf 105015240155303) (lf 1117019159478976540) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 124809334865934) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194661) (lf 103363622961166) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 136348368306204) (lf 14899773508) (lf 14026940559)) (node (lf 1107989974287270054) (lf 8265069182209072152622) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881991) (lf 15235022880) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 7674692292762348781588) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 13825531982) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685025441) (lf 113262180548666) (lf 12685025441) (lf 12685025441)) (node (lf 1135030266232520908) (lf 1859804) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056379) (lf 7231844337501482516506) (lf 2056379) (lf 2056379))) (node (node (lf 10847144904496058220550) (lf 1080959575597105180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 131956025983066) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 990895281510252556) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 990896382364074016) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7010555471708161441828) (lf 1204357)) (node (lf 7046832169) (lf 1135009369000722460) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 7010429358823966933006) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3482023) (lf 7010609525898806263864) (lf 11476787339)) (node (lf 62125695688745) (lf 12482723884) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 16845537300) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 127552879132686) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 927837189810274350) (lf 15571075176) (lf 7748434236364146507923)) (node (lf 11584834534455804051498) (lf 12482723892) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769417) (lf 1022425978875985968) (lf 66526963769417) (lf 66526963769417)) (node (lf 9224480056518695862450) (lf 7010456384819777716246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478020867438799962124) (lf 16107044869) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681079912863791333380) (lf 8412643151291691417676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 7674512144379207122956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 7010609509406131847194) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3490125) (lf 7674701308757696561188) (lf 172037)) (node (lf 11745452195) (lf 1117005965339246620) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 9298276037806919712880) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 6125012664882062114830) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112159649513604) (lf 3539325) (lf 104466221613116) (lf 112159649513604)) (node (lf 3959857203) (lf 15435874348) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 1022407285701640218) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7674566191972782178324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 125351036878855) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 14630469684) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117012018962432152) (lf 1022424880169648188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 974951) (lf 87970996813846) (lf 974951) (lf 974951))) (node (node (lf 6509830161) (lf 1035953267547095140) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 8855464088253328293964) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892579) (lf 6051252709085342334988) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 114359544709146) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3359067) (lf 96768163708966) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1035947767908483100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 124809469067276) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 7305649321597894688782) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 229381) (lf 118760007204926) (lf 2214731791)) (node (lf 12819308711) (lf 918829986595897390) (lf 12819308711) (lf 12819308711)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 6789194534027151147028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393367) (lf 927853682484691020) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 1117018059967332404) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675210) (lf 1044959921408114758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 104463671476246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528894341157) (lf 113254932512796) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 9298239990318203011150) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 7674638245168773726220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 999895885037305888) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384593) (lf 3506533) (lf 990896383437815856) (lf 1384593)) (node (lf 131404458762415) (lf 1135043453861691420) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491847) (lf 15234875406) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501029) (lf 8560145012202737745934) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3490021381) (lf 118760544075846) (lf 11879587985)) (node (lf 1107989973884518550) (lf 125356003328046) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 8560136008302017871892) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 1035941173053407310) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222612640) (lf 119859250413626) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025195727) (lf 2056414) (lf 123710025195727) (lf 123710025195727)) (node (lf 208915598835772) (lf 999887088541499418) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 127005338443943) (lf 113254932578332) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7674701295563557027852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 990899680899006496) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 990906277968871456) (lf 155653)) (node (lf 15503581351) (lf 126450682724380) (lf 15503581351) (lf 15503581351)) (node (lf 13893214411) (lf 131956697071716) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 990900779068473356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3506535) (lf 999907980739133488) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 1116988373152940076) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1022413882368851988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 7969885230639977381902) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 112155286667269) (lf 999917878491414608) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 9150548926545760272430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 124809335046180) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 104463537258516) (lf 2007251) (lf 2007251))) (node (node (lf 981886983751221386) (lf 14630821978) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 136351925076026) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 7010402336126691033100) (lf 123160269373646) (lf 123160269373646)) (node (lf 139104127525053) (lf 999889287564787738) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3260741) (lf 96768029491236) (lf 1335431)) (node (lf 15637749927) (lf 1008918473160097820) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 9298239996915272777818) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915977) (lf 5903633721598635327502) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3408249) (lf 104465953177656) (lf 1155085)) (node (lf 11216124826914795094032) (lf 13690830892) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858317001) (lf 1022413882503069718) (lf 114912858317001) (lf 114912858317001)) (node (lf 909391) (lf 5903651739295679725588) (lf 909391) (lf 909391))) (node (node (lf 10182836929063844724740) (lf 112155286732805) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 1135009369000722484) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900407449987383320) (lf 11811971120) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389566565) (lf 84672461881366) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214780943) (lf 16644087928) (lf 2214780943) (lf 2214780943)) (node (lf 8412634141899923931268) (lf 119860458373196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 81373255860236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 103364428267546) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3244369) (lf 999906880422182948) (lf 1351813)) (node (lf 837765199679471754) (lf 15301640220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629957) (lf 1022405085738827788) (lf 130306960629957) (lf 130306960629957)) (node (lf 892971) (lf 999883789201260558) (lf 892971) (lf 892971))) (node (node (lf 96216999387275) (lf 3473791) (lf 990910677894496316) (lf 96216999387275)) (node (lf 12550824099) (lf 1117010363385823276) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 1022420479841370138) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 87970862596116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 918836583665713157) (lf 2214797335) (lf 2214797335)) (node (lf 33538661785629) (lf 16643981364) (lf 33538661785629) (lf 33538661785629)) (node (lf 190221619183642) (lf 15235252284) (lf 190221619183642) (lf 190221619183642)) (node (lf 2040055) (lf 7010555464011580047382) (lf 2040055) (lf 2040055))) (node (node (lf 2617548835) (lf 1117018060839911524) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 9298276018015710412876) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 7969714092754625363980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 127553684439066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 104464745218086) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1080987063388209180) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 1022401787338113038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859787) (lf 7010555459613533536270) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 125351036682245) (lf 108864805060676) (lf 5435957261)) (node (lf 12819259543) (lf 8855274920576303972398) (lf 12819259543) (lf 12819259543)) (node (lf 981902380672499858) (lf 1022421579755667488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367650955440) (lf 7010591491709087449108) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416458905) (lf 981896878013235276) (lf 12416458905) (lf 12416458905)) (node (lf 12819341489) (lf 1135039055815114804) (lf 12819341489) (lf 12819341489)) (node (lf 123709890977997) (lf 1044959922079203408) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933496) (lf 118757322850326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1026913085091496068) (lf 126450682658844) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 126458199326806) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 96766418878476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 8560118000500578123808) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 122060555943968) (lf 155659)) (node (lf 3288670247) (lf 918836583665713180) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 138553901154406) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 114358605185036) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3457387) (lf 114361021104176) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 113254932578348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1022425976996937748) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 990906276760911886) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 360455) (lf 14899871824) (lf 12013707411)) (node (lf 1515673) (lf 8855446057362144362542) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061571222) (lf 1022421580158320678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 114359142055956) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 5682263784414951669772) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548160517701820) (lf 999895884634652698) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3227975) (lf 999900283352317988) (lf 1597579)) (node (lf 12416589993) (lf 1117004865827602460) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 9298185957018279116896) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 7305586271203111387150) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217805837) (lf 3219847) (lf 1044956072177893432) (lf 42334217805837)) (node (lf 11879702673) (lf 981897974504865836) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 1022435872735952918) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 7969687075554907602964) (lf 16175194319) (lf 16175194319))) (node (node (lf 10000416900) (lf 1089588) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029098) (lf 1035940071326974004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 1022421581366280248) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 7231844335302459260950) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228079639) (lf 1026938371845161046) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 6936669403027247153164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 8560145018799807512602) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3490135) (lf 114360215797796) (lf 319495)) (node (lf 26941055082509) (lf 16912449564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 846753702403866636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 7231844330904412749838) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 3489890309) (lf 127555966140476) (lf 783705509597364358)) (node (lf 33538930286613) (lf 1135030259721961516) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 1022435873004388378) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 7231862348601457147924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410069) (lf 1008908577555300357) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1035947767908483124) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350227) (lf 124809469476926) (lf 122610379350227) (lf 122610379350227)) (node (lf 2039929) (lf 990895282181341206) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 1135039056419192944) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 125358150811726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134706081112293) (lf 6936714439023520940044) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277079) (lf 90170691190816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3473761) (lf 990893084902883376) (lf 1384583)) (node (lf 97318524510375) (lf 1117018059967332380) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967751) (lf 1022425976594284558) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 101164599672846) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 126452897726492) (lf 118760409858116) (lf 9731956877)) (node (lf 16577454231) (lf 112161863598126) (lf 16577454231) (lf 16577454231)) (node (lf 12618104419007622332438) (lf 124809335013408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958547) (lf 999900282278576148) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1080976069815566412) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 8043699252721969889338) (lf 12819243169) (lf 12819243169)) (node (lf 1135030266232520908) (lf 1044959922616074328) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121530463204868280) (lf 127553416003606) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628003282983) (lf 927837185984806940) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 123159932829786) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 101164465455116) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 8560136014899087638560) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 999890387747520548) (lf 548899)) (node (lf 3825541157) (lf 1026922976333217820) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 8855419057754612645974) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 14899314700) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3408241) (lf 14765391920) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 136347495333932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 124809469132820) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 122060555796494) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 136348368306220) (lf 14899937368) (lf 14161207443)) (node (lf 16711622809) (lf 9298239972726016966702) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 14899380244) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 15436128358) (lf 33537319477269) (lf 33537319477269)) (node (lf 55530505150531) (lf 9298239979323086733370) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212121) (lf 6789068428839538032652) (lf 123710025212121) (lf 123710025212121)) (node (lf 25636552766) (lf 990893083426488346) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 990895283120865316) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1026933971449659420) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 9298276031209849946212) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 8559964868217642598414) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112709673787531) (lf 3441021) (lf 990896384243122236) (lf 112709673787531)) (node (lf 16174686353) (lf 14630469676) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 15234940950) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 84672327663636) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 119855693643828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227823600260169882) (lf 981897974504865844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 124809469427768) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 991351) (lf 990879889018322966) (lf 991351) (lf 991351))) (node (node (lf 1288063580436119566) (lf 1117010363385823237) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 98531217821732469624815622) (lf 8855419052257054507084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 999883789067042828) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 108861986488346) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3277145) (lf 14765293604) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1080981565829988380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 8560009904213916385294) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 102263507337244) (lf 999913479236878398) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 1135039055815114796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 1044959918455324698) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856721) (lf 8560027921910960783380) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 1135030259721961524) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 1022435875957178438) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 990896381692985366) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894275619) (lf 1135043454599921784) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 8855419053356566134862) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 999889286625263628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 91270202834976) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384581) (lf 3391845) (lf 999902483180912688) (lf 1384581)) (node (lf 97318524477583) (lf 1135033558256893980) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 122055320952846) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 7674701296663068655630) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 136347495137287) (lf 114362497499206) (lf 10805715085)) (node (lf 1107989974287270038) (lf 9298086850338686091310) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804653084887) (lf 16845635616) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 7969840197942238478356) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 963883579015348302) (lf 6107389979) (lf 6107389979)) (node (lf 12416589985) (lf 8265069188806141919290) (lf 12416589985) (lf 12416589985)) (node (lf 138553297944780) (lf 2056412) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 7674566195271317061658) (lf 2072701) (lf 2072701))) (node (node (lf 10847144907794660253702) (lf 1116988373152940060) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564335817) (lf 136354072559706) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 999902480764993548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 999903581618815008) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7969786163542802956324) (lf 1335429)) (node (lf 7046897705) (lf 927853678659469340) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 9298239994716249522262) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 7969660050658608447502) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3424627) (lf 7674692312553558081592) (lf 13624270987)) (node (lf 62125695688721) (lf 1008908577555300396) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553310987325458780586000) (lf 1022401787874983958) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 5903633724897170210836) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 11678031918) (lf 29139004465171) (lf 29139004465171)) (node (lf 11584834534455804051482) (lf 981886979388424244) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769369) (lf 1022431476434206768) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007157) (lf 7231817313704694988822) (lf 2007157) (lf 2007157))) (node (node (lf 10478020865789331144716) (lf 16107217008) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 8855365009061525962828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025179297) (lf 7969660049559096819724) (lf 123710025179297) (lf 123710025179297)) (node (lf 3416479) (lf 7969840201240773361690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3408207) (lf 990896382632509476) (lf 303109)) (node (lf 12550791339) (lf 1135020364117164060) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 7010456380421731205134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112159850864772) (lf 3359103) (lf 107764756545596) (lf 112159850864772)) (node (lf 3557187603) (lf 16107044908) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 1022408385213284378) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 7969714097152671875092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 131948911951877) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 15033172020) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150593986187843141784) (lf 1022431477239513148) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 974935) (lf 999889287296352278) (lf 974935) (lf 974935))) (node (node (lf 10625756950164750401552) (lf 1035953267681312868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023060679) (lf 9150611993433217990732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 6493974566855176880140) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 118757591285786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3391835) (lf 7969822193439333613606) (lf 335889)) (node (lf 1433647) (lf 1080983764853276700) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1044959917515800588) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 999889286759481358) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 1089564) (lf 122060556189758) (lf 3288473615)) (node (lf 12819308695) (lf 981880382318608430) (lf 12819308695) (lf 12819308695)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587536) (lf 6936768486617095995412) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877015) (lf 13690830853) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 1080990361923141684) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 15235334214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 990899680227917846) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88253503491431971867082756) (lf 360476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 9298276019115222040654) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 7969786150348663422988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 96767761055776) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646737) (lf 3539301) (lf 999903582692556848) (lf 1646737)) (node (lf 131403519221903) (lf 927837185984806956) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 16845488142) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 104463134605326) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 8925904940) (lf 122060556255302) (lf 14027071633)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1022420480512458788) (lf 135804250415255) (lf 135804250415255)) (node (lf 13651122103079349665842) (lf 103364025614356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 119857170497674) (lf 1135020364855738446) (lf 119857170497674) (lf 119857170497674)) (node (lf 104466222547104) (lf 123157785346106) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025162959) (lf 15571116136) (lf 123710025162959) (lf 123710025162959)) (node (lf 208915598770236) (lf 8560009910810986151962) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15503532199) (lf 426012) (lf 15503532199) (lf 15503532199)) (node (lf 5302231115) (lf 131956428636256) (lf 5302231115) (lf 5302231115)) (node (lf 8781695141208057757862) (lf 7969849200743446724620) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260721) (lf 999906880153747488) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3211577) (lf 999913477223612448) (lf 548869)) (node (lf 8486285992611741450374) (lf 131948911951900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 136354743648356) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498665) (lf 999907978323214348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1138699) (lf 3342697) (lf 108863462883376) (lf 1138699)) (node (lf 131403384938639) (lf 1135002771930857516) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 1022418280415428628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 990900779202691086) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 112159112134700) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 1405189058262794264) (lf 9298122879135705120814) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804116066455) (lf 1044959919126413348) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 107762072190996) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 14630838362) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8855401027962940342330) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 7674485122781442850828) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548161054703836) (lf 90170288537626) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597575) (lf 3342661) (lf 7010591500505180471332) (lf 1597575)) (node (lf 11879653541) (lf 1026932871938015260) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 9298276025712291807322) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835915945) (lf 6493929531958414721038) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143932939) (lf 3424633) (lf 999907981276004408) (lf 42333143932939)) (node (lf 11216124826914660876304) (lf 981896874993221676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1022420479572934678) (lf 123709085573325) (lf 123709085573325)) (node (lf 909359) (lf 6789095454835348815892) (lf 909359) (lf 909359))) (node (node (lf 10182836931263069331460) (lf 112159112134708) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399648923) (lf 13690830900) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 15235153968) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 6493974572352735019030) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228128791) (lf 16643981319) (lf 4228128791) (lf 4228128791)) (node (lf 1026930679425286276) (lf 123158993305676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 82472767504396) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3260753) (lf 107763145932836) (lf 1613957)) (node (lf 26941055131685) (lf 15435874332) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1022407284762116108) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 84671925010446) (lf 909411) (lf 909411))) (node (node (lf 113809185431691) (lf 3506559) (lf 118759872987196) (lf 113809185431691)) (node (lf 12550824083) (lf 1008926169741606956) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1022425977399590938) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 6493992585651732906004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 918836587491065914) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 16912449588) (lf 68723570810925) (lf 68723570810925)) (node (lf 190221619118106) (lf 16845865020) (lf 190221619118106) (lf 190221619118106)) (node (lf 16577781975) (lf 96767089967126) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1117018059967332359) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 117661569302606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 990879888347234316) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 6936714450018637217824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1106053) (lf 3318163) (lf 14765309990) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1135030259721961500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022405085873045518) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 7674638246268285353998) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 125353251864604) (lf 7969930296323065118788) (lf 3288604689)) (node (lf 12013854871) (lf 9150422825756193669166) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1022425977802244128) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 7674674278363839266836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563942553) (lf 1026932871938015237) (lf 14563942553) (lf 14563942553)) (node (lf 12819341473) (lf 1135043453861691444) (lf 12819341473) (lf 12819341473)) (node (lf 139103322218715) (lf 15235416144) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521802424) (lf 122060555862038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125355399856260) (lf 131948911886364) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 6936804511016068513804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 101165807632416) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 14765260832) (lf 548875)) (node (lf 3825541159) (lf 927843783054671900) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 136355548954736) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 118756651761676) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3539307) (lf 990910677089189936) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 426028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1022431474555158548) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 114358739402766) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 125351036813317) (lf 127557308317776) (lf 14161191059)) (node (lf 2039993) (lf 9298167915131978907694) (lf 2039993) (lf 2039993)) (node (lf 9076770979996205891734) (lf 1022424878693253158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 118757188632596) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025429) (lf 15301640197) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 5903624713299868942348) (lf 193520556769360) (lf 193520556769360)) (node (lf 9335178535360133824700) (lf 96767358402586) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3260743) (lf 7010609514903689986084) (lf 1335443)) (node (lf 15637815465) (lf 13825064988) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 9150621013826612281444) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899561) (lf 7674521152677973508110) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 14765457464) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 1080977167783411756) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 124809334931478) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194287) (lf 990876590349172756) (lf 16175194287) (lf 16175194287))) (node (node (lf 10201768068) (lf 425991) (lf 10201768068) (lf 10201768068)) (node (lf 9224227824150620029082) (lf 1080976068271767604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 1022425979412856888) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 7305631311597431685142) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228079631) (lf 1035945571099918422) (lf 4228079631) (lf 4228079631)) (node (lf 56630687948871) (lf 136353133035596) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714698912) (lf 7674539165976971395084) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178765) (lf 104463939911706) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3178841) (lf 118758262374436) (lf 581639)) (node (lf 33538393350157) (lf 981902372551442460) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 1022420478901846028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 7674566188674247294990) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 8925904924) (lf 990899682912272446) (lf 927820697673220230)) (node (lf 31339638464533) (lf 1080989262411497516) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 124809334964250) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 7674584206371291693076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 1026922976333217797) (lf 5972893717) (lf 5972893717)) (node (lf 16912982202) (lf 1080983764853276724) (lf 16912982202) (lf 16912982202)) (node (lf 122610379350219) (lf 1044959920871243838) (lf 122610379350219) (lf 122610379350219)) (node (lf 66528440164409) (lf 999902481436082198) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8338730055520019054755) (lf 1135043453861691397) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 131955220676686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 7010501415318493364236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 6789149504627947126816) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3490145) (lf 999900284157624368) (lf 1646727)) (node (lf 105015240155307) (lf 1135032458745249820) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 1022431474152505358) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 990895281644470286) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 131948911755269) (lf 122060556238916) (lf 10805715087)) (node (lf 16577257623) (lf 8265060175009817395246) (lf 16577257623) (lf 16577257623)) (node (lf 122610110882003) (lf 124809469231136) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 101165002326036) (lf 958515) (lf 958515))) (node (node (lf 3959660571) (lf 13825064965) (lf 3959660571) (lf 3959660571)) (node (lf 12685090993) (lf 8265060181606887161914) (lf 12685090993) (lf 12685090993)) (node (lf 123160135155916) (lf 15235481688) (lf 123160135155916) (lf 123160135155916)) (node (lf 2072827) (lf 6936696432321592819738) (lf 2072827) (lf 2072827))) (node (node (lf 10846892702916925472774) (lf 11677319196) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 125358956118106) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 7010609501709550452748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 103364830920736) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 6789194542823244169252) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1080966172666970140) (lf 7046766629) (lf 7046766629)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3441009) (lf 14899609648) (lf 13624254603)) (node (lf 1450033) (lf 138546787024940) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1044959918052671508) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 14765113358) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 138547391594540) (lf 1818844) (lf 12013756563)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 15235072038) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 127553281785876) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 15435874311) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505183301) (lf 9298276008120105762874) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 6936642381429482881036) (lf 123710025212113) (lf 123710025212113)) (node (lf 25636487230) (lf 999900282681229338) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1089541) (lf 3440973) (lf 999902482375606308) (lf 1089541)) (node (lf 3959791659) (lf 1035941170838618140) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 9298240003512342544486) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063144) (lf 82472901722126) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 79174300680324) (lf 3473789) (lf 999903583497863228) (lf 79174300680324)) (node (lf 1080961229026295952) (lf 15033172012) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 16845553686) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317645164718) (lf 6789122476433113088020) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268893331) (lf 125351036878853) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 1135020364117164084) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1044959920468590648) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 999887088273063958) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 8412724216084984234060) (lf 118210990497987) (lf 118210990497987)) (node (lf 843875) (lf 8559982881516640485388) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 7969930273233320935450) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3293529) (lf 14899511332) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1117010363385823260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 87970459942926) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 112159246352412) (lf 114361960628286) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1135043453861691436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586627) (lf 15234973722) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856689) (lf 90169885884436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 1035953265466703924) (lf 516155) (lf 516155)) (node (lf 122610245066907) (lf 124809335324742) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466033208) (lf 999903580947726358) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 29140078370853) (lf 3490021404) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 9150566958536455831630) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 90169349013516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 7010555469509138186272) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646725) (lf 3424613) (lf 8560136023695180660784) (lf 1646725)) (node (lf 131403519221927) (lf 1117024657037197340) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 124809469083662) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194637) (lf 990896381156114446) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 136348502523932) (lf 990910678565584966) (lf 11879456909)) (node (lf 1107986675349635222) (lf 119858445107246) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881943) (lf 1022408385884373028) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 990895282047123476) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 1026933971449659397) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295642878112) (lf 8855364999165921312826) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 138553499295948) (lf 127558584352872) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 7969714100451206758426) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 11342766243) (lf 1135002771930857500) (lf 11342766243) (lf 11342766243)) (node (lf 15638077641) (lf 138553095848026) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 8560136003903971360780) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 8560145022098342395936) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 990888686051000356) (lf 1597573)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 9298276023513268551766) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 990873291411587086) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3473779) (lf 103366441533496) (lf 11476885643)) (node (lf 62125695672361) (lf 1080966172666970156) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 1022405086409916438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 909415) (lf 6789077440436839301140) (lf 909415) (lf 909415))) (node (node (lf 29139004497941) (lf 1116988373152940039) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834534455803985946) (lf 1008908577555300404) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691792317210438467608) (lf 1022435874480783408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389599349) (lf 990876590483390486) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813719) (lf 16107044871) (lf 2214813719) (lf 2214813719)) (node (lf 125907840311491) (lf 9150512914241415659596) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 990873291277369356) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 990895282449776666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3457359) (lf 999903581887250468) (lf 565253)) (node (lf 11745452171) (lf 14362001436) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 1022398488668962828) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 7231817309306648477710) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 3383707) (lf 990900782289698876) (lf 1171471)) (node (lf 1532083) (lf 16643981356) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 1022413882771505178) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 990879888884105236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963853893275631750) (lf 131950321729588) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064438813) (lf 15301640244) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867454455960) (lf 124809335242812) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986798679) (lf 90170020102166) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813465) (lf 1080989263820882020) (lf 15100813465) (lf 15100813465)) (node (lf 118211393151171) (lf 9298185946023162839116) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859747) (lf 6789122472035066576908) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 122060555894810) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3440987) (lf 999900283486535718) (lf 598033)) (node (lf 34637904994343) (lf 1117012562409111580) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 15234859020) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056431) (lf 90169483231246) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 229383) (lf 14765506622) (lf 5435957263)) (node (lf 12416508055) (lf 1135002771930906670) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 7969786154746709934100) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 13691297868) (lf 10805780629) (lf 10805780629)) (node (lf 1564847) (lf 1117019159478976564) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029609626) (lf 1022435876628267088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 107762206408726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125905424130211) (lf 117653515894812) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028805) (lf 119861129461846) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 990888684440387596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 7969822190140798730272) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384601) (lf 3408231) (lf 104465416306736) (lf 1384601)) (node (lf 105015105904807) (lf 11677319212) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491791) (lf 1022401787740766228) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 7305793436785970806798) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 9060122668) (lf 14765572166) (lf 14027202705)) (node (lf 66524279119913) (lf 136351119769646) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631447) (lf 1022421580024102948) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 7969849205141493235732) (lf 2023669) (lf 2023669))) (node (node (lf 119859250946194) (lf 14362001415) (lf 119859250946194) (lf 119859250946194)) (node (lf 104465954111648) (lf 125356808634426) (lf 104465954111648) (lf 104465954111648)) (node (lf 122610245099727) (lf 5903597691702104670220) (lf 122610245099727) (lf 122610245099727)) (node (lf 1711436585663037500) (lf 87971265249306) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11745419427) (lf 119852807651356) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 136354475212896) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 990896381021896716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 107762877497376) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 114359947362336) (lf 90119)) (node (lf 1384489) (lf 136347495333916) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 131956831289446) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642343) (lf 990906276626694156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3359083) (lf 990906279042613296) (lf 1006739467)) (node (lf 131404458745999) (lf 102258474123308) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 1022420479438716948) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 8560181040999756775438) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 360453) (lf 122060556337232) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 9150566940944269787182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 15235055652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 990900779605344276) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 15033171973) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 9150548933142830039098) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 7969633027961332547596) (lf 122610177982670) (lf 122610177982670)) (node (lf 1139548161054703804) (lf 7010510430214329516058) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7674674287159932289060) (lf 1204363)) (node (lf 12416524453) (lf 1035940071326973980) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 8486529217773582450784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803301) (lf 7010438366023221690382) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3449251) (lf 999913478834225208) (lf 42333143965709)) (node (lf 11879702697) (lf 1080976068271767596) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 1022425977131155478) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 6936669407425293664276) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 112159246352436) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 963882476215304244) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 16845766704) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852564533) (lf 6789122477532624715798) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128783) (lf 16912449541) (lf 4228128783) (lf 4228128783)) (node (lf 1026932878448541828) (lf 125358016593996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 5903651734897633214476) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 990896381961420826) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3342673) (lf 999907979933827108) (lf 122887)) (node (lf 26941055131661) (lf 16107044892) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1022408384273760268) (lf 130305886822541) (lf 130305886822541)) (node (lf 909387) (lf 6493974567954688507918) (lf 909387) (lf 909387))) (node (node (lf 113811198713999) (lf 3539327) (lf 14765490236) (lf 113811198713999)) (node (lf 31339638579237) (lf 1080983764853276716) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 936833391532834842) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 6936714443421567451156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 12482723845) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 981902372551442484) (lf 68723570810909) (lf 68723570810909)) (node (lf 1558295504352788506) (lf 1022425979815510078) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2023655) (lf 999900282412793878) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 1135032459349426276) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 119860592590926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 999887087601975308) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 7969732118148251156512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187975) (lf 3375457) (lf 1044957170481561638) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1035953265466703900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 1022408384407977998) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 96766553096206) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 125353386082332) (lf 8560226106682844512324) (lf 5436088337)) (node (lf 12819161239) (lf 9297996778346138517550) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 1022431475360464928) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 7969822183543728963604) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 1035940073541779532) (lf 14564139161) (lf 14564139161)) (node (lf 12819308721) (lf 7600977394952135344186) (lf 12819308721) (lf 12819308721)) (node (lf 139103053766861) (lf 124809335472216) (lf 139103053766861) (lf 139103053766861)) (node (lf 9187586568371679461560) (lf 14765178902) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125355601207428) (lf 136347495268380) (lf 125355601207428) (lf 125355601207428)) (node (lf 14027399367) (lf 136353804124246) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 990893082486964236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326247) (lf 990895282852429856) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 14899478560) (lf 286739)) (node (lf 7046766631) (lf 12482723868) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 122060555780108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3285391) (lf 118759067680816) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 123151745187884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 999917874062229518) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 125353251864620) (lf 122060556402776) (lf 10403111059)) (node (lf 16711622825) (lf 8855473078959908634670) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1022425978204897318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 122060555845652) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 15301910628) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 9298167921729048674362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769312) (lf 6051198665889813790732) (lf 193520556769312) (lf 193520556769312)) (node (lf 25636552814) (lf 6936804518712649908250) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7674692301558441803812) (lf 1597587)) (node (lf 15637881001) (lf 981897974504865820) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 9298194966416557129828) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 990874390923231246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 14899675192) (lf 81000833945388945089052676)) (node (lf 132503030849681) (lf 1135020364117164076) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 124809469149206) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 999883789603913748) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1105972) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1135019264605519924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 1022431476971077688) (lf 136904298930377) (lf 136904298930377)) (node (lf 138555110105316) (lf 7674566193072293806102) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 4228046863) (lf 1080981565829988357) (lf 4228046863) (lf 4228046863)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976446263456) (lf 7969687071156861091852) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 107762474844186) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3211609) (lf 122060555976740) (lf 1171591)) (node (lf 59926672416781) (lf 1008923970718318620) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 1022421578413490188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 990879888481452046) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 7600842263877932630150) (lf 9060122652) (lf 990900782423916606) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1117019159478976556) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 124809469181978) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 7969732111551181389844) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 1135026961187029044) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 15235317828) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 103364159832086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 1135043454465704056) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 136353267253326) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 7969732107153134878732) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375389) (lf 7305658338692754096160) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187973) (lf 3514795) (lf 101166881374256) (lf 1187973)) (node (lf 97318524510351) (lf 1080990361923141660) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606508239) (lf 1022435872199081998) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941613) (lf 999902480899211278) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 131950321729564) (lf 14765555780) (lf 11879456911)) (node (lf 855785096216887446) (lf 9298077843139431333934) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441748119) (lf 1044959918857977888) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 7010609506107596963860) (lf 974947) (lf 974947))) (node (node (lf 6107144219) (lf 13825064967) (lf 6107144219) (lf 6107144219)) (node (lf 12685090977) (lf 8855355991966666555450) (lf 12685090977) (lf 12685090977)) (node (lf 138553499295962) (lf 15235530972) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056411) (lf 7010483408616565243930) (lf 2056411) (lf 2056411))) (node (node (lf 88859811084653856798556166) (lf 1008901980485435420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 126458467762266) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 7969840193544191967244) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506477) (lf 7674701306558673305632) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 6936768495413189017636) (lf 1138821)) (node (lf 3825606697) (lf 1116994970222805020) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 9298140915524447191126) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 6124985643284297842702) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 3457393) (lf 127555160834096) (lf 10403045515)) (node (lf 62125695688749) (lf 918836583665713196) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 15234924564) (lf 62128917192777) (lf 62128917192777)) (node (lf 925807) (lf 14899331086) (lf 925807) (lf 925807))) (node (node (lf 14161240211) (lf 95666437521454) (lf 15571058792) (lf 14161240211)) (node (lf 34638710399003) (lf 918836583665713204) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 1022418282294476848) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 5903651740395191353366) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 15436144742) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953832472922519257092) (lf 113263388508236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065)) (node (lf 210014640652350) (lf 101165404979226) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 106501) (lf 3457357) (lf 103365099356196) (lf 106501)) (node (lf 3959808043) (lf 1080977167783411740) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 9298276032309361573990) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 5903651735997144842254) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918813498284261508) (lf 3506557) (lf 8560145037491505184828) (lf 918813498284261508)) (node (lf 1466419) (lf 15301640236) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1022405086678351898) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 6936696429023057936404) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 125353251864628) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504365) (lf 14362001460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454570648) (lf 15235219512) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 8560009908611962896406) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830173) (lf 1135024762902249558) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 8486529206778466173004) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876195) (lf 84671790792716) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 990906277566218266) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335879) (lf 3342681) (lf 127554355527716) (lf 335879)) (node (lf 90673421238059478307651596) (lf 1135024762163740700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 124809334849548) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 7010501416418004992014) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 113258757996572) (lf 999917877283455038) (lf 1140973581)) (node (lf 12416606359) (lf 837765192095268910) (lf 12416606359) (lf 12416606359)) (node (lf 6107586579) (lf 16845586458) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 7010510426915794632724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 1135009369739460666) (lf 10805780631) (lf 10805780631)) (node (lf 516143) (lf 1080989262411497524) (lf 516143) (lf 516143)) (node (lf 122610245001371) (lf 124809469542470) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 8560145016600784257046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 55528894308389) (lf 112155286667292) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 8412724217184495861838) (lf 7047028807) (lf 7047028807)) (node (lf 134706081079461) (lf 7010510422517748121612) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253521) (lf 3457381) (lf 103365904662576) (lf 1253521)) (node (lf 105015240155279) (lf 1135039055815114780) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439694991) (lf 1044959917650018318) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194605) (lf 999903580410855438) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 138547525812252) (lf 999917877820325958) (lf 14026940557)) (node (lf 1107989974287171734) (lf 123156980039726) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804250415303) (lf 1022413883442593828) (lf 135804250415303) (lf 135804250415303)) (node (lf 811059) (lf 999902481301864468) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 1026933973798649934) (lf 120409073868939) (lf 120409073868939)) (node (lf 104466222612656) (lf 117660227125306) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025195735) (lf 1859806) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436585663037500) (lf 990879889286758426) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11745435815) (lf 112155286732828) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 125359358771296) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 103363488743436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 104464342564896) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 999895885305741348) (lf 1138823)) (node (lf 11879653543) (lf 963882476215304220) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 8855464095949909688410) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 81373390077966) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 3252619) (lf 7674701319752812838968) (lf 13624369291)) (node (lf 62125695672337) (lf 1116994970222805036) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298454544) (lf 1022407285433204758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 7969669061156398088212) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 102258474123269) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11584825526706189451290) (lf 1026922976333217844) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900403601495359512) (lf 124809335144496) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131109) (lf 999883789738131478) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813711) (lf 16107233392) (lf 2214813711) (lf 2214813711)) (node (lf 125907840344261) (lf 9298086866831360507980) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 999880490532110348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 999902481704517658) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3490127) (lf 8560145024297365651492) (lf 1155205)) (node (lf 12550758563) (lf 14630469660) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1022399588180606988) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 7969687072256372719630) (lf 909421) (lf 909421))) (node (node (lf 5301985295) (lf 3408255) (lf 108864268189756) (lf 5301985295)) (node (lf 1466531) (lf 16912449580) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 1022418280818081818) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 999887088138846228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 138547391594548) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 15435874356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 1044959920737026108) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 6789149499130388987926) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813457) (lf 1080989262411497479) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 9150621000632472748108) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 6936696424625011425292) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 14765211674) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3473755) (lf 101166210285606) (lf 335897)) (node (lf 26941189316623) (lf 1026943867054456860) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 1022398488803180558) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958091) (lf 7305658328797149446158) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 1105948) (lf 14899724350) (lf 2214731789)) (node (lf 16577405079) (lf 102266258800686) (lf 16577405079) (lf 16577405079)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 96766955749396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 13690830855) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 1135033558256894004) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 124809335406672) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 990906277297782806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 92370051022980) (lf 119852807585820) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973352521) (lf 123159664394326) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 999895883695128588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 990893083829141536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3424615) (lf 990899681972748336) (lf 1646745)) (node (lf 96218744414351) (lf 981880382318559276) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1022405086275698708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 990899679691046926) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252850316) (lf 102258474057733) (lf 14899789894) (lf 7674638256168252850316)) (node (lf 66524279119897) (lf 138550143057966) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 1022431475628900388) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 990896381558767636) (lf 2056437) (lf 2056437))) (node (node (lf 119859250946186) (lf 14362402902) (lf 119859250946186) (lf 119859250946186)) (node (lf 103366442483872) (lf 126456320278586) (lf 103366442483872) (lf 103366442483872)) (node (lf 1008928926708973774) (lf 6124958620587021942796) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 139104664527069) (lf 6936714446720102334490) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127005338427555) (lf 123151745187868) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 138553498501216) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 999903580276637708) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 990900780410650656) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p34558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1be46ff8dfe1c1c18687630c5e1d94946928f0a4e4a2a947c5351ae6164c6bc528d8dfe1c1c18687650a624a2e6b9876f0add4a2629187a780c61e9c4295283a5061e92943c4a1250b2144941c89f10854a060788082a4ff059c04148618e7613442a1886110de2054462831d02ff19243cb417d82fe009c0be527d85660ac40414549863a45dc2a451f585f20bc40878159027945de40b881b10c521668bb88589093229c42448878c9e1b0c8fa8886a4f721bc41f527981fa020a8c8c171232149de40d88169103226444051db8c9e476c4095275878617da45dc8bb101a49ce3c892718de60c62937d17b115949b63628295051549ae0b98544a4d31dc43c387050655499e0b78544a4cb4804336526386961e22930c8b110d1497e3918774a4bb0d24549525b8e721a743c7525981de033292bc6630e26157a92ac23b23fd480e1d685e48a6f14dc901514b84761dc41ad834b2295494e3438786a4a31a0c0559174a49f140417c51d9857a4762926c4a709054836201844aa2e30fc404151238ee2447c198912305860b1490647898ee21e243c5870522e1492e3d38062a23f1dc4335823f0482447a924c7db100f227c40352478ee20d2c3c54889817e3a5a41dc64f08c22224458883a90ab2154405c865101549162f986388f3f1e7c3f451cf8d2e473a921c6970f1d490635686e09117222c327522b881a48aa91fc6ad051548f62b287890e06156291dc73b0f2548263b8871705860b149048560a473137c019455b8ee2156c38b83328f371e6c45752378ee208ec1ad832ea46b08ec3365233a40e19b28e7c537240621643c7879f0dce473a45ec8bd10b1480e2a285430c8e480a918c07b00fe0702917c3c3223548b635586daa3e31a8c3ca486d817e39da29bc8bb117e1e7c3cd88ad10b614da3cec79d10d944ee3b8913aa383018c8e083068a6f15142a186410dd61dd2299c68123e1143e299807f0a6d1426287870b0a1148ae355866ca453103c2058032a44f1ce434e87908bd316d42f452258b721abc1e187450bf9488e111821d0bb548862dc85bd0409487e0de830b06f148763cf88870c9d486e32788ad117a221a90cc79d10c1485e33f92130eea4856456879f10b222ec8b4521387fe1a8c37386eb0f1e48462648540a41f22c442d520d88264822905c09f02ea48262088032a2b31dc415e9158a40f102420280328993132442d5205805e05ea43fc87f1181480e378878ea40316ec2de8032a3ff0d648fec771057a0cca8fdc73b0f1d20de44c8836a3f315a4347878aa3ef1b1445788b11125477689388908fe719dc8ee86c50fe647d645e8890a3e71a5c3c851f18ef647be45691ed8f3e22ec3c751eb8d1a19b28f4c5b70e5a1a2c2ed51e79fee479678181911c01478e11d828ea3c3471c45d51df857a0d2c8ec487f914e21fa8eec233052e0992896d12d0c9d47163cb91c504c9476e44c888aa3b3198432e9158a3af05c48b951d58ce61dd28e9c78f23a322ec3cf91cf915a1dd28e6c3ff0a81472e2a0842510b222f441951c990b2471e45e88ac8feb22643fa51c58fea226446151c3860a018c8e0c8090f4f223c3d351bf85821c6408982f2a37b0e141e351bb80a617b413a820483c3010c10e81e0a37313642ad51b7821a042c38c51b58e9204f2096c0410259446e3a3911aa36713b42798718a36307140ef41e1838a07821c5c0550716100c1e2447588ea0e2c1e251af8396090a31ac4750c6946b635791ab880619b2093c109024d46a610b8300a34f05e40bd8329234b155c33651a38212057c09351a1880e19b28cfc3e708d2132a8cec05507d6020a8cdd0110d82401a8ccc3671fb5465e1918178816b00fc05a519586d20dcc83e47df91561f7a000c00d000e000403183af0f42209e45488268efb1e7c456877ca327203440a879f0f3a22b443085430a8a1bac320877ca3230c7c8c7c6f90a8d46363b6868b0e5a1e1a8c5c3110626020a8c4c30d06ba0de28c3c3f501054616083812aa2a71dbc2bc9152a3070d548b19181a28a1e5a8bfc7eb106a44fc3268426a2fb01dc29a513189b21dbc898856108220f1a8bdc8bd101945e68ad858ca2ef22f443344c98f3622fa261c4c300f613228bac48d07f6109288ed11d0ac1203e40788150f361e7445f88610f1e191c2a2513f8d0644fa8b9c3530d4a08dc3ca9145063944e62d987270cfa44e28b8c659065545be2db85d8a2db1d2438c516b8ede101c2af51698d460ffc3c786f10a81459e3b79130a2cb1db434784070f1a1c0c2af516386aa05b48b0c33d046a0c728afc1730641457615e8718a2b7449c433515986b20caa8abc76d0f1145563b784d90afa454e2068558a2a31dbc26c857d081a15828a7c7250d020d143bb514d8ee2452e15e832aa2931e4c3ca86e70c7e1dda8a0c16d22821e7c45687790dce1bb43c991478636451645f91439162203a8a0c80d11760c6c3798792a27f02ac12c513d85720c6289dc2bd04760caa89cc1d90b9144de1f8863aa26b216442d879f0f3622b445f91338eea18fc3c75131881a13642b0512f8c9e22fc896c8b1111144ae38e867f0eed44a61c283e50e560e92893c8bd117544963ce88c4a247157c38b8330a24302ac0cc511f8abe447626f84e10065446e2dc86b1040617f231ac38b079918ce31980810c69) (ReplayFast.packedGroup 6 0x1dbc91e489d80aa44c244cc341228120fe2da883e912f1c2c96f488f832636aa446c5b5255d09c6029827091170af495e487386d24662437c091232d170e2d985c2823f00e408f45e58b6a17920edc03b03b50e6601e8398872f00f41cb439b807a0e6a058c037016102b601b80ac815f00dc0574133809204ca091c0390245030602380c083df012c0f741f1809607c20f6c04b03d9049601c812483e7012c0f94121807204821d8c04d07610ece02683b2875f01341d745e78b6a179a3e8c8b10fa1211645888729047223c41147b3911e1eca3fdc88f0ff520b644788449057223c4164821913e20823dfc89f0f7d206e44f882a8fe3206c3f8484b90de212a41cc86f10711f5643787d48fa721bc3e948859132222a43ac899112d219645388a49003229c4004825914e21d240cc8191049215e40c8884908f206442b48319032211a40fc81910611ff643287fc8fcb21943f247e190ca1f823f1c8ab103d005645480148f5722a43f146fb913a1bea327c88d0c9d018e3d580628f531ea403147a38f46018a3d0c7a100c54c76463879090b70d540b9831b0df20c7432686f30c921e4445f88b110b6151a2e2c5b30b89171e2d985c68b9316cc2e452ff809e4bfa978c5bb25e149660279258a57316e495c52eb894e4baa965c68925951bfe3b686fea4a71db492951b580a246d28ddc21f23754c6e07a80b4a44716dc91151bd80aa46f28fcc76d23f14c6635191faa3731dbc8dc463580aa18d223ac05508e9468e02091a2824f01040935317812202d2102c05304090f2602a83c8879b01541e643c780aa0f1a1e2c05507890f2e02a83ca8abb1dbc2ae43338ee20cca2b0c76f0ac115663b785588abf1dbc2af51658ace459205cc03f017107362de81cc871f16ec1c7412b808204aa067c04f019d034e02780d28bfb16e42fe51858082461209ec0510279034602780d08197013c06540cd809e033205bc03f016d02ee01f80ba8253010409445db8b6e176a2fdc5b90bf517e62dc85f88bef16e42fb41df8086077a0f3c04303cd078e02181e283cb010c0f243a3808a0e8a1d0c04507410e9e02283a6874b01141d243a9808a0ea2195c77106550cb63b8832c865f1dc419743318ee20cc22eec5b70bb9177e2db85de8f1b1db43c6478b8eda1e2a3c3c76d0f0d1e163b68784a603013c98045d98d0a176292bc76f24ad48860299220a25301148944799849a09246ea40158f32005298ac0e926270f4c24f531181960264987c09b0cd94c362a7817ca6173a640cf8fc2a6130f242dd838d0e31449638c811922494c1e3328241047e1c64982c4db09ba00ca981cfed2182162c86251258cca4492952c14d007a4a92892c6630142480241fc69d0bcd1e5e35184610f2e449441f530181e2119c97fc09b01994bf611d835f051d4b562dc820325a94bee33e81d904a549d63a086ab0b72187493a52f980aa1422350c6a10e721e5a831ce7b04be418a974c13925d14bde77681851f2d1dae3a0850b0e061d923b4c7690dfa1daa97ad2a90b614bce6fe8eff03223fc2978c3e907de0e3a954c52f25514bbe0c281911b614bb60ad81590ec94bae355840309094ba62968508a5cf4a6c016810f040a0be27b8cf0f0322383a187c7430c620c3c3b14f2b9f923afc1668fe09c97392c79581a91ee14b967bb8f330352393a96dc01f004205ea965c6ab094e1b82946c6ab09661b8248bc6ab0c5e12b436d4817902e206c9654065a24e21c200ec065002e01bc038801d055a1ab43708917061a0d749734917855a1ab411d835b051e0c341be81c1095e033200ec9a9003a01142ec928d25b6245c49b89210cf21c8c11b835325c94b6e4d4801d251a4b6a973c34d06ed4b6e186834d25b549860ec9040915f4984457528da51a24841a28900a5cb1a9445d480d8296470a3cfc79f10194b7e38184ef0ec900760328073003601d400e807125bd0b462d988710ffe171416885ff05f61d8a971c7230cf21dda970c5b925a94b7e3a1830d057a0d6495e82f32442081430e86a90db61da42fb84f90a6a12bc1e247ed91321fb296ec7050ec54b6e020804325b340dc77d82cd21394b5e0c58cb6a27b08dc89e52d58c3a1cfc95c52d39d864b466e4818b1ef94b3e35584af0dc14b3630e91c78d521b7285bc1d9204542c6268854291771ddc8e388ba9edb3db485b483d913220f27b6c5c1216136fe6d58dbf03163db26d5c185032236aa3bec77d10194b2e4639226a5930ab41ae830d06f921de168880390ee226440152c790ea229c3f552c58cc21b82961c57b0b5d4b061048d12a5474a8c03152bf8d5612bc36d52bd861a0d6417852bb894e1b6a95cc6a90bf14ade3a085270ec14ad635682ad0db94ace18687430ec517662db872b0c4e1762958c89910ed4abe34e85e48f4b227c3d28062893f127c941d28300c54ab643a88a711654aae0ac808284e309c41025291a5264a443b247c791521f1a954c53101054a460b19290a54b4a9409092a7909e1ef645587bc95370cec54d52a587b6148a951c7af0f452146428889f25431f6c0dd529f8a624a762608082a537014402982f8a5331c9c44dc8a711361bea94bc89f10a11ede45487b6a52b0c343b2484190821ebe45587aea5270594948c0f901054a3e028805305e94a3619f833b11f54a2e07d80828e0f)) (q (ReplayFast.packedGroup 6 0x50749e8543d8ee20af48b6543b82c204b2a1cc1650a6a01ec0e05437858a0cc29e8cc0f14a6153ca0c833527a21de4456912723fe08ec9fb8afaa86b153ca0c543381e602eaa18c0ed01a150be35782010bf950b6357866ca85702440bd5429812e05eaa13c0eb0175294e5298bf0a84b1d1c10188aaa8471a943c84e4983523922a10c6590661507e3cd914ea83b0d2ca0c541b8e3a1de2a0cc2bd06b20cb2213c3fd084d50569259414a82f1ccc3c9541590a6147aa09c5171819504610182f890832104058540f8cfe1deaa06c10f0279502e88e8205005205eaa04c6f10c8e1502a03c233276d4fee46288b70f2a1e4c31f93e18dce1dd29ebc173277d4f0e0e783910bbd2b3639993d894a7294c56653bf90c6486493b88c527f5477e03b812894a7294c8ef93c30a86151437886471702291c5a0833926ad477e52991dea6b7216c5c051dfa786218c93b91df26b62e049d7c33910b54d6e90c88c510c649dc9fd8a14a3bf4864462886324ee4fec5904a53a3be164c2cb856914a64f84a03857b275d294e1a5918d10be1fb49df93cb0f0e1bf4382835922b20cb49ad837b046222ac14a81e914a6300c55d940b1681294e52989f10e760d5c8e2c6a523894f2e1a5865922b14efe1a5918d10be20f43fa87ed0a7e15ec9df94090dfa1c0c3828359065a0cac9ad837b0462090414a817b2796043c28683ab281a1a0c9eb80ab04ae0d0c5a053d7946e27c435193d6a81b28a45dc8b2d28170d0c97d540986961db415e83590e924a6c196832b04824c1c00c817aa80f150c2a0816f07fa28a2a02c6af0e8a0f0c2fb53ef8e664ffa8efc53f0b0616041a5918d057a0d648ef832d06564d6c32c82410f0e1c0c394874927de05ec184810f223a0f0c2fb850d28070fdc31e53e383b21c9c2e24acd959a4f8c9f0857b148e4ebca00c16f0a854f869f0816f148d4ffe1ab8792a7fb05cc9fdc3550f2a1e4c32486f306414fde1ab93f4959b2b34431927727ee2e4c53b8b6310b54fe619d913ca7eb1a943ca4acda43222dc9f185930b2e303c56693b527ea1de2566c3590e860c343b2837927a21cac19a8acca7ef218c93b8a4717020d0442d4b918cf2216c5c853cba7960d5c5404acd959a1dda9fad3ab148d4fce1868378a7e30c343948764a7df0bcc1bc837702724fb607c81c0a7d70afc10253e986a208dc8af53e78c861dda9f2c173063d4f8e29f856e959b19e43408acca7c315141ff8bcca7bf0c9438c53dd899215129edd2290cd94f663ba91e10f254f5e05f8462a7ab1d1438c53918d5e4e429e9c08f00654f463928b40961f1a94587536f8e4a4dba9e7c3412326216a9e6c7450bf94f2e54093b71559472633f91c8a7931c949e3d1350a6d4f163a285f8a78705cc0b78a14a3631a9c8d853c184820cba9dfc3ff07fa2e6a9dec4430cd94eee0b983210c9a49aa9dcc3470e4a1de29dbc0bf0d4e099a9dac71d18194ece8bb8544a7631c7499a53af89a22f925b1d3af16c60ce45c953af868e0d0459053ad80f201f40e053aba7560d1c1a18ad2a7572d8c1a48a90a4cb05dc0ba832924c94ea63268546a74f139c87d53a580ee13329d1c16d06354e86191817ca73f1ef43d1539d8d1a0e929cdc2b9063d4e66359866c91330d5444c48af915e163a941d2830939474e399871d23a5497e33c925ea72f02640695395812602d298fc407263d4e4e45b81998fa606629c8c3c308fd44ce899858e87130e241d0538f86b64d6a8e9d1350a82190432391d2a71b45143c9538b8a2e163a899c86910ce1e6c8939132a713449c2a086470f1d4e1e2ff83ab0bed4e168f08776a7071ca439f861b0d164b9c2ed8311270307240ef537f8d2219b29bec38507894dee3bb926f06354de62b49344a6ef0fdc2fb5375833a3d629b9c23d01860a3a8b3c07f09b2459c1db85250a0e14249b8c10f23694dbe1a38776a6db06dc807536b872e206403153698d161cb43c25367a262120a9b2c68d073e45ba9a3c68b268d4d8e04b80caa6c31ca497383f70ec949ee3cd88a291071c7c301875290970ffc268887d1106483c93d884b0a8e118c0d484eaa6bf1ff43d4535d82be04a29adc23b06554d668e48544a6af0d548c0885aa6ab07641685353812e034a9a8d01120121d3c7f2534f8f521ff41515199a33244628e4d1c90eed4d363408776a697086c106883e90b306dc0b78858a69304cc3e387a0a68f1cb48b753458d1e1e129a1c09724b14d0604b80cca67f16843b4533d894a100c23f533b8eee472485844e98e7a230c27488c0911b0aac153808289d32204424888d09d24ce62ff85130ed144860db912090b3150c42c858ea66f15b43c253358cfe1dd2999c68f0ace1e12998c34b23194cbe20685650ab14cb607880d0a6571a3c3c353298a2e444a993c0fb03814c96278853aa6471344990c3fd0a814c7e2b18558a62b39540d28e34a627085c8e15311844a079a973c7290ec54b7e1168636a57b1ea43fe82a4a55f15dc26c8558a53f145c3a8523d846e0c82901c1a3201d47d607780d0a36308cc44244818cbe12028ccd0af0e9e444a8cbc3850791005600a87a085a31c9c1685191809a4c528a0c04d262544c60279310a23b0b049734dab897e4a7a458c3fd232122ae94d91f48fe70a5c3f948a98ede4472453c0432361229639e9202913f) (q (ReplayFast.packedGroup 6 0x1ffe8bd87fe997332fc65c82cd18f9329e0268049194d55d638487130b7216ec286850b08d20f1aab9cd7b1ada1d3c69b55718b6e16e4ab7ca6f0c0629a29d4d3a9063d55b6238946aaad716dc2dd83a4aad316e42dd84f10791559e46688cf010555966b68d650b1633c2ab1c4372ac30fb41d1528f8e121c54947555580825552aafc5b70b7229d65358a750c0229c2aaec15f0259556e2db85b9148e29143008a42aab30b4c4fd54a18b6e16e4036806b0c6d315e62b819119212986530860114c54d7e07b94a085434d7c150555781ee131266fc7090e2a16e42de807d02ce081417a4caf844e078a169ccdf19b20b3463f42bb9aae35a42738cae8237046c15d82d2a32311648c8555582120244900547f8b6e16e4984c07f00fa18da922c86324ee0c6a894c3ff0a893a4607e84ca9d031cb43c649c58d2e1ccc3c8493987d624e21c6c049071a38d23d3c7a70a39215618288550a3d26963288659051d24b60ad84f90a0b0fa429c438d8096398416e8e6b071a013474491851c3e24b4748815b09f20fa429c91290e561d6474081e10a0a3a62496d1851c3e012c73082dd1cd60e340258e61125a0b3472e81e10ba61cac74c874f134924e61119244923b1d3c2e089c490470e141d245f59046214a282ce5d059a170449c438d809639840268e8918f60e340ad84f907d214e402882ed05ca0b743b185f3261113fe2068484871b012c730804d1d1231ec63c838d09fe1414a3f438d9d22012c730804d1d120e342f985f51d320b9c16e82031cf639ac3a7835712390e360258e61009a3a2463d8c79071a0b9c17682dd237e04f21c6c07f07920e34176947e8beb17cc2fa8760aaa746d4a3f5551857a1d1c179554f83c6078411485f8aa9b0b0c11f832aaa97177c114916e95d3124c2488ae8aa933dfc6e5818b1d8d551e0b08126a9bb1c7ca6e554581f603f41bd50739be640d41259072aa8703d407e844eaa831a2425e80f308a154fe399915b0b1d54f60769362aa771b5c368866ca47319ac11f92390ab154e620385630ab9482638b9208aa6f19ac11f8241115154d61ac837caa671b8c1b98768aa63462c04186310ed1542ea858774a3db47b4450552f880e1562a96c1d920a954ae11381e6a3df1a8c8f7552986961e1aa93c6a90c3a1b6a8e4d1c926451b9693e86e38dca194437155258d1212e436d48a58b6a2292a91c1570279548638b854b0aaa447c199527ba4f61d42a8fd20122b948262b084132411547626c8506aa370cd4a8cd1ef0eed542ea8588acaa2f0f0c3a28506a5431e9495055158e864572a89c60d0ea1474633991d0aa230244197550f86964562a86c201006546b62dc91aca2bb1dc48ae550ba24e496aa84c5772371541e10282f0aa0b103423f54dba9b61712a81c577263d540607082a1015a1ebc3fb48958ea6219444a54ff8e8a17daa7ec6190d521b6aa7dc5290b5d1bee0ec86fb25621712a7cc85f0a8153de1b98764a9eb20e443c54f38452079aa78c3f1075153be1d69319118620f422f54ed8d2e19d424986c2a9d708d418c54e98bfe539e14a86c4a99f1a5c399860d299e1e42a72c4a52419538e1c88452a9b3536446154e18aee141aa6bc67329ae1dea449c8451125515ea2b88c0a9bf18342e294db0ea5537630685c2a9b7211445154d990ea1b12a6bc34914f95356392833b0eed456e8ad878ea9a747743c754d18bc6445aa67d1dd0d855336a63815b027a13bc17194c4a99718c400e8082a993130c26680f10911531e0888113298b1d643ab8718826f00b40138137288d076e16681daa9870f241e2838b2859530608981110e3152fe04780eb016952f6358828aa977040c09144558ca2197c227444d88aa195c2264435889210d433654b9858608fc19854b7823e0c0440587c2a96b0f441c1812129320e5aa59c15d025107be2f181eea3570e941d0868d23554f36287853d00fa4f3431d54b18cb219ac22854af805a00a40bc485187ea133436986cd0cd901860c8812080bf018402f805b10a214722e6c3f10d121732a56c75f292252ae3428638a953167c37047cd903e1f32243c383072d12062408486a94f162c88947b5872e20643da54a581fa1332a51c0770a75528621f84cca93f0fac1e5549d8ca2197c228549b957a145c558549990321f12a4bc1650a7552563609118a927020403c84ca873318041cc54918ebe18eaa47c3d70f4952363a386b1040617e2a45c42f088219b217bc213007601240a2924a85df0bdc38682ee8b9b17341d15489822a1c62a43c6af0e8e17e2a42c1030241520e2e981e2a903139429a42df85be0b5c38c547f85ca1c62a3ec7490a1551ee082818b024151e62348501078951de04880b6a8eb02740bd47e18fc21f0aa39c50f0c4e1332a38c2c1006551be04380c0a8db17441d2546b811e03ac0665273a24e45ec93954698e2a1c2417a5467a8c651964428813118649caa31c6ef0dee51863c8945fa28a0c62a2ec22503c5516e3a182f0a2e301148b84011a496018c3e5881f026600441d7545989b2142aa2bc8650ea55156393871f1685514e2688bf4a8a34ab42e1544f81b603647eb544d81ce0374723544b8e8e17f2a24c3df1ac5511e982850aa88b1c5c285519787ca465aa21c865118151061d2844aa87f456c2c853d18d021dea529ca530a9e) (ReplayFast.packedGroup 6 0x51e61f39478a8db0fc4a36542f8e8e50baa37c0d728dd513e06e944ea89b03a4a26534b8e724d2a997c579265d20fe39c883e84e3087c138488b8e86222a3e5c0eb0f955b160ae8126819f03bc067438d808e0e32411c3e510455636075958cad870fbcab5537d87ca4df28dec3e523795b062da912f244d570e0a695c2ad7f49dc45c8778ad7b45ec18c53658c524d92b5cc1710a8945de32086432d722fdc55a86810d0619dc5ff8ba517f61cb49299333066a0d2c5f58b3b16f6290415c817122ed5aee90c8544ad7319f455a51778a8a45dc18f56b789921e42b5ac63f0c865182b59c6270d4f1cac9594269817e1a9c1ab879111861fd441e82690c9a118ab58c3f70a79493e88d8203249d49fe115927ead5f08940ef56ad87ea1b64b55c22d0c7917d60a3838309ce0e6c2fa851ead530f7c07487a0ad4f03dc05d56a587ce11a41e556a3a4fa18ea3e5c08f28d61acc0654011a68200163599362800701342738011000a000c3e5481b8e56176a3d6c45901ba1ec43d6881b0f6e0ebc00680c0850b08f4142930eaa1b014ca8656a18be60f1ab4fc0f108e24d02b4ec65709095a6e3598482ad33588c0944009807a20843d28009072d5a5e07a9316ad2b03bc9b156938cc219ac244569181ee10fca3b568f8e8214428c3c22d230d5a3604f809d0cd95a2e07e822d0db20ad2b44c0fb09995a1e23880f109895a1635584032d071a243365681915205d4019528b82ae4a2ab10d621072d59fe344840325d659f6137967b81de44c2b3cc72926f159de381870b0ec959d62848741112e141aa51c3e7078d0a4603d94a285130a443308288ace71a6c13356718c365232b37d1570e522d0a740c68b1d0159b64638794acd715742af84d90b0959a63b784410122495caf656678c3a1da2b32c7490a19598e9ce8450acc322d495885c8a2070af41ac9102acb7596c0d9565f81da4d02b2ec113281a157ab2dc7d51189596638582f2acaf00ac01784df02f2157ab2ac70505e5594e19c831aaca303cc98b564f8e161c0c94a5103861a0bca87bc71d2a313a3e747910308b243dab26c0b5089952160a09484ac9746d40898718ac93140409e5647a496214c290438b8902465cb07838b0d5e12121c3c3a12c1e0e1c23f56458d0a176aaf7c3c52bde0f22a44c117291159060439640ac871d2c29e564181ae02ba3e5c7cb026507b60e181ecac7f00f41ec924aac7b0fa40414c299852301ab1dc04d254158e61f3846d078958de23d946aa54f0484953851eac6b165cb19c54f0b01567607b959cac630fa40b284f10b3614d2b17c18b0112038c951960aac5b1b4c31e562b859a0c1ab14c5a12c4f059429e47cd82661f341d956258bda0814356863aac47009c05a56218bea1472b0fc54f0add58760c59608ac370fc41d2561987d60f22b0bc445016d58560b3875f07ee14e2b09c0f3016d584607980b4ac1f0e141f283a0ac1b0fbc29a560b81c610740575609811202bab03c22f0105581620e94b4ac07189c34286dcac03530409e55ff85c60bac38c55fd8fb206eaafdc1070279523e026948eabf3005c00f8082abef46dc09455f580ee01ec29e555787e603ec26244658b3a1194aab55f3870e0e8aaf8c22f0c7157be35785f8abdb024c04a866cabd713d4af155e987e6056c27a8534abcf17541d148a7843a229aad4c0392b51579601c814d07be56a2af1c15b2819578601f80f3010521061ec80dd083a021c420849cabbf119c239866cabbb0f441c183af072e1f8c41455db8d0a4afa137c26f04f619b2aecc0f7085e575e04a80b6abab0414166811eaba7092c05855d180fa01fc2f9863aab9f165c0e055cd8ba60782ae5c15b09ea04f2ae4c7a910160c02ae3c7e503e1571603f8128ab870484953851c822713f4089813cab8311dc97f55bf82c204a2adec47b078945f603d917cab77081401480ca905711ec9a040059056492c00283aeab731a2422940cf813209bc06755b787ca11ec9be518781fa461aadac273040a00a40674d8b807a0f6c925488f911e362c0c48d94ab4b56940ca8189188156ce2738cb0908b211443e55b1812e4802ad7cccb0b163322694c58b1a6132066408cf91a520b3c64255ad81b231b2acdcc7f029a33a25dfc60718012d66165814b023d2d5e3008bbe96ab16dc2dc8b5516b2181c5ab52c1ab364b0468255ab82a2052464755a9a4961f0409055a781d6023c06555a59986061c62655a3804e04a2181d24b0e9e0c0aad0c5b70b7a5172acfc1610a79321e07480db18d92d861f783a496bb2d845ae4c81ab3e321c1648c80ab3f0b2c1668cfa86072024181559d887e02daacdc215041e33d2accd5990326062463e5599990e06146615595ab2a1e8aacbc0df01ce314aacac7bd0249564e22283a6ab17562c6268191190d562e0c9958aab23007c03380b6ab1f358c2c58d6aab1b023c067558b832a30f2684cd091a42082c6894d098432083c684556987d255a26b4cd610b1635a2ac4cc8f0b163232ac3c16707d214f2ac2cce7030a3322952c185020a4a92aafd55f1af5533e33894ceaabf16dc2dc955eab07168c3c25581859a2cdaabfcbf302e22e0aabec15d025955ee3e98814aaf330143008c08aae30424095555faabe55c4abbc6070c1a299a5b0c60116c132be2db85bd195d30a630186071851)))) (q (q (ReplayFast.packedGroup 6 0x3c32a30c3530d4a08dca30538d86aa4e348b157e789b250f2bf2d68d02f1451e0b68355228e1e42163c5c5058e1d4abf1c66b051d1bee39985b30c1a1beabf0c6870f155f7e8bd8870afbb22fc8a194eaafb7186436e57d98d025f5e35290f6afab0e741c756ddadb25b742ac541fa83e22fabe9c16d06395f46351878eaf9f180c41f57598b6a5d62be6c60327c517a634e85e8a7b31a049ec577ba276553410256f980fa0c24bbd55878a16561c2884c278c1a309ab5fc33b2d7d176e0ef96f90bb556d610f95b4af970d4493757c981da0332be3c0f92f8b087c15a5471857e51c2be1d0c521961d3c84e57c181725bbc04a855eaf7f5a9cb9286e09fab1a1c3c24f4382d64542731cfd51e86068c73157bd8ada3a02bddc61928095ee60b993bf0a855edea7883a907da1b6abdacfbf030a3c423c6c5670f194ae63a392b89ec740247b1819d1f755ece34b867327095ec626491cc8c8b192c32256bfad7e44f291ac6ad24695ebe04380d701615eb61f7853cacff59fc96557ab82ee05d490057a9ad1a5d82bd3c72d0bbd5e968068f1103223842bd1c4b707495e86193866caf3f1a24253973caf3b39d47a981a31fe15e6e25397998806113abcbc3ed07515ce6b4697389b4f065c6d354e38146538aba3d6b107ee5d1abcac3ef07515e4e43a886aaf23011402185deaf1f03b4898578dae0a07f4905578b880e1142bc4c13b09ba0462bc3c61929195e1638887132d095e0eaf680b8ae7f1144b9f8452af03198c38c577f8d1a1142bbec6af0bed53a6206855ca8b3149c3a0945883ff07fca74577b827a0bcabbcc72b2de95dde1f087a4aeeb1c0c2af551f82ea1554a8f57738d6612128b7c5ff072245babb8c73f0bed5dbe0d48e92aedb014c02a85fcaed70ff42125769838a0812bb3c6950c0e1cd42f3576587be054cb2351b7a36e04aab72c2bf2dc95d8e20685790ab95d86a448178aebf16d434f8884aebb136438c575b8aee5472bacc69f24395d5e018839d2de95d560b5831eaea7193418f57518d661034336574f81220602ba6c20305e15baea4696eb22354ea645e917b27515d2e359847eae9301fcba3c07d0c79537e33b81d90c1a537c2e286f310ed5d16338860d0d85224e44986c2ae8707a417d82f090970eb442588a4a413100c9045741805600bc0bc573f896a0e92b9ec40308a15cee0178182ae7352240c151a18d124682b9bc74525715cd6055868304ad5cce77a8df103223f9ab98c68311095cbe0cb8fe6ae5b3d340d18e6ea41312942424c39aa6e48241984c31987230c43018c34888f183461b44338866111c33654df8ce2537ab95c3fd0a8d5ca6af680b6ae4f540c0bd572581ea02eab91c6510cbe112ab90c69b0d895c7e7368fe703463d2a89dc35f22755c76b7a96f9074148160159204ae3700bc0955719abda4c6ab8bc0631062126a7c9cee91f26062c6f3571580aa0f040194221844208129bbc5390a0a4ddab89c0f7262d5c4614582890d664d029b3c6610cca19ac9b3570f82b604f2a5ec203297950463a39410ae1b583c8b783eb2a95156e2ad866b0ab95c2ea5f934101e25272b84c717064a157ab83c8a70bbd5c16145925905255c0e01580ccae030b0cb6583328bb718ec2ed56ffa6360a22aa5d54b0c7645bab7ec53902b6059c17756f9adea02041f896f8adf7081417756f983be176a911c67704ad44de91185db226e177ab7bd53724120ccab7ac5df2a96077ab79c2bd24aa13640bb84df115607f40194cc18d121aac20192eb08fe52fc411844e9897312cb778cc08c9f0ff4327888524ee217c4585211a3f6134490856f19bee3e8cb77c09101715bb690e8890add708bc1f5863cadd341041288e00a9d31ac414594e90bf15b9e9a980d301320cc2932c4070d124992b72c23903fa07320bfc31d0de605fab71ca49175a02ac55e56e18cf21c8c2e256df881a4992b6ec41300655b6e10081ccadb3137c20885588a6f05bc29b56d78d5615e424256d5ad9652e2b69c60d2da3515c4e254d98d2e19c44e2860d29b15b3e5c08a4702e22fc2936c6b1291a080c2ff926cad7b22b432496bc8a9305cc3ca87930c92191c3788548ad9b453c8f093f6acb71a9405f965b0f21540e26c9502ad9700a4016817aa6b30ff49ac518f8cf619f4551489f8f16195c44f43218d4a08dc1a988851026217c8c78320912b225436256c981560d0c6e555118172024ca8856a3a88627129fcc34504660a5c8a792fb11731fc445c5385a70a1e4294ec4bf253949bea6a926f27f14e8e15c8339274553ae15c833729d52efe3068bbeac4308b4b51485582a621529e6c3f72799532e31794caa8e70fdca3952658ee24992001c3d5000553be1ed9620a54f05349535239848248e2a5bc14b296d4c1e3b89306a3970ff48e545f587aa17d287bc73321ed04de0388136a8c71a8ca7746458c8a518a3f9c69b0fe54a2e028928aabab052caea5669887e59a2ae9c0e12ba558961119624acaf1044b2b4465885e1192adac0ef2b6901860a48060890f0f5424341ef841e07ba0edc21303b552b61fb94aca92308bca4848838e6a220a8b3c57922cd5b1e1f78538ad4311c499655fb87d65a82a41c229290505560aa95faabd31664af455e787e2579aaabc5a52aad537633894dc99bf056c66f48a58d3e2292a7ec68529f9) (ReplayFast.packedGroup 6 0x59be19a83372cdd4e6e100944aa43753ac8a298748e6b0ce40b8939a8c8316cc33c921b25c510a611b8734884310a43208420b22316e42db8638a8bf4ac49f148bb91766444376945eb2231e4437388bab21f4ccc20385672ee964363398776b2171cec3c859098452078ac83c2c3047e0cca9c9d393229d64167a781a31ce1640e45e91270a8a150c32386f10f216406b6581e4b1ff1a5ca8c58fd815607646e85437825655c4a1b58fb8cfe4dbac7cc09100655d763b7975cad7b0d543c856b5ad6a607cb5e8776b0db100cc3658f79cd63d240d18fe4a53f1cdc94f58f587d60f1ac74c4070d121b84c74844eb1e708cc0b6833d0e6963c62b1840731d6114c25d9316b1df05b418f58ed8d1212e4c75c4070ac6112ac74c0932635639e335844ab1cb57b405a538b836e4e2ac71c35706aa2b9ab51c7332d46544a2f3c34f0bcd6386355847eb1bf0d4ca6c425781d2038c12b5389917a4e22b9bc3bd08fd09a635497370bee07a413454e18e061bf4a7058dd821205e2924c14f0376492418056d7881a5b5ac2bc3fb30ad636e1a4833f141d636634b86a515f5510e39998032886544ac6bd0db034e3a4a134c3ab04d16356a468b04b1a745ec893835524e1634639d8a54b19f47843ca58cd8ac2165c2af58cb8ae6169ac64c3c3307a4e44a17813b245149c63ca87930c9249c2c63c6390dc5631646193f69edb3db481654658d460feca32537b868205b49c286f326f5630e34b8794b1831804452484b8e7a212aba1c0fd098d4f9e8a1879b27ce0c7239ac3510639179e4598865116a220439a871b0e0a1bf42f397430ea562fe35691a0b17b10342b058bb86ba5d32c5cc4070ac162de2278574ae9b1c1437e974cb16b5044496911ab1671b5433658b186aa1e4ac57c6730eea22b48939242b15b13d428756b7ad6e42c2a2bc73328ae600ac55cc03181a180c6035579977e55e2c54c6070c0230cac53d12727fd629629393f0b1470fa41e458a183fa08e4145589f812e05e2c4ed34f042e08643a9533b82de4ceac4dc57b02a962660b7817d1f7d581e1fa9606b12f1a5c90851cb8d0602ac8e558958e76490ac49c30d0e861d92c48c7330f1d623e2ff93e2b11b02cc07f588b876e1202c44c58108fd621e26c932eb10b1ca43c258838eba13bc38c58818f82048ac3fc02b00525c728bfc0ab0d0645fac3ec403094e112ab70c0b92dde090419851df804e477a9ccc23b27314ab6b7092ad24bd61ee0b8912890bb1a2442e587987fa2212c3bd1e9114e17e22a4c3550a915f3633e97ccaff316dcbfc52358ee248d2b97c1912e5d5d5e3469756ae0308fcb8057518ede5d428d0c76f23415b5e25796d68f5b0f4c3d6413780d204dac3ac73b30714f563b793d48bd31ce42f454598aee5162bcdc6892f355b6e15f96daa7c719f49f1549187ee52429f8c74327e161ce8ce8083009e1202c38c0790c7921de33e93e303b221da7b8cf7120150eee3a286a9280a1b7436d85f705660eec262586f805a090ac06c4b908a21134a4e84052c36549244dc4070d1e159cc06485d89721b82325c85d10c6226c93b864b063d61b6253847eaf231a2cbc8586b8c321772abdd57b224161a63cf913eb0cf01dc262586587520e3ac31c69909221b0ac30c3910bfe4d1aba2c69909225d12c1ec7453079617e28b8be8b0bb1aac241585b892619d436353db8d2e1b0a512c67f0cf228928b7c6ab27b5108e361916f0845594e0b89652b0af16cc33d9856b0b310342bc8560b0af1a9411b8884a7874f0c89f5855846a19dc4425853836e124c2c855138e3e544ac28c69d180d613e0b69120973312442498b98b09b0cf450057b1af6260e2a56c22f2959612e38f867b0b8961262bd85a695236124548833913c9612619b833d1409611e92089ec913f12bc920485b8aca227a2a4c85b228a1522c19c4b93065611634392ceb0872b1c0b889e4b083124ca67583f8aca2ceab95c1712e5560f61e18510a5771aac34492bab0771a1c95a58398d461e42c17c6a5305d60de32b865f0db906660cc8814b06b0ce456e58338d124902c18c18f1b9160be3518af2b05b12e4371582b8c3e1d1435483bb0bed501e14b9406873b1a349038033073a112ac14c6812709609e1a1982584660a5cb9a58238d1e159c3c558218aea1562911c237067a02ac14b83190f3e488ac0fd6b527094f562dc93d4a9ff1ac4a7f580db01a1e12c0ec6a90e8a18642fb581ba3c2497ac0cc6ab2cfd605e01098168efb1df418c57db8d525f6ab8ad7150bf9605e0348128b02b01dc15a5813877a0e3ac08c16303815f760b88542938b5f744e253d589b24f52c07c4070ace1e34c06c7030ab14e1e1fd86c3270e117a8dcc4d90ac260348dc41ff847207fac06c4070ae9602e1a29384afb71a14bed580987ea1312c03d57102560b141965731846a0fecb9858058c0e1792c01c733248547ee85884c923f5600615692caafff05740e04cc1894e3302bfec35713d95fee1aa89c4aff316e43198d7aafef19c414b93e3258f4b1c97d577d8e8e5df2b09c0912c25200e0ec93e305ab200c16a57f58ada4da23c6c68f0f195fce3519146a3030d548c093a28fff0ae411a81d9063e1ffc16a57f186aa53aa763c1d906863b1a920c2ad24815fbeabd819aafdb1a748c157eb85721ccca3057e9830a)) (q (ReplayFast.packedGroup 6 0x56b4a2499d32c7634b2005c57f338a037c01b95ad1a9e35c4ab194490b6e16ec00588f3191e55ac1d3882300fe105c6a98127291e332c3d8818718dd23cece280df006e353c2db874f10464a240268ca7230a322a423cc8d024e3322005c57f338a037c01b87090e021d9cad68d4f1ae2558ca24819133a6002c3a788f32541002e0058d528aff6714ad68d4f1ae2558ca2485b72b1e34a4ac4857f1a62002c4118d528017086cce2819101be00dc6a7804d291e1ec401b87a30f7a16dc2de85bb2ad60e9c0408417015e002c08f81e31a0115fece28d4f1ae2558cac78d292b1206446b4858901be00dcad69449008a162c697874f043656bc2a799e51aa201343d180630f7a211c32d8663290a147c65484e500a256c4241857eb3cb674c6a755afb38a06446a78d712ac6037cad799e533a63542cf2c089006e16dc2dd948f0f6267840574d29b38a037c01b95ad1a9e35c4ab185b70b7655ac1d3882300fe105c09395af0112061c05787b11a52523c6a9858b1aa134a6cf2821b1a51598625e998298df02bcb20808918de598466559e7988a32bc62459e5843608546978caf19fd678e51e8a45075a28b2666cccd030a3242ad9cccd031234f2900c0512401200e39388029a1f01340258d0eab5b05440a78d3096bb039cad64b5b9ad656cc6ac4b558b722d545ae99af0c1a2d6acf0c417074d677e91087090e2a0be25aec5b916ba2d52ceec6db2abd676e68a89acb3b316dc2dc86d925bd675e2db85bb2b256756ab98c0d32ff35eccbf8d64b3a716dc41159d18eca673e32d85b70ca616e4319999d0dc16716ce28d769aaf358422c8d56b39b055ca0658f980a2043cc7c59cb8b32672607d99c782ca0702ce2cd4f19e255ac03d807f2b9e35c2ce1c0f30381571608495c52ad567063848713337f014402a850ca7a7013c9e959bd887e15d2cddc3f32b3d4806083920090ff21fc92d59b9820e572acdbc43f2d4d66d607999b3816a665601394b2acc3013cb3059138b7216ecc89598581da0702c7cc5bd0b7600fcc7c5221843e09cc91040ad8112038405641ef84ee4d8a009c1ef0bc6004c1d954cb8cb6194ccca94cb330a1b72a65d4cb0ca64ad49209583844665baa65c2ad0e12196c33287150ca61c04186924106ba0bcc147837d25da03c4a659583038165e6384870132f21d8acd7c6030c023032630d9af033a067c63059b18e121c043b1876502c2655acbdc7090b6e16e4380997b0ec566be64e81a918c9598602085bd0b76025c084803299df33bc6725449a8920f8c1f08d5ca89351246b555638b6e16ecab14cef99b6178c6774d159a2a35ea92fc6790e46598492f59ad8b7216ec1e4857d078d345668a85e31ab566ae6bd8d4f0b82341acd4c56502f95f7e9f197df29d5669e07a99a5abf202d2cd1c3f733394b5e96b99a18322061c63e599f845e65baccec22d32214a6e32d865306da1b7269dc34f253534e632d86530dc131366268d39083a34ea64dcc9b18c6068c65b599b8446081296bd2d718fd666610f9220a9974a3c384871505e60bc40ab865b0b6e194c2dc86e10dba0fd407d8223299618e2ccbc7090e2a0d8ccca82f099ef084c10b8cf6b32b16e42de9994b2d70ab4cb5599585620ab41024c8999fa34ac1668c88b3270d74156837c9a1b19e49374cf599ea170468642718e121c542dc85bd05e609c4a34599181ca470aa5bc2cd296d663e01d8213254134061668d00b31b1c04959524981ca4922cc5c7090e2a0bcca34835d330966266838d2504963172cc3cd071a6e0b3464b598584464882cc1c5b70b72660603d80790c6d63d62dc85bb31e965fe3608d24b2fb1c2438a827704e60bc2030c00b00c165ee3b283f725bd56c608795b0b2f31c242db85b90e0218cc111876532ef0fdc31b597586ba0df2cb9d5f532e30fcc26557f784665fdacb7c3f5322165b632c86610db965ae35692fcb2d33c0c76f82611c3d659e1d585e8a5030fcc9405965a0aa42541258e128bd3496c43f85e8b2c73f2c6e4824b1fb5658680691110b164422cafc03104020f1acaec75d23655a76328969c9dab010401f80431daa656e6ea81911f9565661a283492acd45b6a38916ca3a713448e959578c5e18c404150fba20e3a4c22c90fab2ab1294240595380a2654674a8f6703464032ca7d10b21fe116474b594d8922442aa97c4d92a5d45a64348867241e449c8b4594b80da01a429a524d8d56015402784032499518e1fd9462b293382c7dc818b1e15651e4569945a24e650e3519890ac8701a40369642a68b1ca49a2530ba6164042ca0c3ff242164fe0d18fff08b2400ac9ec3e907e611fac9dc61d2ee164e61a3990cb26f0d2c42d593580a2015428859338e920afc38c593184de44c291ec35527fe451491e565b86ae596ac97c4e71ed158f602a963cb25b0d2c3c68705065564ae12091fcb25342cc6fe81971dfd066619e80ab03324582b29c2b92ca5649e0879428b24b0af410192552822493c178929782b25032291d2970a45648e20184a50905648619f823506a6647e35288baad831a7411a86832d81647611582b4b0171a04c05591b8d020d243bb591983d20bba9f3c8bf0dda4f9a2b5c54f0ad54f0606593632781645e0cf8e76b22b100cbb957efafde0c7ac89c3e707911df615c87250ef95e063b797810ac1) (q (ReplayFast.packedGroup 6 0xf0c31c4ccb8de2490a664c5b3253132fe0ec96c88eab093480f47378a2e1cdc3aa4cbb9d76370c0c58f74996319cc3bd4cab8cfe4d62654c1a91e69328e7b78e491e51328692285428fff0d0c0b887fe993f365475b81871d4d32760a78ee6992b094447d494f929e31e44aa4c8fa91a264a643c9a5248132162d9921d0fd24bea640d48d04061d7c1774c7da7c60cdc9634c798e5a5e4263bc81729d531c60bd925498db0d5415c833b303d31a6029804f0cd6197c14943af8706018c40f9481075d316e07797c498ab088c1f585f30c6d1f860ed87e12ba9313e06e963e9893087c1b582ee9877085c924482fa3de4cd20f7d127300501762ba98b90add016602c81ef2d4e10fca5f882f04e201740f78c4f01aa6042417cd1f01b631c20f7c05d00b2035461d81ef105e00041c887130cca1c54329805b284e0464c08836906de63ac623c32b02f92d166408b39166e2d0c8e98b4483df09c402c94bf03dd30ee02e805901aa66ca417c37303df321c63480dd1a3501765ae80d500ba20bc67380dd01d2319466e81ef33bd20be02c805d16ba5a44675405d80b22d7402e805b18c232da3e6c46918ed017602e8b5d00b2009cace8cea80bb2d7402c8ce701ba52fc632405b807e16f42dd93d280b331740708c47189230ec622991300b2346465180e11a3a139c5ae8cdd01aa5ffc07080d718d203540008c83147a062c0538cbd2bba115c9a0405984e2317406b8b5d00b248841b98c6480b309c461d8c6718923114c898b5d00b2017402d800118aa0dcc6748cdb19de33941c184e707661f34417800f2b8d31561388b5d06e63272622c7090e2631142864c3b98ba03840718b5d19ce30ec68d4c49988e0354ce38c4898a3196c32999570db931265ae8cf0988f31745ae8c47189216942cf8cea9893038c6b24c4798ba038c3848713188e1434285857b18ee3592623cc5d16ba311c6248c5518a232742d18cac98ab33a42d18d6698a3162407080d716ba016402e8001189e319466e8ce518ce48841c184e719de0ecc413884d0a39313e2d18d70989331740718b5d19ce357c2cb8d60988f317406b80e30b7216ecc8983cd18da11ec6b04c4587ce55d261fc15d2b9d30ee1b9827096bb037c06c8b5d2b2e30ec6228c3f188e06746204c47ad3e3162622c0df16ba3124acb8c6718b6036461d9221188e31f462885e3188a013cad88c4e988b00042db85b9008626e42e08c44989f037c5ae8c4901b230ecacb8c410342313c13b96a118b12d7662480e701aa31545ae808f2d2e332463781a11a91315606c8c5518f131f62368c7698ab3154b48969f1add31560478c4918aa496263bc5b90b76528a62ac08f08e23152637c2770195315662480d518aa333a633c3f533b131560d080cb04ee352a629c383075d31260728d24936716dc2de82070422078c681484787a6492a3b3c1250f7a57f2000cd4f2d86353c2db85bb2c360002030c7090e026742005c5b70b7a3424a2e92c080030004030820f001667143b3800100c20854005820705ba0b64ce2884719fa069464f48478b6e16f40f147678ece3424650819d1976068c0d28c6702be342a3b3c2070b6e16f416e81e3258101860008207001616dc2de81e300c1057e07781ee80c3671496082d905ba35340d28cb08003002cce2800100c2057c0938ccb033a46146554061800267946a98061338a353c6b895631aba039c6b585b70b7656ac6478039291e1f6c1d3844518ee3152030cd4f1ae2558cce281b52ac900066a78d712ac667143b399c50002002c6a78d712ac65124cf289b302a216dc2dd884700721e8c3d787bd074e353c6b89563338a162c20b844518a6064403080ae908f6714000858b0016353c6b89563289267944d9815105f616dc2dd95892b26057c1d388471892314c20b857f8f461ebc63740019a9e16dc2dd99e11a9e35c4ab199c50ece35c46a795632892002c2bf99e5000226ccce2815105f6321464a8c4918ba1e8c03187af106231bc63e8c8b2346331263ed56318fa057c0938cd498fb115c6468c7d094211643608c5f2686320a64ad9d71a9d32166b88d4f2ac6512400599e5136667140a885b70b7600e43d287db18ee564c62e4c77b38a06440dd4001936667140a882fb1a9e558c02285b70b7655ac1d3806d00fe1114acb8c490f46018c3d78831093635446298c6f108e33240c880af2c82000463684e72b6232a2637c1872c11312601d803733cd26ce68782dd194d23ce0c289b28ecf03545ae9597011e585a2bfcd4f0b6e208cce28d4f1ae2558c6b180e72b1e0544a2485b70b763564026857f18b600dc47987a300c61ebc418956b074e01ec20b80af2c82126c0428c7708ae03322bfcd4f33ae35c2005cd4f1ae216dc2dd857f00161d9cac98c5a93670414ad447679a9e35c42bf800b0e121c043b399c52b5a558ca2485b70b760e9c411844518a231546298c49009a1d3c2c580e71366461461e8039251126ce628804d18aa1c24389850d187e139c4d996468aff16dc2de82070afe086c10a81e319f115fe69a821704263484ad08d04801715fcce295ad1a9e35c4ab19449001623ccce280df006e353c2db88232c763562479d9c51a9e06440c38c952b8a334a005d9c51a9e002c4798191030e3214ae28cbe91e7353c6b89563001615fcce280df006e) (ReplayFast.packedGroup 6 0x43320c0c61f0db501d601e841d07b24daa039c66b089d01c639291d480df19ccbe54045834e06bc7924043a9d607648bd82d0808341dc6f18251204500fe34386e0806b1aac25785792a09007619e81d930d253aa00cc3351191005e4848641002e007401a8019008a08cc33e81d900e2060201ac93d052e23ea00ec017003201bc01a8073056a00fc021801d11f6408c6f1825120ee0d2c46d8920803b01bc00b803500e60ad400e8041008601d448990231dbe0b34186906e80eb190400b8019008a01bc01a8073056a010c85b404580de00d403982b518f2010401f8043137a243c49b829720463b7c6f188d3059a41dc837836f11ca06447ed401d9142006432086a50e6601cc00b807518f21d2c31e834b003a01bc01a82b5008a23344c748d3808200fc12882cf1b21233601f80430e3e19c43069021112a378483a82c9192901160378017006a01cc15a801918f2190402189bd127a24441ac81d906ae406200ec01911420d2c039801700ea31e43a5863d0c8200fc0218045003a26f449e891106b207641ab8f6d049a373200ec01911420d2c039801700ea31e43a5863d0c82007414b891511f60d641ab860d0e3e1ccc02180452da63db4164903e914301cc00b8075003231e43a5863d0e66190400e8041008623344508297122a240447d871f0c1a0d4c46496d105920b2c76948cd8e66005c3208953127a232419c88ee9143005c320801d006a01bc03982b511422454c6f8900914301cc00b8075003231e43a5863d0c820074450894f126e0d4c4e248a180861834a6c902106a607644904883a4ee231cc6147ff83163e3200dc2cf059a379200bc017003300744d4401780362424320801d008200fc03887ff049637dc6d1834b002e0764166894f1bd60d4c1b08e00802f00fc00c8017119a24840bc816d1b6d1ffe484801b00e21904119803f0086375481b824f0696060446689211daa0d4c1b290408303010c81b834b18f2190435287ff11ca234c0c08353057249cc46487290e620b423ffc34b0086190476a836520820d4c4a441818c82234cbf588f080e300fc02187988037242400d8071066e0d0c46989090302006a038c01b121201c449081818c8200fc021835906ae5ba2038c01b121201c4037807300ea0cf4ab3401b8c821adc00e80350036010c0228073030224fc3ff8883138e273c3428d050bba1ccc39085df040a17fc37e8705119225541ac82f105f61d4cc5388a091930ae4a3047ff803a060449f86411212010c0ec87ff20460d8c1ab90408fff010c81b41819212010c63c8181206e1ffc4c741818c821a94484823318f200741a58181126e253c1a994eb0572204ca3087f50e661ce413289c3119226e20c0c6410d4a2424119834b007e010c022867d0302249449981d9190a375420d90449267190411986a5119a24844ae9734830300d400d80171212190435282330d0e0d2c121876d03022514466892123ae24ca4a2c67d007e010c02281d9190a408c68383f92a76113a492c64104661a94492894525f625761a992730fd124ae343891b8e521e1a46dc64106a61a943ca88bf228644f4495401d806a246c00e88db12ba47449fb495d8e361c8c638898e91b719041ab88da920b449cc6148db803a236c48288bf318524163cd890491b7257445f879b125663ec46d495db1860072320c0351235179e1a98d0a803b266c00e867f006a010c022895d0c82176434285dd1a0624ac4d1891b1212177c2ff8993068a453c39986a50bce4e12320c035123624244c7807100de01cc03a995904661a9400e807100de01cc03a92e30c8222d49588d1d0156106c89c95669a3b4b8c45a87ed003a08cc33f87ff04b1346e39d9518803b00744844d198d5264ea685c237323d22ee19f88ba803b007401a892b229e22b489389a327de246a4aec725125500764cd8773003a1a244ae4d058d0a340a482c925229e2412681c043008a61aa647c30d0ed1245648a8c79121d31c602180450d1a177a4e5c6970d89260e3439884806b260c01a892b135224248a788b5115a4ac4893925b132659c4a46988f131d260e48489cb125607644c1895d007e010c64788da930724240c08c711292260c49583370a9131c600c801718e1323e0558dd4939731e44c748c983d24b82441c045138e17644e54035910600d445a88ad2562449c92d8d051325220e01a88ad224e496c01a88ad224e220c4c79787132500d601a89090d02268c38e8777066a44ec68148839346600c4cd4035921200d44d441818d1e00fc0228882806b31e401a8181131d220e203856708a50606495818100e201bc020803f0086076446d8ec70686372c0c88fc52066573c81a41818ffe060446d47ff83b224aa0c0c92b0696268c4a4895d06961c7c34787ff1106006400b80430ace260c0c081711f09220e01f8019002e010c02284531ba2101c0c581811f011ffe02080430ffe260c2b38ed0806b26a403a8073134631e44c7914b129219ec38f87331192096c01a8c8f11862304958888110ea21944418d05132618e434e860326965f3cc1d8751309607b44cd81530f561b14b5486c29a0b52342ff890927c624aa647c7333161220e38f87330ea6220c2ff8c8e9a07453c3bb833f12413406024934899df650c8f093b099d307649564cd3a4aa0af49179424999f))))) (q (q (q (ReplayFast.packedGroup 6 0x8d489f87eb0fd220948bd921d07f624d493f85c7127524d649a897505725d54bb145c7807600f430085c6a503124c210527f807600f439385c8a4fb1f4445f47cf8dda1bac01b803902e2066c9d487cea4f30c4c3b44c518ace5f82056c0e104164a8c0564017802e3142932c0173361480600b9200a49f005c9405249802e56c2922c01732ad48e600b963ca2db005c8b65233802e5bda914c01731911b9600b86e4a417005cc39516f802e45ba903c0172e290e7600b839c9873005c61c5203802e51c28f7c0172db9475e00b951ea38f005cb7951ab802e49928d3c0172dbd467600b929ca317005c9455187802e543289ec0172d01449600b9620a247005c91c511f802e54da867c017230d42de00b9530a10f005ca90507f802e511a83ac0172609223600b888ca07f005c9835033802e4492810c01725e9406600b92a89ff3005c9484fb7802e4a4a6d5c0171b553e1600b911e9f03005c93e4f75802e448a7b6c01724513d7e00b920a9eb7005c90348a9802e22a2797c017233900ce00b80328107005c0414f29802e462a792c7710ede05f2773c6a51d1d37766ee9087083a41fa1d7c3d1075d3b566fb824b206d210e04f84148f73633cc86449d802e0fcc93c40c1a62a06bc0d38f388163021c06b87b10f72210c05880c1052e1272769c34727253ade33098e89d4f1d04c4146fb8cfa1bea423c04d108d007611a801c8efb0cec3be4e8f8e765ada401c67d1005357e3348d5e9243123c4904e8b8ee24e62627c047189d31f611a8c7c9cff0db4ccb4e4982ae07026f0c1572b9d37362de99329b871c94c9c4d918d465af2425c69f1095047e38f811e801305040044c79820a31e24c9c0f11325314e1e88c528193103c0644c6f81de31ba62dc27318b5334e1af8cd283db08240f64d6b89b6604a160c2c12f1135a60248f689acf0d7415381f705111bee39086fa9ac75a348d34d618d1260326afc65926cd356639094de9a9f55ac8d54d4da2fa51ca43bc72710ed21b61ab886c9a971c94b5f4d358e764e32694c7332da1047e39996d28007051c00140758e8e493a006c01707ee08b494940098206047a003c41d00121ec40578007001a01d2423c0e7108d25e658f8343142525de80790df034e3a5a4b8d15d2ec1190e3cd914305725354321831892c3005c0bb865f081a5e3246bc0172f56495a46ac04f00aa235c24088d50b02103424186ab12c2267a214c16d085125864c5897712f2496c462879d12e225824bcc8d700aa013c24088d50b02103424186af135a6254462879d12ee259c4b8c49312f12356012897700da0e844c588d722aa34d40348067009e01440e092db2b2223544b892e51a523edc20e8db09a6b01a4033804f00a206dc0e092db25c934c67b381a91d2934a60278051033a34860cf8e2e93a706747b349b782e64efc9354065b0060194a6e497791ae0154027840312ae34c422849578ca2195c24148f7809e26dc74a48d791ee25dc4ab898b11ae01a4033804f038223540db89b71c9d25ee0d381af1e5d25de033801f004a01b41d2964c92af262c69a88d692331bf4381850c91af23dc4c5802500da25dc48c897b12ae0e8c46b4979809e01447af8e8b034616424b8c04f00a23fe473f81a31eb5235e4ac806900ce070446b9591036e3714801841d1ff1255e694802500da101c497c68f28812466c0d891891ef23dc4b8491980aa4fdc92d89792236246247bc957131623dc694804f1a4216144e9892f092201546a5896b303a259c92d88bf0f364ee446a4d4b80ce007c34680b52f1534d6027848d13a73a2c4dbc0552212116487e4957931601a40338055009e01442468f5f1d160704c9f494180aa014469a48f7936e352c9b489d31282014c47b888b12ad23de1aa91f1117e450c9d188f69a6b136469a49b7936e352e9b4897a936f262c694805500a24da44db84d92c8659924dbc74b00d20154027806d0b0a26dc29d85171d1d34d63a0850c9a63019c00f80b49a5f015402884d92d1d34b60d381a51c6134a603480670382160c68e4d2180aa013c87d4d1d809e0144685ce9724063da2682c4a5267a12043e5949c9a074784c4a4c95a576129c20186ab0b7616e400096190722120ca5f979a8fc3005c95d92cb045a129c355840325d611fcb3f80ef07d6467438087130e12644429692ed0a150b8e17187188387070c3f04c8588fa11dc3364c79831a2d62638c1852ba92dce0ac811305bd273e00b91bf2465271e31091c693874c0406880cd0996131404c86ad2d0526f600b96068aff00dc2bf49b99bd638543a78e0c87370e0c1e8839a935300dc07187a893470f6401e80e7029e1e8a4cdc03701ae1e824c9c46d0199263e048854f02f521be087886e92bb1d242c1850692ab01ec03c863a92a7005c0de927c929f0bbc9f582f2929350fcc6149458e3a2fca49fc71d0e4a2d0a49ed0cf1cea11648684937807200dc6c64933802e5eacbae49258d3221d441e848f270d24861fd869908bd24560a980e90f4d244e39492b292233bec0c88df6921f00acb9d490981b603846c4490181225c9ca3b40c9847a032405048fb8926123c5b948f18e5217fc30087610e7e2dfa477c35f0d5a239611d828a91b7005c041927f045a1d8a469c6850c4e206a466c01700a24aaa450c18b2ba919068688dfd083a) (ReplayFast.packedGroup 6 0x44feb598879061e1a8455b8c0118ee2cf2327c2350d06193a350d6b30e524acc76886a0a16f15041fe854302de282a768c6310d0e3b449f846a192560d2c56f85ff125642dc1a5887916fe0c3c58c8b7d27c621c489386a0a16f24ac1a58a98a1330a04980866c9da30d74768430f92560d2c3438729069e4fc4959830f1da240fe1aa835715bd40b61ab8ad69da30fdc1869241259203ec8c5816505de014c9224c95861a1d0c177894f00a60ab492092c9248a4a34aab47e18fc23254c0c4ecb8d5613fa6a3c3391191334e1778c81044618da650d02d21320b347774c69837e06f463492450a5e16943724c69837e06f485b9245097e54ca60dc4c1097e3ca43b486d906f9302610b92a097b316ec1e68d46970b18049f14b7586962d662b697e09297252c1bb4b1182d65072587d1570f161c14a104b0586961ca44dbd3cb0f0d26be1a59822934f1a3c6fb96a721810a4e358823b06be080c92a8cd32e0a025c14949a180fe4e924c0c2b9199125d62ff81e9107d25b6a2a8c04863b05c418e49698d3a1a5c5874965820a52da4b0c10316b1254e01b80e1249520ae076882a92a3038cb0e480f82e20ae419c96b9101e5d4a321c33b0c85250e26c857d104924ee1fe98968f6b582c20e87b4863b08d4c2a8813063924d611d925506be31a44b049318b6e1cac38c4929857a1ca481f950e8f2721b43c9879524325022491c353284521b64628793118a21b43ca491f8e7e186c395876290db24a435186490de62314c6193fb123e162443688150a7e248c2c1915f21b60d7c5ba49238c8e24a4462922731864fec48f8c070d461a9439d8cd3136e248a494d3fb31b2247e498891f1252231449d4931926224d448f892910da23149138b1116fe08ec356835b055a0a2cb018b5f03c230bc56881d9207524ee3c987950e7624ea49ac8c5102a4ff2498c8c527e9247e49488c5282e22dc48f49298d0e21b43c5833513062314a0b8815069624d45c1817f82e205fa436c94310da1ca446298c3125224c44a8868f2a522e024a8c5890a7e15b24a6c73b2845252e39492e70eca00341bc49479bfe094481e493190da2314c61894312522a4446298c3128621b449488150a7e05fc0b8984329d628120bfc8c5102a05fa494c8c5244e20544958335069621e45bf893102ff0c6c37c817e90f324ac343892890db2314a0b98c3181a250c343922710f230245a1886d055a4ad4bed894690db2314a0b98c3181a250c5a192271812252c5f3881510f2162429f894d10da2e0cb298a4890db2f3c57e941d06b24d4c2c1886c929b5eeca028947980a17fc9f18abc923f1e4c39d891e9287231491d88c5282e250c45b891fa44e47c43c987950dce18fc3528775123d250e46298c3116e250c4a591f10f261e54373863f0d4a1dd44a3893b17b248bc60d494b918a48ea4a3cb1315e649d45824943918a1e5446288b70c7e250c9f08792928723149138c0a92771a9430e98d524ea4b54c17491f923e30da491c92315c524d64f38a0729d6285a498cb7f02e2280ca7589e292531cfc30e92cd06da4b9a491cb75245e2e1248fcc1d162a48bc5ed417f82fe3282486c8231a09241e1a591f89207054cae448ff843a5da2465c76d0d521a1c33641fb83f6188495c483987ea1332207c7470d5e5db491283c3280a080411188250e2241d4207939109120fd40788099010644c442892e90d1a58b2412d405244a088c10083c30e8e1abcbb692290a0e60f409d815b1eda493c2444421815620dc3f693c308411fbe2c697930d85171e14b9720884f02e48ef80ba85ab00dc01d803d00723b446c784451d95066e4c8842703360b5401e8037007600e41868743057a222c1ac88a705e646147688d8f1d9611142ba42d593220d340cdc335006e00ec01c834b121a20944c1988526d219bc16a88cb0b8e08d412c87ef0fa605b40cd45c79286252c4a885c71299209619a8783006e00ec01e898712b623644838929128e45fc3418235104a49fc89f898d0fde20e4481842124a2266424588ff12d9243639493331252260401b803911b2241c4a3823502e20ae4bf745c78b8e53d4481c037007a4a0247fc627245923e604881788b930b147b645c78ce2171a213c991084e17244d345e58baa3f2a2e4c5e50b9225b23f5c72b0c4e60b49b28f810a6249e22e4c9a1132217244c688ed0e72266492188bf0f3624a439287ea91db189caed45e58b9226344c8869d0e72268439588ed075a4c64461888111fe1792476c8ed2d6623e44d748ff8bfe4aca47cc8ed12621c948e8925a91db149c3a0872b2529238e342857b095e4afc967862912a653ec7c048d18e825d6a2e4c991084e17244d348358ebe0dfa3f5c8d93236241a3e7c34f061a0dda2e4c03b007a497a213c9a10fd626042e488d1125200dc01e890711b226343418343231a109c1a58833128e22f48bd823511611726b3c85c90cf619f448145c9920e23443f58835066a0d2c46c8981007600f48bf882524fe17243e7891e906b23443f5892b130200dc01e8427106a266441285c691a359e44ad47ebacf21ca401c856526d2260cc4291570cde0cd41a582d50fd6250c4918965126a25a216ac03b007223e448688ff0e4e0ae416a927e8fd71fac465c03911da234446588e3126b180415c88028fd71a742da803b128e)) (q (ReplayFast.packedGroup 6 0x4fa23fbcb39160a003c5a087cf231a2c6459e85b313f61a5c0cd47df868607647638f7f2a920614a198fc48f9f02b4394932b00c22c9233dc0ad001e05ac9f8867b0eaa149c59c8b410f9e2cda3cbd179318519ee394915727e2551c99596ef231a1e5c3aa85a10b2619ec4ed952d14851f3e34b8e8e8f2f4634c80475783920792021c2b9066e010a3aac72922ae1cf6995856c8e4f02b4394932b00c22a22350c4d115611a7e077837a8cf70c643278dd3059e367a327c197032a3afa183cf01216a37fc0cb83068b8712c425580828aff41cc2bf824904a2377a2bfc7551ba50c1e78090b5207a251c18344e3817e1e5a246d4a722151066585848f15e10e56249848d146d0e4e5318a23091e28c218ccdf31dee06447f4430f8092040c9a44307859e2752182c72922ae4fc42d093f2815b1ca405692b285a72adc19b984c833309442e08ab6815b1f3c39487870ca20d3c8c6800f045a066431b873f2eda02b20ccc7cf069e003c0cc82d180f6020415a42b791f62db42488b6683b73e347dc86c11f85074e1258dee83370cf43274199a31a003c39493f10e860c34959936112960144669412582e247ea08dc235066e1d2c0ec8c7d05a24f8c4018877053a45ec43d814b063e1fc41828259100a1ef4a3d40ad861a252a052c8a703ce0a9c145406180c222fc8a180a529d64e8c4eb40a5960a2da2030c0a500c2046ca75917b066e0ae400787293186489c603873f0d5e02b45dc811d8cfa4d52056c73f0159046e0078b0531862dba053c34b136d02960528061001e029ca75881524321ca490d98c3244e046c5d88c0717664f5495993830bfe5f7c5dc411b801e61ec51440ad8c3661da053c0a5001e61d435198c30f2225ac5b78bb10e6224a2052c00f31862e6a030c00f31862a9a007d3f1122644fc2ff8879061e003c35080a5151a029c54686a1046a018418788791656205c030892b13ee1a8418783352fa5029e4c1892b066a2cc459f83fb0cfa08d42d9869f2ebe5d64896881310be20cc43e8319114a1be44fd8b372e564944293983f1691029615b80a5102621e418786a1227e018400789130bfe5f7c551867b155229f455c83fb046e5d7a052c9130bfe44fc18786a12fbe4e8c4ed401584262032007c30d0e524acc3438917130617fc31884190966167c00a800f014a27ec0db8b3a814b17fc89f86a1061e5f7c4ed81b715690056030913f0d420c3c05680152fbe2a8a00ac0610d4221e45448b2b124e020c2968b270e7a5fb2007c4190c621a1c48b892b00c221e4007836509c5003e007943b1d85003e4c184190b3e1d5c89f85bf29e617fc343892b00c21aacbdf943b0d420c3c3a5887903360cd4394876d0afe0d94007812505a61c9cbef82b90cf615b4206866d04620c64409881122f64ac440082d10b860b340e981d713b6242c1c9839502360294053811d002904964fd80ab1519003e6de8db90296084c1668307100a1ef43ef8123001e04140ed8199024915fe36c8631122e0df4271c1652316325220cd13f0c621a1c49580610d565efc48b943b0d420c3c43c92410dc20acc1b883631fee1d5c2df94f30bfe138c78184192072427c6fc82cd0322559c0ad894e883316fca79904121463804166819108322754b608a0289c74794056c9f72fbe275a030d13f0b7e0c3c3a5892b10f2066c1a586870d6e1db420b80ad08ae245c92692cb094e4aec660980106da0dc41b18f8129e604fc27180011a5633f4671999900c235245ae95691a1e084c1ec928289c71aacb4297192f36586c0158031048502b618680ac87970f4495e40ad815a59e44c185670b050ade7688912815b44fc2df891329e618bc4c18567082e0c3c3a5892b10f2066c1a586870d6e1db415b961b104610dc22284312ad600ac0178031121e4904121812b333619b41e586cf015a138c81e90472092374c7c1901306ca01341e980e3041a15fc7e444e38426138c83d90831bbe3e2c8448365009a0f4c071857f1fb1138e10984e31b3e382470282cd01d201341e991c089c7084c12580e1054a1fe43fb88070f5e0c1cae982cd01123aba056d02b1dd642948538de91f2a4174836804d07a6092c0c580ac856f42bc495830f0e520adc3a0876528760f2c296913f0b7e244ca79862f0c621adc3a584e3158a0d941b8903d20f6084c166830710121fec47e824b1bfe578400f9610958b244c39482b70e821d94495830f130650ec1e584e30a5a44fc2df94f30c5e18c435b874b158a3fec7958fc91fe6084c1b183071fb220243fd88fd0496371c21f94bf200a313c72848fd91fa0a9406a8082958b44fc2df891329e6260c2b390550e9624ac1a58213059a0c1c40287bd18e221860be8fc089c750ec78943cb8796052c0a78f0106ca3afa1e5d0a11dd60d940a48fe0856f4fc4489862f10f20f2c89f85bf29e618c42ff89830ace59e4350830f0e9624ac0cd83350eda1d5ca1d8535027e056c0b28ed119be253c2718d6905ea0adc4308ac513fa2d2c5998b470e7a5fca562d7df1e562b140db89de90c3260c2b3892b069605f44304f479ef23c7c0d18e4290c31a8418788611255138e10282e1006200b427194c490c321847f08f47033a3e52430c33502e63abc43095809ad335a481e902b20863f24823901306c60f441069991203d457e040807d0a69) (q (ReplayFast.packedGroup 6 0x6184361481782c603ec4de4811846a22ea407c68132412026084942a8f9f013c92747ab838e077a350c14d02a2054c75a464d8cba199c241458f8cc6196c24144e9804e032a04ec097013a0a3a211c0ed2b7a11ecb8140138f56209c009441b8baa0782092d4c12a4504760b2853480c3067c654404380fa605200ec7f5280d003e08e8043003a0d2c0078b19166e27ec3f88a8c801f0494030800e856f4e8c8a2990a801f010c558873b003a0d2c54c85bf061a0cd4007872927e24acc1fb82b70a6a056c4648a7d06ba334a15bc04315621cec00e834b15320ae44ed8335056e133c3508ab3265e5fcc55442b780862ac439d801d06962a6415c89db199220441aa93a280c30074092811d061a010c1a5806116ee0adc438912731290ade9f18b850bfe106c5bf4061824a047418687430ce21ca497385ff00c1049608e830d008600741a58729024a283c4ed8a3d148619dc11a9369123e1a5c52285b5056e29049bc8565143a28fc268987907fa53e215bc043003a28f439d834b141e0c3419a87290b12625446488c327e24acc4f6888107ee14d42ff835d02b6646441f4125823a0c34021801d06960cd4394812516ee2a645be873b0cee1a5c9b4891f16fe0adc2118b79127613445b4967908062decc4a9211271247ec274864d0fd2219c44883ab0f9e122c2c785ff0b8e2b7c35998888b1f1da48f48513039e163c0c382588f9f163499c86c288474da434586970cee4ccc2b28b6916f602ac2499895118620dc43a84210c9a108a092c11d00861ca49f892b30a2617fc4048ab715624da40928ab3266615943e78aa29013047439492b327e20c34021801d066a1fc45f09369123e2f8c39c880917ba4ccc2b28ba11a9a2f7c8be80ab092602ec7054809846a0ae40b8831f102a486440747f18d2e1aea08ec30d0086007419a800f0e5220245238be516822aec3a192b30e7617fc08e8c03123e5fb4603411d846a0ae433e81d9023a200c9f1917b10f60c7c3f8818b04b1202600e834b001e2e02092c69702490ade34b8b7716e20adcca08b78856f2dc42b29333056e518c5b447ef815637423efd6ef01fd1f4e09792e5033a068c72047d181de020a393cec31d66067475046478baa53ca08dce0f1f7a062c78740618572046a021c061008600741a58647153202ac341800f17020cd4c528b7b036e124c2c8886b10d220dc3e891752ed644845b88f4316f1191e3238061003a0d2c0b683551f5a437c98690dc8c8f1d04394801d06c21d94293851325ce17fc021834b001e1f4c341864716f61c9c5c047d395761f3e55a86750e4d191e3a08729003a0d843b285270a264b9c2ff8043001e1a0c3238b4116761c9e34b84930fdd191e00e834f00c2010c19a94eb102a1f4cc278061003a010c1a782b90e821ca41b087650a4e003c5fd922306ba2bda030c01d0696003c4fd89db141e1c9c5234043803a0d2c19a8729008601849998a3f13f6276c50782b9046a05cc9f28815243249ac2a180ad8c8e1bc49ab4061943a010e3e78043003a0d2c030835516d1010e00e834b0e524ccc0be87df0e8202b4b3c8335001e4fc416080430a922bd40b69172900b03b4077837c9003100c3fdc6af0905010e296852b25660c341ae87f70086320427c911a8fef014402982ee80870d74446837d275a070407680f30c6e0a24bab81fd1eb6010c01947df803a0d2c0078b810e524ccc5bc967916f61a5c9f88513036e21642c786f122b51f3e00e834b16322c9400e83350e524ccc2a48b388e6361e442f472786aa220ca75467b80a6088c041431d9e26061480740ada87655743b24043847a030c0be80a0803b010c394801d0e4e02b43c3866f001e2aec24992b30bfe0c169ed89051121010e00e872922ae0c142b28ab4803b1ca48ab83050aca02b43c3866f2656003c18e8b050cf601843988b7b003a5f7c021873f14c11cc618e867b015a1ca49958061160a003c39487870cde1cc450780ab06861f3c5c04731a9d6007402192770e62231c8f98a468cf72c1439480ad0f0e19bc995800f0cf627dc58b8b2d046a0cf434b927321722244959835d0bfe171c56c467b93f62c14394932b0cf62c623e7c493134d19ee19e80ab0cf51aee39d91828cf705b4b78441b8e7e4b9a18ecb05231a003c6018729015a463499587870d2e19ec35d8061231a106c50989790639106e337918d066e08d4a3390c1134e106cbcb90ba8d772ca458f8a0105a60c7233dc72922ae0c142b2918d265619ec594849316a119ee3949157060a1594056918d265601842498bf6863b02ac4d34305860a46345f68729063a0c143fb87cf0cf602b43c38659231a4cac51f801d16f252e4a1b81e50fbd0c765598305960a0c143fb867b001e0c743fd8a0f0d762e023fdc305063a46345be46bb868607648c686bb0f2f432ca7990368d771ca43c38651231a4cac2ff88f10c0250ec5bf87df0e7e07842fc431d815a1fdc19b87cf0e521e1c337918d2656003c35d83fd1486300c05581710d2e312c18e46bba9d6204c3f68235066e16cc00e97df25f661e435d8a46860b1f3c1fe87f7015a003c54c82b902fe4fc4182851313c21e5c4f2417f82e20ce4b5d817e860b463455b85b307fa1ca43c3866f001e0c141ae98d90ff51e5e24987968ff729f411b87fa8fef1fdc54647fba3b6) (ReplayFast.packedGroup 6 0x3ff46e48fdb1efa334c5004dc59b8a3b641648ec499371c0438a8713206531866308c9a965b03945964ee58e4e3b949684eeb831606346fb4db59d62065c6da4ee58e4e061476dc1911b6d36fe7b58f450d823d825a8d0590bc6421259fcb51167d34c66988fbe9b7b36fc6de8fe69dab388c0ed819d164e309c3608f6a9da306240c28ef89d9b3a8c7be8f3903563fda5dbcbb71fea3cdc0d58f7c9d8f397c01380cc9d6b378c70a86c11c153a8e7518fad034a3c8a751c1a126e914ee03680690a753a7e4bc910c9ce739cc76f4e9d88ee64c2739cf150d823c2a732c19f1cf5392e1b6997a9c53442484986c1222d328e7258ca3033e06747144e5f96fa38ce7198e369ca75ed48064e4d87e61332441cc81033a220c7508da514023d7271ec00f0ae938de72281a31e4538ce0cf819d1c6938b607788da93a7274c8064d219dbe1b0478a4c27984e3e324e9c9d31f7d3236ac28c8c91fb401c78581851f711f4e47e87d31a424b9247dc8fb201938ae0ed8e23030a3c2a312c6250105389e76f81851f19388e8cd8fda9c433ef40ce8f649c2f1c5c17a4e099e6606bc7274bb7976e3eac0ce8f569c0b1134a58840307de353c1c2847e80e719640394e03ad864ef26fcc44d00561024b314dbf9b7e37c40c38f9c9b7f06246df4df5a91a25e26f4cfa11df2062c6fa4dad830a06446d64d8f9b1e38726efc6530cc6112a6ecc8a727020bc26e8c18d1eed371665c82cf059640521c9c19107252cc60248b30988302046204dc1809a01247964da780f601dc29c4c4180fa14e247ec7d31e3923ee9778ead030e36720e1c18b0385223e44788fb11fa369c7514c3da5ae310ccd08c3d030a31026dfc1951b6136f66e2818f1eed36ee53c8a170676281a5ebcf331fe206ac7bb4bb7834206947904bb5aad2163a5ccc1911c052db65cc8bd71732123c5da4a7596da29d475e4b6dae6606540c98d9c94eb5cbc6e24a1b8c1a181c5db49798d6e29d21cacb6d12f10e4e35b8393072a124450d4a75aaee29d26d5c1b71695365e0c58dc09b1f06446c44d8d81fe57e26c2c2bf139d071e0e381e49b0319c438f94db2a2535f67b684829973405c83482cd1db5245e48b8bfc991332e40d08c889ad35e4c3634d4d9ad2353477882cd205d35a66a682cb05923b32223d8a9088e30ba479c14911e535368138ee5059e426a6a4c04d0096011c72f41838052060a640c039007a00dc6cb4b9d973a3202695c1a5034639ca598c04d166125e64bc8e9b028a3ad267ec391000257cc9bf4ce39eda11fa5cec0e5173932065ce80e901c23702616c039007600dc6c7460f9ca6183c79b461587d24c92307c1af1fe9182630786150c1230b2478cc810426086c82848c791e2231a0c1c02d0305337e32c98e699a7085c1058fcc994738f40d18f1a92f738b44bd8f50993b00f40738c9c992b012464a4b5181ca2d42463cca3118e38dc0d78f16967f2cfc5a84ca9833a06947d44b6d82922db259fc0e9167d327eb468032993b0f6495047b793361edca374c95809a012c7a04c81a05208548554c7180a6087c0414c4f9cce3e340d48f4498973f6c73381a31e89309e7ed819d1e8903060608e7b1fee068c7ac414d829605348544c1b81c6035c7464be380725652181c21b06052f763508c9c96972d2c5fe4979829605240a08f2692d725e44b54bb38f821eccb0e47d1809e1f42478c8c711e2069c0d28e20936f3f947fe89b71efa401c0a58a0097632ec488683d721e52ec61f083d322012e765ce80df01ce37625cecdbb01c63f5a365c6cb1c8e035c6dd4b9b97362ec45ce4b6f96de39325d8c0e301ba35f25cecdc101ae39325cdc0df01ce03646c2401387ae004a5becf7d1caa06a479c4b6f92f63fba5b6c14f02863a725b3c04f01d6020a5a8d44f289a39925a5c607184d1d9e0a487668d97037c06c8d808d931b2c31f86c896934b8c3919450968f05147504b279f72401c0ce8f6095db05245934ae9847a4c3c14644198d6e2ba420c8aec967f036c726443b8876579a599c05507ca020a300c60d0c022b3a598c0471c552cb606d80e11af92cae081813296533dac0d18e98964f05340a08f30963f050c0a88e9e962f06947194b058346069c7ab430387c60c0a56cc25d04c2385a4d1c7bd13452b16344987c95734ad415689a49563056c29d4aa7807a4daa530c4e7135928c60b2960c94271db42b74a0187b258ba4fbc76f0b011ed61ec83830f6927563298663089d26f608394b2936f01340258fce934f269c83582112051269e10982172039260e82f820b20dd25e6107821b1f9925ae7e8820d1fc5252e1ec8197010e1ed24a3c2cb059e4092495d499073524a60a7998e924f086cbbb491f842658aa447c8fb032a223a48bcc0d092612445ce49138e8a1432482d3dd312117261ad938f1d1655342e448fd831a063c6c648fb9b7e327a478cf191ede068c71d48c7918e06b40d081ab1c45231e651819f033a389a171c4ef05c522960c381851b4501864528061033a38c245dc281272d22967bc80611ca1220e10582171e7d21f68848e11083a43ba43dce0d083a43aa43bce8d21aa06b47dc486b8426085c811400787b2001a020c0410f331e6476a47ff8ffe378a434c0f53239216660d84bf098236ac79482b106f920ce29392c2883f19d443a8837083e)))) (q (q (ReplayFast.packedGroup 6 0x2c5a058c52d05ae4c9c3e98e3d1c560b5c05890131d6902c616b875d103e1f4c1d780b11fae313a058ceb905ae1d7440f8bb1287639cc6df814100920ebc20b803909ca122464c910d2202116405887a505320a743d697ae99333ae43e9943b1ce6050401c86c1043243cca4787b12c3a3f5c0ed481f8e821444381836f0ec51d762788f6e89133be474643af8a5a661216bccd109ea0b5c8074399809a1e8c03187e3103e0e6216fc04d075d0b5e35b87d31e86334427c84f50e820b7c72684c301e2122416b92e70ae90b7e35b852b0fa63d0c9af8cd109f213d4a1d84e5082e10dc87f82df22324254669821901ca013464087a10f46209c3f190f107330e0c1cc83b285bf13bc0a48c9d19321d7416f4f439c56334666887410fa61adc7a190171fae342c792843d1f1611cc04b95df13260c9c28887032f51405e3a084c30ada15d42be876f09b21ca43c1851129123dfc23597e49e8733443e98fd71edd334635b8cd11c462df67ab900516f933463e9852b0d6e3b147a1819d034639147c580f1200a11cc2668ca919a210f476d4f438d6e3c8c0cf8f43200a38d27ebc7410a9e13b4b0f8729162d388627784f9071e3f323e9cd710fa5274e2788d5a8fa738843e989d307ee589a4e9c7d31c423f5c4e9901d2bea5ac4a3b81672a5e405a80ece210fa6274cb58815b1ead405e9d0837c93a73f5c71089d3202b57d498b4fd7a22a3f5c3e98e210d6e5ac4ba3816102ce0df44e993a122aa155cbbf839293a713d44e94fd7a22a1adc8028fd6a02703ccce34f6ba30a5e926d2cdb71b4a06ac7004e999ed63a640d48fc2a0173c0c75981ab1d4140162388f8a8fa738a471083f30a7a05940b3837d02b61adccb9915527423d5c23887d2a0071c749c25001821e50aa744c4d922d52cae744844c8f771eec3e3c7c716553c2ea01863304464892710ce2109de40043ac800f2a2a0d32710ce2120021d7c1be852d038203b476ad0dd1ece06bc74a4ec59daa38ae27a8f6e9c430d9471087410a5638ac3b784d922aa50ec8008759299a400c7858ec50725400e8b58e5f297e0e4a800ce211c5138ae1b2800f1c421d0471587591ae60b8c9d089d29ff7480c1794b99990a2e64177400781c6001a3dcc6970f713fc6b968fe897bb05245ee406182d601825a4c6791691247e0a5891e97b316e45ec45c78cee171a7f7c1573309266e023899a98930c24624435f86be64925ccc09917313f8e0a094ba976b2ed47c14b2b82822caa0aec15d33852c7e0a48b1e919716e44654405880a5f527f0c6ab30d9234629388d09ad7013c924440b881635aa4e7c7f7139d09a63a282689fb30d549bd4fd186be471a636c72518d93f3e0bb91d69e571d149034ec58ede3b146fc8fce9c4335c47108e6389ea4452723d0ad1e223efc4b290529c43391c8aa87410a5a4c9c731847108da144426e8e209cc714b49938e4722aa1d043e98e6302fa1d74742c32306f9398e3e9817d162e0c8c2768ea69c4350a47104e478d6e130c7e884d91d0a101c8b58e250ede5c24191995d1e553896007834c808b398c0228e25034a391a7ebc4f532a13a9ec6b900a85af0b5c7534fd18b0644526e0cea31b813c2e38c94891e153f3ea448f7f02f12c5e7bf817c8c1f183c5828b169f9b0144277916c9f8b13b48b585829d0b4554a9784c28cbb01340238e848913197433384889f731cac31687629f573efc806819f1d29136e5b0882309b614421c4c3892c1e14427cac3f31eef03ec2654cf39e263ddc8574c7b99e632d40d18c7a965325e45944f8b81e265c27c1c6630cb612127bfc77127bd3816b9e949d0caa38126ebc25f1bad37061ca8ec31fca401c6e090010072085c07483d323853dde16690549ee73d9c86e81ab1f7d2ece0718bb29edf442ca4a90949d134da41f78e892f293c1e35997e32d35185e1f086169127224c2e24e0fa20e383c20e90ec973309fc8d74b5797323c1a50dca1b16ad3d868f991dd13953af63288659051537467b08dd11d7a06247564dd19ec2064c6e84f619dea3f9c0c28f9c9e1f3ef4787818520153d769ca83329eb723e453a4f09ad2e29d2703d0031e120644703480d8072203270ed4d30d8d362670e8d8903163902197d395065d3886710900a9eaf3d0c8074f5181e24d8a7a1cfc1033a3da25ddd00d1c22061c7df4b5796ae2eea7a0c3f72a9618ca713ce271fb53cfe38282f49e670d341bf46018c022ada76dd09922613ae607080e3211524464888fec965b3ccc71148a5a5a6229476d8eb28d972cb43654ea9832a064c6d14dad8b3e130a669c3dd07ae438a64ec149029e3bb2393c3950e4e334c4418f971f5e085c64e4d999f7e3c440c58e109b2f365c7548dad1ee5365e6cb8dad030e36626cbcd971d713716c828fec9973371465c4f378f5619b2594cb2920213cce75a81911ce53cc67a281a520f93cb614193529aa300049508c9d07a23542795d9cb06f93c9e2a793a09e4306446f14f1b858600ca78cd69706f93c5e021837e9e170244192817887274034708910907263c42744c44d0d1e4da42288405074938de5988b7d31ee38dc43591c3033e0f447444ef98d823a6277bc18503263e8a778c14102963d2276cc4032d353b168b5844d2f16137c1f7939c96a32d4484b4e2b8ade38a2690ce2303b638ac0c28d2099a7) (ReplayFast.packedGroup 6 0x19cc8e7427981620d8c1b8897684db09b413c866c88d71ca429e42e38d6e02c41f98e91294a0b8c235834b08e615f40be4473913605f2235c46b01620b8c35b83f306c60dc42399115200a0302239c6b7294a3a44201843d0ade1dbc40f84732cf911ae058815b07e603f429e815b18e2014427d836306da236c218c70505e10b8e17180b106c60dc435b8f57200a231a171ce630d6e02c41f98e9106c60dc4a528403087a0b8c3b6800f0a7a010c0ad83af84de231a171c6b701620fcc74891510add02c605883af0d6e0b8ccbf83f30fa64d7c2db85b90b7a003c0f28d7b331218021d7c7d301620ebcb0f8d76875f0ebc35b80b105c665fc3e984a90ade40148a88f9518c10ebe05887d30e121c4c38a870109ea5e042b742e38d6e1f4c05896c30e02194c2dc8f4129421c2438a800f05c615bc499834c85c71adc3e980b12d861c0432985b91e82003c2ba86b70fa602c4b6187010ca616e47a0800f07ee51fccc194a101060b8cb4c856f13aa4544a4942e38fa602c4b6186b70e02194c2dc8f41001e660cce382e309521c4c38a8119075e27541d9c05b18c10ebe1fb94a10e121c3c9af900519350b8e35b87d301625b0c38086530b7213b47a040b3a0c609741308e6081631f4c05980b102ca5ac417187410eb2003c2b784d91efe0d32171c0b101660594b58800f05c50e567818e0103163eb21c4c7ff1dbd0b8e3e980b101660594b5884a9075e13d4170c36505330a6417081ab035a38d2170ce45035e3c8a14cce7b1eb206a47d64281852e2d2455b40b3850202cc80a829885bf1954333844e85331f4c14080b301620fdc35b96b12e8e01f40ad863b0e8a0a642b685750a9e0e241714299850202c405996b102ce0df419186b707ee01f431d874502b65d1c3e9868d1e4a4e8498684d9080e250c28899730bd6113c2e897a8850f0f0c400428181620a0405996b102b61792140c0b101660fdcb58815b2bea1f4c17082810ada0e848a8802b019a397a140c0b107ee1f4c059959f0d6e0b84ba385d105025ac40b3837d00fa18ec0ad95f5082e122472f84311eae0a648d982df117603441438e0285c30a0405880b32d621adc1fb807d0c761d140ad97472bea1f4c170856d0aea0b8e3c087830c36177a170c68d089e101472f4281816202ccb5886b707ee01f431d97472bea1f4ccb98e4d22a2489434684370ade1e04b8341c387060f441d940c5832237aa061cf211dbd02ce0598e3d0fa502ce05887590ebe1d041fb87d30d6e02cc061843d018a18dc1408fd71e4a1eb4b4685ed0bd60b840e142818fa613b435b80c30a5a03143e787be818b1f4c3a080b10eb2030c21e86b70ebe524c0628fd71e4a1eb4b46846b05020b86171837c8503088c0e1c7411c2e1442062c7d3018610dc35b9493016208a403c8759287610b421e83f726be1d7c3a591510ade1db40e1875d072a320406241c389f213d471081c32d2602820e1d5df01323882030c0611e8d03163658f57194613c471b40c381621d64296874107ee031406187d309da02cc05886b707ee031431b87d30e821d64a1d875f0a5a1d2c7ab8c271cbe13c45b38dc1038615bc3b691b305be160a0e1d3d522a20b842fe84550d62586c01580d2818b1d040588759038613bc0628b171efe4ccc1a640c5838613d427780c50fa5070e05887410eb2070c14085e5a97e397a140c0910f59070e3e981c31cbe3f5c68541c38fa61d040588759287602cc2f28b9d044608a43af852d164e3d5c27882811d863f946e48f7d1fa63f2ccb181c285033b9414045e5812e1eb2202c40325fd0b7e170922485033d5c11482d50446081c03c83f71d460b7c221961b0056032c06682810532321216fcc95184e0e5444187271f663ebc24882de81871eb4048893681671d040588759018618b41fb852d0d1a1f4c22285df334a02cc3d684050bca160c30dd3812eb9179600784a9a37215ba202c8a10fa50b5eb4d84f13229030e34680b10c3618b43ac875f0a5a1d041fb87d30d6e0b5c02884ef09f2020c20280c30f9e12a42768f250f5a5224171968d2aa60a2435a44ed89ea13bc062c00f00b9030e2968051010613d42778741126e03fc02e876d1f9a031406142d7816218b43ac852d0e821f4c35b85e50f9e342c27682d70f7f38cc5be45e58fa602c41fb861b0bca50ec346862d082e1d643af852d0e821adc49b84891d46397c45d87bf0ede101c33682870d6924de3d680971b191eb6792948902f605e4192975c8bcb1a34058862d0eb214b41fb87d30f5a10dc2f285de8f5b02c431687d30f5a22868a887bf801e15ba3d6c7590a5a1d041fb8fd71e4a482ca44806701fe03140bc817b064a24ca2f2c7cf0952020c0288c7b1a164e048d940c389de1d041718fcd1b9a030c04c86b5139d12261ca8937200e3f6c7618fe51b923df479c8951042e01243d88a010f7e3ff445085e48533335c0ce8cb481631f4c14c86b707e602c4afa84cd0a7a056c0b399732c5212243d6881f0ace4e84060481fac3e342a3d6c6b705320fcc3e980b12c5257d4cb9853d02ce056c24484cd086e50148a8856f268e1adc5948b7d1b563a62244c3f3099a10f4239875d1e4a12223aec473087a45442b7876d09133b6c1be42d79efe4c3214ec18b03b50a667b787d309e613b405895f5338e3b142a7961f0f02)) (q (ReplayFast.packedGroup 6 0xe94229425192d225ac46188750d921b1c3398446849b13ec60342498492376c128901a849309341248dce8607054c18147238e461c9459e496b92d21e52337c2d1294912ce25999608cab0d5c89d89ec89672b6432a8f7502ea12cc8919158896719547ba896b0caa3dd42c289bb096612b4bf08a4b13861aac1a791a70cde26dc52446558caa65824fac9f51432282439982b92479195632a8ad9a22a129c2c24655a22a161432a94e908e23eaa566d8db13b5195688a86550b090e3e1f683e7071d195625684b30caa0d744e1c9d306f119564dd84b30d5610343b789c30ca92a26c37866c937712cc2568a888cab51dcab88a752fc219544dd46098d021822544cf290ed22a1e36c837e93a70c2c1848082939f0d2454349c38d0a5a34336986f2fc926ee50c8a7913d21ffc50449b78e3a2b323a9c73323da1d4a4d9c71f0ea5267e4fa983515cd25aeab896ef14e9254634b91fa897b42f42738f4a896f12f425b8082926f01fcc3349339e024284166903c922f303450289e50ffe2852487ce51035e3cd246dc6570cbe1b8246bcfa91e02062c6ff475d8d56129c3ae92ca91ab3c4c7098191201d0b7e16f84552e7122ee7e08e1303163c4a457cd8f1c9d225644a8ebf1b8e062c7bc427986aa09e2450c6ab007d097645088af04ba09846bf48af9bae360a450c8a1031622bc12e82611c7122be71d825f1f0d228656c8ed704be386244ac8951d5e061c6cf4895832206146d94883859a092c544481f8d1a5bd2407c6890cd6090466f8453097a02d21a8c351318d201632d8653339e1b6a3ffc35529d64514a0b47d381e2270a3e8cf652ede3ef23dfc1ad035e3c72393c183121e043c64f453387ee0fcc36f439987322f5a1e5c3cb034a068c73a43cb9ea6069c7174399873206940ce8fa687333c740d08f5286a30fdc1f986e285c743bcaee90fc855f0d446a5405983ee0bba00bc00f00b21d041cc870105c61d8ca65865b0cc61c54329852d0a560f2c15786e1251e0bd400b84f52cc21c9a1e5c3990ade35c2171c75f253501661a6839900b20b8c46b915500ce65c446a42e381620d341cc8a531aed01661cc85b90162301c34e87392876392c19a856f1a3e32444d98d6f00b214cc1714059800200f427a84f100b232b46538d5502820f2a3aed67d09051ca6028804f25b6231a2f2d2772cd90ef6027805509010e66295852d07320ef43a087291f02014488144fba1fa534483243bd801e0e6439483bd06c614b429583710eba13ec8aa91f50bca445227dc36309f645442be87adad2a25da27dc363016247d45298976877b0e64394852d0e8214ac1b883630eba13ec07783bd26c6032c3828241066513ee394874109f60e641b883630ade3a9a394c729073214b429582af86da0d8c3fb8f8085530aa415780828e53003c1cc852d0a5602c4394475d854e22343e8805101811ca66078b81133e223457d880f15751c9e26c98208d97226451f46678e4a2cea300d213242a1de227dc4f522050e6627d8e250a5a0e643008e248cab27ec5078a4313da194633c97ca8c031d6430043998dc64c9c1cc46098cf22ada300c741220613bca1e4511a866384227dc0b10a2638941718399036a2fec5a08abb115e453a1ccc30d2a690b8e00780b1181d09ee97188ad22f64e8a13cc35715c508563518683046a53aca3292770dde4c72067cd15137502c605880cf2b4216dc2dc86b706da0dc4cbd97f90c1209e4000803d0b6e16e435b84e51a0e34dc67897f91aca08540a78b5d1696124c1cc89d31aed09e635b997b07e614f40ad8270819f09e406782e301621adc1b88363001e0d2c13d95f528761acc27d915526d23c2ca02911509ea05f4288972511f625e45db45118eda1a3cc728b2a89f71acc00795f50eda1e0c27d84f10afa3a7476c856c89f71acc27d856d081a09bc27f44fb880609bcc8a4279819e09e4a1d84fb09e20b8c05886b706e2003c9b4827b2e8e53fc28896971f8a5c92288c6b726d25d1c2898b2b0a22381c74f45118d6e245ca218b6c818b031477644fb819e1db413c878301620dc427a86b7001e09ec27d854f0a9a09bc72f44fb8b0609e227bc6711129136e5b0972284f34454067800f2bea1adc058827b0eda1e0c13c84a9a5fe09ba1dec04f1c590b5e1de8032819f02c41b18371019e15d480690dd05ae13d40d28f6685af15d488a40cf8162033c1b882e305ae12a42b7900d1ae652fc70285112962113427a83ef1a9e3d9c902819d1f7d12a61b68363100a100c3b7857d22a25a5404b82a70d6609bc23f868d09ee48e43d6852d0e5d0b5e06780b106c60dc417182d707273a5480681a721b90b5e20182d701621adc2b7876f09b215f48a884ff09025a5c22a84f909ee136c1a68325126209ee16880430a79033e05880cf2e4a0dc4171857528760e4a067c0b106c60dc41b682e309f6201406783e907ee0fbc13d84f5268249648fa946b004e09ccadf860084f702c49a1946b09521132067c0b105c60db41b8836309f6033c402804f0d6e49649a191f528d6101413d8273111a0584296815b1bf215bc254876f09e2380c9e6860199023a8c80586011b4918b68c28e528c37068486f460192d626da2f2c4f50181144632f86510ade114227dc27909ea02c41b18371018113b6b0f97a4891319cc8fb8cb088e7) (q (ReplayFast.packedGroup 6 0x37d6a7982290d1a3cda33eceeb1df509660ec867d04b137b6804957d1bad379624891690b2135a66b485909baf44448898f0d1c1a153c6e7c18b1f753736ab8812b09c245aa6e5c3ff1209371ea4685ff253d3706399871d315d2d960558ed2964749745b249cf8682273a56bc71d24f5267e4cf834706822b5a37bcaa10dee2c8a550c34306720d1c5504dbbaae25e926d9d57d1b3136967c08376912719c44494d95817202ecb5397252f7e00ac014807b00f21b8c354971d0c71363eb8e82509b1b3ba47ef81911bcd360eab88a7499c714e42d746f58b86338a378c23307fe360c37886f5225e60e26c1c3ff239a5ec442f86ef23610d7e3a3835e9b0312e434484509aff1ac4bb84b35966a0d0c55748b18d620a3a2a3c2352e6a1fa445e917b1161066e1fe819b067a151a6b9d7a52a8e2eea374c60d1b01151e37485469ac73fb46fb81871f4530c670890c7032e3c42223c44718611bde19c833d15290ee630f83b88c971c745c145478dea1bbc37b864b0a8d33266649942938f020c7c089c6999322fc3cd941a858f219439086710c1a0b1c6644b1b868e0d0458d4d55af36465c7f0470d8e1a1d925ebd219116e503a469c4c9244d0be631388d317ae1da2110c22105f1353e30693e2924b1cfc3588675124921fe43f97ce953b19cc38e98fe87730ee4bbe4433817602d454e843508661a2404a844a96af2d5c7ff4d4b9a9606240c68ec09a973ac40c98f7a9a3f3e847688fea99bf0b741444ccd999a33aa66bd59919c1334e77d8fed030a3e8a668d731156d31660b095a2863b33b4649819118b10c6618e8fc085870b0c18c49c39386431a327c4072b710b0e3278dc70326367a11fc1db1c46061c75a41cd847e0b0c0e64cb5808e1eda656c6570cbe1b6a654c0ab1ba5329e7cc8eef031637b2614cde51dc2062c7c74b4b97fa2d2c6144bb18892639214ece73053a3ad248bc76f0cae197c20397288fe3245c3f88ff2810f021c12f8bb099471fdc7fd4c9f963e2bb475d4c9d80724e7c63c4c99841a085c82c4c9587d6574433d49d580020e444ea4c81a10e157a63dd85f18212f5e11381de976f01fc03b84ca8037365400d8dca8f7f1efc73a8f5303523e9a3dfc7bf1c8206ac7174b37966e145c5a14b7d96fa2db40d58e309763085ca80448d891a403a5cec62b0c52020a30dc61b201d2e3e98086d70da259f25bec1ad16d9245e3f8891696db39dc7d481a91ea92d9e30e999a800b11fc002848096931d0c79f8764964f0fc433d4ad981c2036c6c14acb932600acb1c4a4f949e0684c8b4a4f9f52069c72147f18fe2293a532c2ad2d29293e6548f1e907303f436c883893df3df472a81ad1fed1fc60d0819d1ea912f686f81a51ed10e3e6b8824c86eb2b2c5be8b26834739dc7aa81a31fe5093688a824d071e12f40078bfd2fc23a045fd917717ee0d641ba44bd849a12f41c743758e3e183434b980328ae230c17d887529ce0dd225ed7e116f62fec5ef8ab50fe229021c7c24d097a50641c794bf1b7a29021c7ca9b071d12f61268b490b02161423d84bd02ea52fc89d83592d2a0dd49ae8a7514ca27844f796cd13fd12f656c8b671536293c25e90c2969309345a48b6d252e0d641bc4b6d849a2db45a44b7d95962a3e1a38349151d2db61ac83ca96932d245b3c10f02aa3d6c5204b4995365c7a1e5c3cb1c125e72595c7690eca1caca784b298bfe1d4a593c9ff068a2782565cacb14ca0d0c5a94b1d8e86440a54dcb1d164e0d1454d4b1d96a62c7419f8a8e964f2b2c19b8b8e96432924571c51714792a7607b8a9d2d4d09264f3851713b9074e124903103a641c254ed3952915280e8888f6709ce43f248bcf7903563cd22aed47522b1093688a824d0b0112ce72d8f3b03463f22126c24d0aba12cccb08a890abe1c0c8ab455db2c20934259876f1512157c2ae87030e16245c6e895f700fe01dc4d084cb08de0c146de4917849a3dd486386c9959a292a1c7cf9d1cda067c7f34305acd202d2126c24d060a6584b8991a314e90c1612684b3060a2a74cb04305b2c20c1412684b3222a5c4c245800f1d02608c2618469122e2b8c1c7837b052a1b221c7d52b069e0d9c020838e860b658412684b32e26280c1828a9d86b244ecaa2837b05a2274a501d0c713eb40340ca8e10938740340c98f10860b12cc1268305222a5a7c94b80c0860b44544e1858508d20c34245816b218e0d741a782d9137636ec507944b13ea0cec50186730c0e0c12548c68f2f151e365488a148cdf1bf4b2a44df95222a741a18b20871f275c55b984113cd0936cb08b27049a0dd407e84b3151219bc0bb81752a9a00cc26f96d9071e1614a52878d0d1e1bf438285c92df20ad2337d713001e3a04b5682951512122cba095711e12245c3378df50d931b2444891273006625452a466f8cde0b4427d4b27849a12cc1ae837f304619ba571c5ff2efa25e2126c24d32c12b66a5f809731ba29d250cc6730cee27a2126c37909662a243b7835906ba09341bf866f222a1a344e18a18849b0d74259911506fe270c2c282d1008611a41264a89880e10342614a199ac65a3454449c388de16124ddcb6312d7281453b833b142917ee07b947684a301ecc38408d84060bba045c08d01162212126c379069e03f414a848b219e31c444687690bf6094412644fb8d1e) (ReplayFast.packedGroup 6 0xdc472499c7153e160cbcf85811dda15ba509c17d05ae10cc452471186d60d8c447443385ae102c0e482b302fa02d405d868908661c441b88a130eda3a7c9294a1386e21bdc6a28371056602d405d86891a8657b2388c2b301761a2405a840b06f20d343b68e7f2bd910ce159939508160dac1b18dd10e22284c21947118e02494c76442d783920ab4158918505ae0d8c2c085830e22380ca1d8eae97335e6c20191970eb90b5e0e482b32ffe0b067158c44839305f40e482d7199e3a445cc8ccf05ae07240be888f30220da42c0806702fa223c07680fb0b06392c8c68251053a0b046534b99999e0b5c0e4817d114a2e64c084ccfaaba0b5a622c17d031306246b1440b8d56160a16bc1c90816333c6228e09069a385c07d80ed06ca16042c1806702fa0e54160895504a20a1cbfa42c1853a3b6c13c80c9051e3c1c11c82c105ad385e0e48ccf1dc138260be837f01f6376c128918d1c71376e14e84df0cf931162058c45069a1a1c9468582999f3b4c2054cbd840a1d2417a4c4588160dfc5ccc0fb0dc6236c076807900f6160c2c0928d30ba1a146674b599dba3e240c58dda953f2d640be8eb08bbf0d0c19c8a9e881738240e485830b023a949d692311c92671c0e080691dd2102c26685df06ca160c2c08e171ddd177e771817d1d8218ec14e8c0d09be5f0a205c1c90b063b8c3b69231275a16040be868f08063bb41b28b9908de11a46228cbd12321e143478781086e102c2ef863d1d512e66771868f0eda27542c18b991ddf05f414c4eed8d1e1e1c8c686fd0e06143423488232f313ba60e48e090b063a94ce38ee31c92160434388a1259611a4b328703266d3b962b6878a9dc705f41a68e389d4b38240e48ee09c135ffc0e4817d17760724bff837f1d4a15b42c091850e22160c1a6943b1d5e1db43478403025604b4c0b802f005a009c03f807d0c76077c8f483a508a6113c3c08e089d4b16048c287110b065ffc1bf834d28763a944504ee182fa229276dc6b308de0a7413c4ed380ee04b2768cb73118d3a7e38095ec9cb303ccc0841c982fa160c2c081c9275a05740799811338e3924a199611272a4b2c201802903be3a8c3b6868f235a3a7c1b28e590cda1acc7014e9f8d1e1db4201932b0e021c0c74f866c9d4752fc1a686f71ce23e8c0d48f4e9c9705f472541c99da207241b085810b0605f41a6876d1c5652fc7298781336e3a8c46341c98b063b441a68ed71c5605f40e4856d1ca5072671585810b0605f4729834d1c5652fc3c099b7088a0d340e484f51cbd07267138e63042e23f41c68287167e1a3c20b876d08ae1a840e482d52f4e18cc76941c98392397c27e85030a02163c38c4ed791424b2cb534ed39a420f749414ed18b02160c0be837f06f63b448c68e2b1ba266dc4508ed305b24892769c6331a42137c6694ed186fe05f437b955d19a532f63d591eb03cd320e6418cdd030a32f2764c56f19993b1609e802d0222541a6c9d5f5338d30a66c98c289c2f11ec70b4ec1a80a5ef431e4ea9a80a1d24754894e9c2f1d2470b82f2994f137c6534ebf8e2e5962758c5710dee327a757c3c312253aa60648e769d4b11a4b324ea38a02163c5b94e9f88f2599274dc0271ced3a1e8608e8720ed3a6675e92348a433c040c88ff289370f7c943852088b3116424d4e9186de2292746c6f719a53a1e36090ca85531ab415494a8968f3bc45a34e19807200f47824db7a30a55c4a1d812d00fe38620cad5711b9106260c498311ef906260c481951b6d3a0e7f28f97030e37aa73ec6e30dc20fac35483c69cef1d247fd40c59cc65a5c0624e6d973a1cba734d6c5186103160628fe49cc74bdc7f24e61ad22372272dd6751e5e1da272cd7f9330e2d52727ce4f26a2303272acef7031a3df26e4cdc91221393eabc90109b933aa46e481971d8532ee1068cba9c9b06247594e4b8ade34067888fbf031a431a65dc1451a012a865508cba9c83162cbf48fba8e231c0c388870b0e2646da71ec6e30dba1aac2624e3b8e8259dc286476b8a4e1daa71cc6f70cf938de05983889c6b40ec83c824b1bf938ce32c92c49c631aacb4e86e09c5f0f541ed90e29b6b3eec0c38e0c9b5303d47174d939b26063c0cb8ea49b27364c0c68da89b4336d40c6818f1b4138be5d897289c5b17ccccd4e2b825a04ac03b96229c431d0409b4e1989b2142428587451139385e38b850c9c1331148b64e038e92253a6f8c20b042e416a6f7c3d907a6438258fc7712f41273e58f89ce9b3709849a743bd877a0b5c2404d4d8a12015483f4d4b889a5c8ca5f9208993f37c47018f9c95db0f7c1e990f4939f2bb464f81471d350f764e78d4b220a0f74872491d809a011c7048e831cb239f448e8e86992b17b44aa4bdd992a17cc4aa4aa19542366c0c38eaa954306440c28dae939f0f7c6f746a197ba1a8470b46f78dee2a844e74a979a9a0d0c19c8493152d385e7ee814b029e3aea6f7c3d907c243a26a5c3db07c6439a24dc3df09364a14290440f8b72103a312c52d0a56020a311c6230c49251e7cd8def03163bca40fd5a519c11d5e4a38ec905923b8a0e4c7570392207a00dc01b0496552235ac5eb0d69347e6a58d1e9c1301340238e689c0b0f7c3d34137825a04aca1d81368a430f7c2904bb181ea2ec2701c18b1de937e67768f97031637aa33ec67d1f45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74e09397a4821b0f441ed8d528127153cbd2401b821a023c049801b03a60a9414881da8593303426f89470e9e37a2092c15729820494aa98f2a852348c48b296891b264eb40da918d0c7a50cc61482c91bd9076e15281d30036043491893ad036a024c047876f06ee34041a7854d0a960b8471c80f31c92671ca5f81db339e18ec1c785eb272a10d4a1941db852239cc0ed818d1d0d0b86680848b26be19f454d894916c50a960e9801b021a024c0478365054a0d34170990f28650b866c99231275a1dbc170854d0a96159c3c18781329237e41ca8dd70592673c31d874707461c640928e4905ca15f407682891c6e106413c43a3874603b4177808d0bda44c21d1c38f17ba0bba1c7c9130ff61612170cf9326d218f488882c9853a30343a78e151f86062c78a42a5a4624eb48c58f7708e20b820e9c10d2ca2074a148cc0d16c65f0a0e9c08f0a9e024c0e98c3084bb0d545bd41d3821a4eb4a57808f0126074c0ef854f2e8248c41a6936915220e8c856887d1c223c44849888320a5074e047854f0aae5d0400d810d2462024cb448c31069a4da427d401b821a023c148801b01e63924ce381d304ba152ca19961100561a249658e7d04fb59942c2425da4ae245cb35855f01764e54bc241d381e648c423299b72cd6129c05d401b8522043491893ad0126023c2c7868704ba5f848b2925306ee46342a696290dfa1c0400d838f007d006e9d681e718521adc918876f264e03ecb43813f126e38f42be86ab08d2214431c85fd04fa074c00d8bfd16762bdc5bd874d1a8d006ea4d8b370686006c65c41d3928e2d640e985db042e036c15287f9100e46a416582c91d9d09762c78687011e0a4435b810d24624eb4049876f06ca11ac450803f11b6201492085850d5259aca1884d90f0258a432781571c92140428194c12aa6592c06a8d49270230b412e8df907123264ca48e3702a60f7c9a7425d9a922d642ed85f104ba37c40d682a31d563ec46d78fb51f221ff40a583d31351193e9208e0288d7163c0478291021a48c49d6918b264e11ac2b39687053117c67d28dfb03163bf22edce3f1b0e062c70d446bacae3f549b4870308d6157c20689368b1f0d3414880931c71132e1a998e3068e40b2222c937264d0a46148965102190a46148808f0a9e024c6184291811e153c0869231275a0d941a693690d0e3f5437e870505220f76370838f8dc60c163548638852348c49d6918b05e509362f88632821b043404783050a9e024cbd2410d811e0c142a79741021a15f43b788f9005a008412693172e2652fcb77807b00f20a440ef838f069a1a3c906956b074a1cb48f485db291217bc400424d91f200842a7857d0d560f7498b9713052200fc1a6824c87bb153c0008391158a51dc2fd942700f666b42c7430581262294047810d07ba11bc07b83052d4d0f761ee808f01260dfc1a684451ca50f7608683dd094e5a9a1eec10d0d5600fc799410d8126023c086854f07ba5e92235d7a30c9d0f76047810d0a9e0f72224d317069a5bbc03d9369125d0f761be837f10de51acca8410d812622941ee808f0b0a13640868a89098610fc2af410d87ba0dfc047858509b2024c799810d088b1e0c2b38781017202ec015802900f601e4afa971d0c7a34846068bfb11fa39049a843dd81262294047858507ba03dc05d99b71d110f761bf808f0b0a136446d855f069a1a1c16ac5670f02365211fc0512bfe04e4736415d91fa38bc6f7410d9d125f02049d5712afa1114049808f06fe1124095812d287600bc0168027021a01fc03e83a103be05744d082d50afa10342af87810f065c74ba4823f181a2f945fd9351282636d216ac445011e11240969185012650ec095802d004e00bc03f83a100fa077c0ae89a100ee042c086837d06fe0d742c28cbd0e8e4f5417a878107ba65845fd415d80ee01f403f837d0d0e38f4bd386390d521b8449b82d502b9112622280930aea2eea222c08f2afa37341bf856706990f762c284cb122617cc11f42d78ace373216ac35d048505762dc876f081a50b2049c09302ba46141be81c986ba0722136c4e50b090726ad38e5e8127042447c408f82fa0724047837306da024c0c440c9ad0a160a049c1c901ea023c1b6837302fa160c05a9395017600a400f802726ba374422480930eda4cac3808da922de1acc434409382fa3a32047c093011e072407c99c71c920dc491893ad01920b5c0be85830b0238e48c68eed0c7a5a247608e39231a19f4ca484df1b42286c2498b4a8127023c0e480f91c920dc49d682d702fa160c05a939501760ad404a86b31d461db4995868f0e0219b2047c0c902fa2294136837901920b5c0e4817d0b0616047299725069a1db4347931b012646b422b80292d5e105c047801f01ea1e04cdb844505aa5bd4319846b09ea140476c891d056a081c31983dd0d4223f472780e71c825c5a235c74905de09c41798d85043e09d4102443381f25ffa064c5810b0609b4715817d086603248c2812b302e00bc73b44338b02461413681c905ae010c094802f00423a6a160ce152022061c7e1426d85ae07240be836b06c60b043888dd101ea02d405d94bf336e0254224817d0b0616041438e8d0eda463499586330e02334c68f826d09be0b440218dab08d6393a160c1c906c60dac16042d783920acc16b84331426) (ReplayFast.packedGroup 6 0x319c3b14043863a010c20c8ccc863b1edc18e87b7187a17342a3867c8f6f66dc36f474daa8e063a36fc6df1aee17342a386530e9a005c2a6891b2c3e270a3a6c5470e9a010cb198c3c8e9b17342a394bf176a161236fd43b0b9919f600b96328c9f4614cc545fdab6633aa2fdcc6318ca061462f45f199ee345a2edc6630b7a16ec0bb913c8ba3355c63a45478a8e35da2e6c7090e024a522c7cd11041233fa2aac3610665153666b9599196e063463f45478e121c046b885932529063ead2881f1886063c65b4533867a151a27dc34923c24f42279d9ab33122ada092c65b0ca60492265c65b0ca6132c36e44ed80da01acc88419199e2325c0c2819119aa5a5c62e44cbb33e1b8225bce0d1b9e3c32251ce012082092c83e4477ac321884797446b88ee1aac238967d0dc1112686a858b21b110ce36798b2885b11c4261439593ee0e52205c6850d121734ab086e285cb36d4804412589ea0b9200dc76f2349000e00181250e2a199400d840b06625c4c32d86532d2e16e42db931700f201ec31c86df2dc21c0499585b70b72350cbfc8b55068e111a20cc00107225bbcb898dde8817049400186650e2a006c20583590665102ea5f87090cb61c542dc85bd31f20c8cb4b91e301910f9664c898285c34314786818d1f75049600d8003024a0b84079939523fd0b860018e2b05c2000ca5f8125071e0ebe4f781a7034239121d1ce2b1ca50496001965100360d64001969706f60d2c19a8f192e2604940488771297e0304af5810f252e2dcc16e817b131e1c6c1d1857d212665840598bfd161a2bc458587330ce61a64a8c41258006006c3b896ef2d2e4c5cb898689259601ec03c80671c66236c37086e3072a160c35486390e92153c7e785d10895000e09287150006006c332833106660d9462e8cf1030e3352092c125230a000c00d83af2ffe03b41ac8298875f04948c2800305c23b32092c00300360494a0c42d581f20ad2092c00300360ebc1b2990706de0dc41a593ad24620b543b8925523fe097432c86610cd609048c58e4902ae044c6cc8a53053a094431d8747024a1744c5b43af8006229216ac01b00060b54a0c43958b0248ac2c242e58a662ac216ac00300360b8416a9231275a0dc41b7990724aa47fc12e918b1c650b56001843500360b84001990706fa0ac415688a5230a0972110d58b188633840cb8c7e81930884179408f813e155c0bd40038036000c38a866505c20cac1a5961f1ae1010e62b8cea8007006c001808f0a9e010c91893ad05c2032417293310c7a160c2c09405227645643a4911d28e90b2659a834706922a2a064d2310a9e481416485832f360b54b0f40438036000c04780c9072a44ec0218127824e37221cac2e100060dea172d61f011d0b861ac801a8193153cb65920525b61dc420582c90d125a3401982c501920cac335837b14ca160c253979b30ba587c1f282d5a6620e92064c77106520322164c54f16ea15aa136c0fb233d097617795510409023e0018e691b06000e00d834b2c3e023c1b8801b06460974b2f847d2a7a0c9c14588a708ae03b4ce38fef10565a7c1b790ad222221ac7088f67221243f4071800284bb023c1b78371275a48c4b62801b06460c9486e90ad0592444412e8153071a3c4470890931d2a442401c8c1b042e09841ef924b0f6e366c4298457092209b428e42c9a46257aca4b84f305e509768c58ed4812710f42168b1e811f006cab8834b09d9006e049825d011e38ac00d84330311023e0499185011e1dbc00d836d06c60dc4715825d069a04b4095943b00fe01f403b802f005a077c16482b505ae0e844d08bbb1d063d8c2a687832f4e5d24160874f17fa55941d742c9804e01dc1b88363055a032c463425daae2024a04ace79160a3fd2049c01b04ba024c07c8e49012a52fc1b5829884bb0254049801b01f2671c1b8837306d6023c16a8c29275a48c471c918d22ca18f40f39689059219f46d083951bae09743a78a9716850b5600d809306e60dc407c8e4906d60b54337925285ab006c04983711c72025600d9697261a006c04983711861024e04980950393334c72a8e4d1d85025604780930a9e270a049c01b011e0d34049969726365c9404a82e48127024c452401b80360b8472c955d039109f6bba87848393023c170827d00360c24185841905aa52fc0e4876f06f60d342248d2117f6394c2b38781017657d4ab28ed08893394c2b387830f0202e405d802b0052363a20cc0f72d4e106425199a485ab0b840e4827d011e0dec1a686871dae161426c841911b60b542af4419b36e5764b3543a3a97e0a221c7cff71e0606147d641c984fa006c16d81c905c109f6047854f1386006c170808f0aaa23e4010810f071e09f42a785572e82112213ec0f7233e17ec4e983f3094609f21c7c2e111f2008404785550a9e155cba0801b0ede0244184830b071e1b8c98b96ef00f61a24965844b100a1614a36916c871f12dc2fd42e180360e3c20c83a3275a48c4c08836f01f6557471c918d05c11196265899e886b55744524419871e006c1d1923130220dbc07d88db1c661b8c20c955d1c7110668c688cb2be10e8e00d955d114a0e3e00d808f2346153c1c7836f18610e3e00d91a30127024c04742e58ace5dd499942e18c7a376a152c43f09850a4606991df01a1076e37194ab0dc1)) (q (ReplayFast.packedGroup 6 0x55e42f8400b8016016c329870101421e1a02dc28d0016194c38087870b5e016c02e811986964c3202ec6530e021e1c61e83b32b420db41b189fb1912556202dc569084e5bbcb928043017601e403d99110ffa17f4a5f867d0b12000401e85b90b7601741d9997f191a320c2fd804700b60b74684849f2322115c1e38ce519160614662405b8ca61c043c380b901765c94384865b0e2a16e42de836126e60322005c119063a016c4ea800b0b2e1c2432d86630e26194c2dc85bd0b7615ccc6685db1ad667347c1951d078e63d404086db03be0884138431d80b6002c3848715063a0dac1b982f2863b196c02185b70ca616e4370805d0c66106202dc66502321c5402d98f906621c4c00581570e12165cb0894bf004e3e0c09e850731ea350c110c6f70b99016e08c800b0e12165c38986650e2a142c02d96132aaa158c623804306d20174ad08b4480b7002c2cb99b500b5046600580a186de0dc402e405b8e261c2428587150b7216ec08c805b1f060f3415d85d11789002e05084a10016461411083b32b4220d44fd40a1894227542d784f3014109c64ea804300020e442db85b9189a0c7469f8a1b17710286250800b0cca1c540c783310ff60284138818f0cca1c5419887fb014232bc2e081988143010c32d85b70ca616e4370863301411286250918509425554a5f8c608943002c2c4854731f215342fe867d008616dc2de83b328ba1734ce783eb0dbe21bc02199cf00fe08b416e84a08b9b010c2c7c65b0ca66772250c0f50b6e16f4a2e80430cb6194c2dc86331e5e1adc36f94bf2f7e105c2508b5d19ce037463244a18b9a1edc0dd87dd105a12842c745cd800200f403192a11062128467345478016151c2d7854f0b9917c602185b70b7262aa2e6c66522b205f22a3c00b0cca1c542a683310086196c329854704e267742e0c0430b7216dc31987090e2a194c2de8367248203222a3c0430cb616dc32985b90dc218cc3a680a1b2fe25aa005c5af0016275405084f38a9e15ca050c00b09e6151c1b685af04e2198c3329201014203bccbe989b01a1151e332871500ba468c2a344f393aa16bc2b9854f187a232c1d9c0430cb616dc32985b90dc218cc279400b80160a36aae918504e20176021865b0b6e194c2dc86e10c666752005c5af0086196c2db86530b72017400596970dc218cccbf8a532619002e33287151106105c2fe867d0b12010c00083910cb616dc32985b90dc218cccbf8c0d2ae632bc14682dd00160ecc02589bf19ea344a1d9c0430b7216dc32d86530dc218cccbf87fd000200f4031883109423592146c7130e2a04641d9405d8bfa16bc2c48043000200f432d86650b6e194c2dc9725284e15cc37085790a9e15dc319997f181a291cab985fb191a320c6308a5305ba0b6c146800b04f246445ec40438b824a3c2e0806900420174021836f195e233c09488348b83170402e85cd0b4a67222e6c5c100ba1c243808761102e1d922e0c5cd00ba1c2438085f10ec6173443485c10be2212c02e48698b9a017438487010be221a43b1c00d0ec521a62e6805d0b4217c4425c1650e12196c32987010ec61b84cc181c08be301741b985f08b8301742cd8d6e863b000467d85c11a7d0176186928f1ae20c743848701061a1d8c1168c6732f6194c2e6804300020e4433185b90b76568402e9543089e499431298a30dbe5a5c437405d90961c0402e86530f0e15d2425c31d0e121c0418687630b9a0fdccbd85311f01033e00083910b6e16e4cd580ce833300042db8d431af631740cc8d06906b350c64b82cf1a0d17c6021875f1a7265fc6578001072216dccd58a6889e765fc5234419995e13ca18ed98d00ba20d42e6405d9ae2173400b87090e0201740b0955d10d20c7200bc527002d0c7629a83f70ec501763848701061a106418e830d0b9a10642cf85f1002e003c1be884b0b3e196c389994b0aea15bc02e91ab0699212e186800f0b9a10642cf85f1002e167c0008391337a15d4bcd85848be31c2438087630b9a005c2db85b922be65da20cc30d0e121c043b185cd061a0fdc47c84190be2212c00780010722198c3299697316d212ecbd85cd008614c446f8f808be3173432d85b70ca616e437099770be2005c8af45f18b9a0c3432d86530dc265e43fe88f90be2212a47cc65b0b6e194c2dc95a104521b84cbb441980860c342e684190b7216ec434801731461b7c43748cb8cca1c54441c34d06c60cca437c00119e235946838c9719aa34dc10989a32ba921a62e688518b2635da20cc30d0b9a0fdc32d86530dc217c43fe947f08320c34cbc85cd1097010c2dc85bb0b12149c2c998a31a1e000401e8ced1a66324c0a58d5089e700041c885b709e51b7e36f92211a1d207e00083910cc6194c2278a2315363132400cb5d19ba038462147fd96ba339c0748cdc821b043400047fb99c2330c0ce8ca48f6f33641048cda8e9b556c69f45f18be233dc1088cf88dbf01340238c6a8cfb00041ec83db1ab917f6ad5959a8aab2fd45e88c0b10962fa22a3c5550699010e2a385cd0086059499385cd008605942a393ed0cb6194c37080430b9a151c2db85b90e024eb4cbb92b280871734021867d0e9a19f402186df0b9a66dcaa385fc8cfb173402181610dbe0fcc2a38419802e14d2021c6df008608842a696911a7a33ac0c98c90863b) (q (ReplayFast.packedGroup 6 0x1a5c01e467f8e860c343b2867f0d6a1a9434b869d162662ec61a46b582de3a3c5f4467f869e18fe1a693f28bf305742b185f90cfe1ad45a68c13171200f41aa86490c7e1df235acb1b0ce61d0c18687690eca17fc38d8777116a21d434b87b90b7a1b1233fc65b16c61d0c18687650e361cac5f2816f2676464c5c8465b82de11ca2fcc15d0663158c2d7858706621cac186888b06b21da41be8c552e02316c8dd99228663593c19844d380e22ce21c7c4d32bc905760ae85732c1e17e41c745fd9456285c4f9867f24de281a2fcc5770cb50e3e2fe838f0bf11a563ba8419276917e652585730b5e15e41e6893f0bf119f6339867f1451172e92a89ec8ad71e6c90785cb276215aa235c0010d561964335846a875b30dc1d68c1c8be300042f8419b82e2066a332c02b00621044454446b88d6120a331c3471645196e3a4951c8ca7043c9b8951d0279193e206974a8c970d047ec86e70dda451a2fec15d061a1d0c59545f1a9c25f9a0aec573071e05742d7854f0af2292c2f887330bf71c742fcca1d105e28b22f8ca490bb228942db92c92ffa283c2edc9fb24de27b22e8c6a306ae1bc22e6c34d06f515ae2b58a208b9728ac52e932314a91706399871d226a14da2c7c8d322510e3e2b985af0a9e15e41c7442786aa0d5c572438f871e1bdc19a83590b1d0e3e2138359071e4614aae812b118e0df401392588b7b0a543834427869a07242138d628b772114be645b9a562220441f8b5f185e4f8c56845b791160c341ac92550ed2641c5b3458fb00e5444447456ba3a6287a2add16315a515360cf84608a971a5cc678cb08a8f0a4c6104521a30a1482148d1850522397a29dd7dd216d14860608ecd09e70424a1444a9a3ea127e00080ef0951057624f815c89434614096812b2ae201dc01384e1317a033403043af8d2a6012168ccb1094247520aec15d075e15cc2d7857705a113b632f8413230e17e2265c40d2ee505760ae8c8e89430d04325415d82ba127e2b985af0a9e15e48c2812d025601dc763415d8ae605742bb85ae8833475438e8a4882bb05741d785730b5e0b462bc8a47079a0adc168878e879b1cccc6843b38766293c7bc81ad1ca10ece5278ff2875f16bc2b9854f03920ebc1a6438f914a0e3ca138198875f15cc2a7876f23fe1964330822111490a3600095ff021e1cbc2e597e482bb057414685ae86c30004aff431d80025f9a138c31d04e10cc60009514863b0b4453b872514090abe2908dfe851b15cc2a78589051a223c3a582af063a26ec16898c3069e4fca18ed4350ae50b4645f879b14960aee03889fa855f3bec8628fed1f464a9485d428d8ae6153c452830d055e0df41a6822d04520cd42b9854f320e0ccc32c823b2ef227b4168828d0c6d0abe19a8359055d0ade34b86a3146d0abe1a7835d0e861d9438d8a0f056e27c453b82af14090ade13898c2851b1cfc3b2871b04e24fda114c7050e1905760ae85af284e5c942b9876f0a9e0a341bf82291cbd0a36348872b069a00042b9854b2a2905762b985af0af20574186972506fd05762b9876f0442153cb92830d06fa0cd43a5815d069e1a4c3a187650e361e54138c8bf0f361de4525415da84e0e34350837d167e389c7318e1906ba4c4c35a815c845300043ad8b7284430004bc14199869e0eba0c8c7f71ced063e2528d4a830b05ac5be41199902156a086cc6910b10176385805c819f0bec5a3403b8ace2a4200ac03b0029029601c8a008143071c052405d89c23f4202dcf091ba1010e3408810807b0d5415b400b84262592000cd71000201a40058067014216840e0400b800201a40368043007a14f4000803d00ba002c02d40a18002670402184ed00aa014c02885b91ada32cc68a8a611ab5017602184ed00aa014438487130b6e16e4c9a853b057626d44d589ad0c0635d2005c03d0015016ece0804309da015402885b70b72238447a88e711d6180c5ad403d80860004276805500a6014438487130b7200f4c9a805b0b3e0aecced405b800200f43898709326a01a4036804319c500f62ca8043000213b42c9806d100a00f4cbf805500a65684067403db382010c276805500a216dc2dc89b113822724cd78b5a800335dc01e8001014266dc02d95a10331002e0218002800300f41b8803d0016010c001805b00ba0db405099bb2b42010c00083910b6e55cccd58a6a80bb043408c805b014200f4cdb800b0086000c384870f00ba0db415882ad030a12740ad96a1193506160219573149104960b387ce821b00f4005961f1195028600580430006163c02dc03d00861c2438a85b70b7218cc02d836b06e6532c178405b807a010c329870100b61e1ccce807f00f6319ccd1800b0cca1c54ab2810d01420cc4b4c818f103d0436b0f854d1481016e01e804318ce668c005800306e25594520403d8016016c01e80430b7216dc31984cb0c9d0286005955513aa15aa01ec03d0016016e02180030086196c32986dd2abd00f6021803d07ee6444111800b0b7216dc31981252be251a201ec6530cb6016c00586530086196c2db85b90c661b84cb787cd336e4eb401e405b8dba016a01ec801008616e42db86330bfa196c32986e132de08a410395830d6e000401e810d1a1e3494cc492bc8017002c2ca8d7680bb010c0c8955e80172144005405b80865fe402185b70b72) (ReplayFast.packedGroup 6 0x8a688f91fe810b043401e80f7010a12e42578229149a28bc39d856b117e5f42114c595095e12e425f84c113a608a413882b7233230545ea8b8b0e760d041aa8d912fe605b49f342b7895e12e425f84c113a608a42ca86d906fa0d74cdb932d114a0554030427186b2495499683b2845305f43b8920505a2210c36886ed0dae20441948378821b03dc01e84bf09823ca43b4810d150e0d641a640f7810a00f42ca848901ee158c252843f045209c452d8a2f14ba651c20c4271807a165424480f70ac610fc25a84bb018a16e2114c4b50976122c1148a5b0ce6134c45a887527b617fc7948768845312ec25a8e21094a3ca4b3a87690ed604e431183c7240a229207bc489007a165407b867d0ae608a434a88ad224e1d24a8e83e704e2131c07882b70f2a0d3c4bb4271807a165424480f70ae608a426c87490a1604e4a8e83e70cfa1a544569127116a21d424584b12a2e11b42e1852113a6359c1bf97fd12d20a5491386c714dd08a6244857309b21dbc07b803d11a21d041f3831b2e860c341be837f06ba0d64114834f066a24c41af827123e10c6e244857328b200f42ca80f7027223441f3874109b219f42589517317a170c794816b04521da47dc867b25be0bc41a787411e521d9438d80c506fe283c19a8777115a45ec18d86f305725ecc50240f7891200f42ca857309b236dc07b96911b6e2352290c0c5069903de452856101ee575a244c085007a16542448563147e10fc46a91850a423d5a244c4a1147a12245234521ad221ebc8c2810f0a4237223d7cd0b012e1ebc0bd44a1807a16542508f571097461418c44a18ae65a44250483fa30a23523d7c10911a9128625088d48b7b03c49a042d19d0a0dfa042c5bd007a16542c482d1082e129425d843f201e444c709815101be06ec3ec87af015e590404280cd1d2d20d60b98fc0803705bc29f88608003000400d40938002024a418c0011d3108fe000823e88670004219482f80022e621cac001072920b6000978e903f00046fa481180022c7a402c001176120060008b8e8ffb0004c5f475d80021d7216fc00105bd1fee00097e48e4f000439347eb80022c5a3eec0012c011f4e0008e9c8b9300042e447cf80022ba23e6c00116e51ee60008c848f6f0004745477d80021f4a3bac00112e11d8e00097188ec30004b3e474d80025d7239fc00122dd1c6600091b68e2b000491a471380025a32387c0012cf51c3600097508e1300048d0428580020a12383c0012d091c0600095ec84df000413746f180025222376c0012a751b7e00095528d6b00048ae467f8002530a336c001298d198e00091308ca300048df45f9800219b22edc0010e31170633993da8b7b00f416881878b2a061a2dcc17d114a163e8c28f56830f10fc0c3455b82de44a20c3d00f11aa384c0c395711f81151e0fd919c8a4305ec9d0809712ed0b4629f857282bb130425f80c5857a0d644e9874906fa0bc4179813918e100f60ae803d018a0b42244cd0305750b462b18a3e818b00f452580c5007a0b445248a0f0e661c740b993c685a3031401e82d102b90d7e50689eb146634344fc42d1941e0b4452387eb3066290c4f6867906a6176a168c17308e509ee14989ec818b00f4525803d0b5e031452487330e3a474c9e38a3d02d615ec5168cc9066a5062062c743061a27ec4ed87690eca453c2ff872b116a517c521403d82ba00f413d856317e900f6062827b007a05741af85af02de15ec1688863243249dc46284893066156cc0193bf17291226c1798e30f221bcc3998b9527d22c521afc16f018a09ec01e815d0b5e15ec1689219118a4fdc92d835f3006650c529983315e50d7e58a835f186d031613d815d0ac62fd42d7803d10661d0413d815d02de0b4490c93bf118a4fdc0628ae7069a4622062c00102de0b4490c88c527ee217c2b1877117a247c41a785212e020c3444582bd0d6a1da4b3b837d03d2229c2ff8931237603145d885b932b60d7c1668adc85a344a45e8427b84f600f40ae85af0ac615ec2c782d1306615ec2c784890e6619fa168c9450a8e16f4339869705a23f6445681ef171516f66068bd317120d04664454794a64754456912730064fdc92d8547160d163e2fc85c1306612265f9816f0912486446288b7127e198cc8d92e315062adc1ab94fd244e2b3a244d129179d09ee01e815d0e82158c41986df061a1da43b285ff0e361cac13d86893066549c2448b3916f22fb43288af4891305bc244816f279d122656f8b7f16e20d5c2c7427b8dda2c6c2448b4d1712307c1aa827a89131ee42de84888ddb05bc23989bb23264d6a36fc5af0ac60c3444583590ed20de41be97010bfe0cd414a848914a660cc5b344898d2e122236ec6892a4d1ad61ac85211d863c0c0d081a5034e3acc75099271c3d0cc6047898f089d00f60ae803d066117e62e0865b18190cc62b1833117ea16bc19885f917d205bc39d90b1243223149ff855b30662bfa2adc86324ee294c2ad8b928bf305bc4a88be88663158c19889450bf21ad460a8c1330662b0458083492fb11ad62b1873b17e260cc33fc94515ea2acc1ab93d88bf3475445691273006625460a43318cb605bc2e08c0d30662bf45f383571dcd00f6000815d0ac616bc2c3803d0d121bfc96586ab2a4e2ec45cc403d82ba158c2fc83310cfe305c6118b4f171a)))) (q (q (ReplayFast.packedGroup 6 0x1dcc10a827906160d042cf8e330a4a164c3a4823f0ac621743548271057a0d64062970123fe03249029353021e623401942718ee605f42e68f5705b63cca11fc8db0ee615cc26c856126a608fc3ef80c4847f1dcc2b988db09b215843b786e3069a5bbc138837b01fe08fa1a0c59f11b614942c992cb31c24e442b9834111390c2ecc982ad06120c2c8ce924105ca1b8ca5680ac86831aac4a196d703b601e49b1432182b624b429c98e107ee32b218dc59301590c6630d8fc085cb0ab4920835d04063af213cc0ad0b3e164c10a827905ca08a4af185530aa2342c11483591b4e4d8c18c92f113a65bf413982d085cb085405682790b3e164c07b82e52bc6342c18ccda7012e4d8c9a0920306ba62d4c51864e85cb085405682e504f2158c6d3859f0b263d5c0ad892d02aa04f429c802d004e13841fb88a9016e616432f92ff07660bac9bb994f2616229451b8a390c0e28d213ccda70b3e164c3b9857306320c6caf192051a1610149b19341052609e218dc35923fe49541d9824101950c663b985731b4e167c2c9817d1eae056c4968155027a14e418d99550632653c516431b804e101427480cd0d6664f2172c0ad0b3e164c10a87731b4e0b941a0831b04520c84685434182b6503409e8539005a009c1fb8cad11510c6e6d3877306360c841a6827184e23fc2190d36314ca664cb0a86e286371dcc1a682711f3e3d340ce8fe885cb31046d3859f0b2615ccc198341063601840be96cb06b20b9412e969706410c6e6d3815b027a588c18d4341b066569c0688cc129fa3552190c1670637167cb63853908aa0fdca9242e58dc60b06b0a82d082bb05747ab4215815a14bc29885930a4e167c3b98215061a1d0c3b88359163a222c1be87dd281a04f4638872b246647fc01780f516c201cc2b94215842a1a5c33980ad0a4e1dcc31f834f058222b489387910dce1cec5bb8fd914790b06339877b00e2636c5464215861a085405685310a4e164c1608359163a222c1be940d18b60eca160c215015a14bc298830d0582149c5238b8117ca2bec1a0873b085245149ff42c1911a65d2146d4bf23cd09e6c51800484e31dcc37b8acc842b02b42cf852f0a623e04372875f06fa0dfc1ac8773069906567b697370065062634295db0c324b3c314912482ff1abc9c8951707864e6c26e8f6c8137026c2fc412789aa53ba056c0850aca049c0bf80ad031228441aa85650ad22884343800f13fa29744ef8337042a1ccc51788c9095e611a0c4c085024e05fc056856902e7283c0b98a1d13f6276c1fe93b32fe102b605685650d0e15a40078b7916722acc5d18bf302da0d5419c82b90e66085491e8bc7113e2bd2056c56902de06245b48aa322c60cf440a9219280202b42a2418982de0ff42a29219118a218c93b885f106e1a1c0078189275e2a645c180ab0d061ccc21293ff0916490456f418996322a341aa916082ff021409385690aca05fc51f8a1d13b60ff4341800f14921ccc998834b1486494c2d98705271e27b435293ff046644ba0bfc085024e15a41a592530e0a5b840ca818882574814b65971c824f02142b48565024e1654138817d02560a345058835144104ae0be800f02fe04ac5d6417f84f22fc41fe8b8116820d540bf427982fa003c34b812b04f22fca095c00f06361e0c3c099b7114a0b9421a812d02563a0c017802d0e9e5c74ba482c086375a9c0c44279801e2e0c0cd8abc84e3049c2b4856504f20c6c50e8a3f04e2291a18dc34b056f39840e44279869655c4aae812d246e3c5a093c5690aca16bc0938279143a0a36007828d14ba296c508980306aa22fc8a189fd29d6277a146c28d06424f5c50a428d87fa0a34c0188bf141e483c935428d801e292213cc5690aca294c50e8a3f04e30ff41388b110a8909c60079219118a600c52441718462543a093c5af0ad21594093930d04f205c4138828d16d509c65d5800f175a600c264827082e309e40b88b79051b0d540b6835d1f5905c61468321170205c49df428d87fa003c34b82b7051a05c40cd854510c60d5493b965315250adec0184c9030d0a360078b8284f316bc146827915d62eacc0188bf241e450c1388b6b31e62a92138c53b04e213442bd8ba084f31ccc15b86a5063609e43c888bf241e0c845c49183158d0c861fe96cf0a890c6ec0188bf241e061c39986a516f2460c55942b795f6600c45f920f2286061c570835527462b6a146c00f181a2eb434b800f051a19d434b800f056e2e2c0b68237063630542bd8bd5091e02fc1fd8cc710750c6e35d8ac8856f19d41fe816f0a8a486446293ff0dde0c845c1428d95ca2c1c0cd8a8284e3156c5cb418787fa499a093c34b0ad250741ac921f2dde049a042c085149600f40c384a082bb4d8c68540f7ae821992042c03d01ee021425c85730b2a0574332810c82bb00f407b8085097215cc2ca815d2e82043626c84af097e1d24a8e850b078e04e42a34085807a165407b84af021a021413884b9097e130414683cd0bf608a415b89d333250ade21385fc851b00f42ca80f7021a02141388551095e16f415b84af0b7a1dbc18d8d0b233225dc366835905190c6e25783cd0972122c5158a3907f6664c4f9835709c50ade94b8d0a84e300f407b84af097e13042ca89d3332609c4996884b00c109c601e85952d2212bc2de883f1a15) (ReplayFast.packedGroup 6 0x2314913899685f3149c17c89410e510be6293894101d6014402a8e3b0b2e013c028836925b61efa17ac6890d561d8c96542df80a2397a011c2df08aa008c31385ff09721b7434496790dfe0e3c01e8527105e35842b182150aa90b7e18682df08aa008c31382f90b42358216fc06900a6009402884550e86008c31384b90d120cc417c82f51ac2586c3ac82bd0ac604b42c982df112a237a198c04f08aa12e45cd924d0042009402887430046189c34484170dfe1adc2c4874b0ebe1d6c2d885af0e32586c2b18331139e161c27288df1542126c6cb445588c211542308053004200940278051071e1d0c01186270dfe149cb0a8b6105ea63b415e974f08c6164c030446389721a24b91876310b91186011967909720e3c3188461007a149cb0a80770dfe1d0c3ac80f50fba2c74799403d807a16c2230d6792042406401e438f98d20e3c42e80230c4e12e401284550b42586cb914455861a0be21c7c743004618bc318838f1ff21154293961506d61fda22ac74329ee0e3e01187590eb631a417cc05100a62d22011c4b9305a32b40118d81071e31a417c438f80d201ac03699a685f360b425c8cad004636042d885310a5e0be403599a685f360b425c80230b6214bc6568d810d12112c07a9019044a206c1d2802b2635008e17c876909720c4c01142f989721a2436d982d0a6214bc37282b1004a669c22a96b30749008ec1686890db60e3cb3c8769007a08ac03680250046669c22a82f907490e3e1b9933e86531da41b985b0858f1acc35891bc85371bdc3644255815a16aa129c8052e49073e97687dc810b165c2c98084824f1a049a688b904a503ae02892f88137153c3f587410b01010e52080eb15ee0d5c0218b7b22ee026c5f5816f024e073c5fd8b3b04422ffc9b79903115908861a597e0839f2cec04d8beb01d62bdc1ab86a500862dec4c389890f2a230c46088bf2562483c29b8bff001e4cc45fe8bf70e66047c16394d9299e5a8c17f821709a20a6c702412781362fac0b780eb15ee0d5c352804316f615bc2b68ee73206105c4388b3b039e2fec00793310f2a2ff45fb88c10e66047c16380652d460bfc09341cf813615b42b78beb02de128445f920f22522f24007804316f6000c9988cc08137026c5ff81cf17f603ac57b8357071e22fc3cd8dc31675026e04d804316f6003c1a58003301d073e0218b7b013626bc5ff80eb15ee0d5c3529177156a073c1a48220839f2ad40758af706ae010c5bd8771039e2f2405f96b306b22c74445830d17ee46144538b3b126607642c284f51cae4d4c2db422197fa1ccc80141cf894e1c1c34484072a4e1f843ae8eb70afa465a04dc0eb15ee0d5c3529177174a026c20681cf0d562ad4119822117fe15d41a4915517be642c4db88c3117e2ff43f6879b2e6a4b8c14a960317ed08865d28ab50156010c5bd877113161a1c007834b0bf208840018c39065237fa0e7cbfb174a03ac57b835722ee4fdc46187ed10ea11845ff800f17fa2ad411980ab052e171c12a94d90bfe073c8f48bf688c32a3c2a5409b974a03ac57b86a5179202fc1fd809b17f6123c19dc461107a631204dcb3b174a2f241fd80eb15ee02fc1ab86a522ee0cec5ff84a1118620f423183ab01362fe42da84b081371a1c5e480eb15ee010c5bd877122ee34643548003013631cc258d1b1156912860758af706ae4ffc913873317f221e45fe433b974a0fec0758af70d4a0d1cc7d8cc9116a22b45fe883d224e118c91383ab1a322fe2075c04316f62cec52080eb17fe0d1c19d84a1174a63ec456912709622f246648bfd052649545fc81770e72490c5fd996b2f924b22258cb3b01d62ffc52084a1174a63ec45691270aea0cec0218b7b04761acc8aa870d17be62545fd835b32d61a14a138ab517ee0284c7e44a1867603ac5ff8a411676010c5bd823b0ffa2fec6e188b5115a4ac4893829317f22ad439c8b852fa22fdc5e4868d0e190cee5208b3b01d62ffc1a3866700862dec11d877122ee2fac0b7936f08e632ac4568bfb174a22f43839129179103ae0218b7b0696010c89d8b7a80872cec075804317f503ae0758bdf0e760d5415c84a106762ffa250c0eb17be1cec25884c717f103ae2588bf900862fec07584a117fe131e55a8687084e12ec57b44a181d60d5415c833b8cce0cecb5a40eb89622fe40218bfb3056262c3998bfd061a5acc0fd800f25c2346496a92752cce2ffc0f08af71792005c29684f10c4a0cec55a80bf1cde3e04075857e80870d5434b84a10e662ff40078bff00862ad2250c355094247ca25dc337119112c61aa8c771569128645f9143274629021c7d22723e22fe45e4894324762f7a14fc2b9066e1c8434b873b0c1a076463e8d590df6200c3748893042e0a7c1c74489815a16c221fc71d0e665eca21cd96b24824c0438a4435815a16a2215c581222910a615c823531dd034e1aa833b31a6190c45688bf2291026e9cb809b01a50d7e507835f1485109e156924106ba446ca5e8203047a264c1444419866e5faa202d19d1f021b82118c907266250740b5950f04620d649318565069644ec4f686a5147a2874521918f147e42c42d9873086bf27ecbef89da868316cc3068886861714ac00b852d1b4902ce059907c84e30dcc060423f887210ac2fc40c584f2031405680c98a4a14a47c040c5815a)) (q (ReplayFast.packedGroup 6 0x20443fd41cf8eda1a1c39f41aba45e103a0a2c74924da080c88d86b103fe08f41e08f2b240604eca0840cd92560482057d5f5002e45f2004c1ed00123f6c0668f45015e073c6278f8d035641f41b4906f028a425407680491a4e48c41b297ff338e52fc0ac90771dbe423c6f1908b1d720b2c4b08039060602241ef87c1212e32743d9886b2c16191c84041ed80123f6c06681cf189e03b405797ff297e0e220e7d0952126073c0048fdb019a02bc2a7930d2c3e15b41a5800f265616046c98918839f424c0048fdb019a3d144158e67035e41f41ac930c837348e42fb41838bd611e4a4f409b81361e04b0f415988e21df2066c0af02ae0334993908a823b005c08e40cd82ae02bc0e080cd06ca41f40ac8f8d01da06b473340cd82b23e344de8edf036a41dc0c1887320de31e43e1880b0199060e0ac8f8d20ee41f418b89bd1dbe0634a0c8a0e82b326f476f8157015e670c6f18e4901da399c0ac906f05b60b741b7919520b20a2483b8263032e27b20acc157015e670c6f18e4901da4eb40719371137a3b7c849815906b24c3484a415985f60e3401c90952bd63764847902310d605261ef8454819b052c19a82fb05960ddc066830082870fd433d40c38fb60bf429140af88c600247ed408b8102081c1e28381154d012e27385e8801306d40258c271896425400494bf018608248494009a12606d40258c4b0372012c7a281b5184e312c84a82091dbe3cc479390770a9e05640e7969f2116052404b84c7034a01240a18d2303e6425c37181ed25421e9492587b10f8200241679023044e022c0c181de8117294c24986b90d7e02bc04588c3318507ce02581b5184e312c84a820903e63b7a104c54f09e507ce0ac81b50096312c6138f45212a5a7c8458097098e050c08194850f7a1f640dd85890b16423c0b3875f0c2a5eb48429605210107b610782d920b1056602581b51896073c0ac906f036a012c6138c4b039e3d1484a969f2116052404b84c700923cc40a1858b211e424caa38f271dbe41dc4b087c105ee492c81188a707c9073e01b81b9a97e378a0acc04b1e8a42540da8c4b184e025c263814303761f5c413906f2d3e422c0a480491252408c3ed804f1e62349c9508927040e0f9484b81c505063cb4ae682051c5a115c17485e1210a1bc41d88381006505261ef83d307b2423c8429081020f11ec278937c809742540da8107009646148498e27131e030a025c1cf0292423c0258501210a0f54026814302b23e348c28edf0372162c849908b2d3e399c0d3907d05b63c9c8379077059603345f141b98292423c02584e50a0242148c28edf0072073c1ea804d028606e43d341cf81ce037c06c908b1bc655b473341b9809613f40838d27037241bc1f2821b10d6425cae681390dbd06e669387cd05ba4164104820f2046425c2e9952a82b305240258501210a13940d0907d05b603340ac91851dbd056684783d5009a05640dc88f282b3423c1ea81052b85033617383e48097041c693813d00fe012c84580cd08e21df42ca9092819b0524847804b211603340aa8107027a05648378edf0072050c1c68e6701b2067c0d38f8d20fa0b9c1f295c921260b2c7939076819b0f6c1ea9081210a0e14a3c404b82aa041c09e81590292423c0a1858b07be012c0158031019a0e34733819f034e3e3483e82e707ca126c24440cda11e0f7c2c580e702b241bc0aa8edf007201dc03e807f0286349c06580cd08ae11ec842911b009a07b413f82ed0f7207cc10d886b212e57342e781cf0c7107ce0738edf00725c5c9508417284e030a0f6d085009a446c12d908f07be01f403f905907ca1ea48a087e50d6e07cc0f68b5120464c2431d85d50b9e5de2025c107027a01dc028804b20fa06840d38f8d1cce025c0089363314200ca025c149211e0f7c2c58107027a05640aa814305ce41641f2804b094212260738edf0072030c95041078292423c02881b5021e3e340cf8e67020e11c4845858b0912010a083c10f1f1a067c73381b5020e389c76f8101004e052484780cd01e2422c2c583df09621394ae144b180a212242c24149828606d40ad81490962425483e906f2bd6572c27a81131f1a00b4088810705d60b9c0cf8edf1c4e0f9473384c90b0a164c84944c98072349c238847b2116421442387c12baa408c0ef81e512623102263c0d501ce0334238908a8963052416d907c829306847c695eb2129050e0a78143029241bc7a28edf020e4d72250c4a1297e399a250c1b5017a067c6258f8d212a043c24dc98f2125118e84a85972125118608182f7059a620222ac2cd12050e3e001910e865306fc0de80828047149c3a08023256e1c0ccdf8769071e115429380230ed208ac3a092b70e0666fc18980ad233a0ca222ac52700461da41b9852700461da437184bf098216740758f28871f1b8c25f84c11e510cc65e08b9f15de1ce4b2d4023801e008a17cc7230eed008e1c780230ae6149c22a82f90c5e18c430e8c69007a13048ce8f2902720cc222ac4af30910e3e31782f90c3a149c4688577071e0f1cb6c8c6901590e3ea2c82f9095e20ccb6b815701da4912198ce3b02d25c6c1e342f98046149c4a080eb00a21d0402a850d0e2e133c2bd861d05f225644b389630e7234ecbd842f98a4e2504028874100aa1434267861d05f20d3c4c293212432) (q (ReplayFast.packedGroup 6 0x11c19980670cd615d424180730b0a0e44272813514a60e343b485ff01e603e406a874b029a125c004803d1bf212dc4358854829b30b422c8df910d65d9425b413581da21da023d185185a011c4d3865d22122bb409a403d93da0a0401e413b8ca6132209cc30d0ed2222c04d80f50ee21d0c15e9677126266042f68201002a0a4c62a800f037e2c748c280f901e603b42b781392cea43ec24099cd023642444f68a37052e276209cc5830b0204ec29740f581362c7400a815711160c343a1874b057a1dc48c288a701ea4e3c92a81f706e2594472499cd009e30b403584e5112e0f3c3b48e5b1262315417e857b2682269c32e8139121204d209cd06b10aa423209ad0ad1e2205348e140f591160c3458e9185013600540ab8359057a5f1c1bb80f50102088c6478017339a14d47ae85a10b363dbc08d8a4681eb026c58e801502ae222c186874306b20af43b880f50666641c33082050a5a06e464740f582ae1d0c72499cd00d6225c3b487651262315429694e12815026e1868359163a005415e80f5339a0c2cb3388972ca2222cb5981e109c6055c3a18e49275a48c415980ed098e0ddc6438b67281604d404d86531d96657a09ac0ed190e236c06a9185112e1adc3a5954116561564280813506ae27b457589a71bba0a8c3fc880714fa02ac3f78d9d123e379a09acdfd21a224f471a8e751082433207ac333065a0dc47194015963a222c186874306b20de41be821f026a0054647801701ea664c15992391a323b1207ac01506b20c341bc8c8f002e04d458e918511160df410f88a7001e04e403580f504ea0854525940d114909d68c2940d11f623c4723413986b20c341bc8015191e005c445837d043e2c748be82b52bc6495200ac135061a0d641bc8b1d0ee2005400b866d027900f64f48a6d14ee5fdc5044015861a0d641be888b026a04e458e8379043e1d0c00782bd0ee259dc01e893118aa005459382b524aa09d40fe810f262e011c22686910e26204401980512409011e2b7961f0ca500563b88743057a0c34b3b893111160d641be81350272315462d85ff163a0de48c28335114e003c06a998101ea0aac10085ed008e043c2978014808f00f4023819903fd011e4528458802b1dc43a182bd2cee24c4193803d230a1a84b3b83350e861d2ca0684e50a0e257404d800132c21a4420b84591b1a4bcc4578e0716ae0e5402381a707a63f1c00a8eba88b327b452f89ff13c25fdc5314395915e381c22c8b5682730acc269413591160c341ac837d043e0de458e8743001e1dc403f807702b604e497681350ed200f439585370b6e664cb3386cf0daa0c9cb4a940b03da0e542a98ea68a6f087c15a82030c6d129e0ad849c80d3323c18683f300d20de21c4d70f2bc61384c2c433b855a490437189751d79063e486818e85eb1c1c25382f5071201ca00fc01f06750c5e00f831685fb007c17e4227803e089a0a2c01f0289095600f8254807b007c01e4329803e0ca20e7c01f039d10d600f8434810b007c04240c5803e0312185c01f0615065600f81948313007c0c442a9803e0aa2064c01f019103de00f80f6821b007c0864215803e0852202c01f080908a600f822884f3007c13c40ad803e02b2298c01f102d14be00f8d7c8a5b007c311452b803e271a291c01f1739046600f81188a43007c4e9450b803e1c9a278c01f0b9113a600f85c289c7007c63444dd803e238a24ec01f0939003600f800c89a7007c92244c9803e48ca263c01f0dc90e7600f839c8967007c61c4489803e47ba02ec01f00b9116e00f91a68763007c8ce42df803e44f215bc01f219d02de00f91708107007c83a406d803e2232035c01f203101a600f8fb680cf007c7c24055803e3e02029c01f1ee9014600f8f5e8067007c019404f803e020a012d0d70b16434a010c2b71385007e034806700d601b4cd28051009e019c01280690382008496d854f003d01460348067009e070416f401f8252237c010801f11f601540bc404f80a6013c0288e5f00a60ec202ac8df009e014447d8a7506460f2a029c0250042007c2cb981700a605ec46f804f00a20a641b28d0080a700942ce85970b3615dc2bc845b11ee25ca012c02500a60154028850912fd014e2448025816e0094034806d0a7a34bc29a4025804a01b403480b72a0614e4010801f2a72014c0bc40b7803e019c0348051009e00840bd806103821684028804f003e00840bd87d0804b34740348067038216942d084b3003e02dc012806d074221f2259c051009e342c034806700aa013c0e085a50902653c4ac44b1835e3c7a250c59b0b4244521d8d2db1a3a0ec416f405380a6222a24dc6971c39122602a805108f3444cc9790fe88c70764259445b80aa0144501401d803a230a22ac45b2dd911261aa91f0881f1a34bc543c18d46372a1d8c54f009e654a16fc04f05bd0cee08a8f1b02f105fea02922504461d14357976d285e20940d584dd0a521bd2075d405244a088c07581390b8605fa05fc6a3017e0cea1c4c82308d50c6e0018fc0862f0d6490f8f8106f50c0e5eb932286031034b6b86ab0ec24b3a17ec59706350bde40988c324e10bb642f88c319961502174c14f01ca3022141cb6f1a5625ea13fc6b325f9089e06485290a4a1b94c1b859f255d082610b821b0d8907fe2248ff683e73fdc7328fac83db) (ReplayFast.packedGroup 6 0x2af45548a7d02de0b0c39981b52cb5089e343800f0eda611435584af257e2094158870f311618e210ac2c30afe16840de81bf06e60ac42838f2f2331080655d8b4118060d0c0ec903483fb0d2cbf08b0f2ae25bbc6188a4683f315b40078b75148e075e0019114814f0d2c053822124a62dd40bf82fd0e0a08c4b7090c91e26065c70941c78e421c7c59e417fa87655f405640a7801e3034399834b2daa0d648ec941d057a44ec8ac98072a2205ac32c866b266207940538ee50f121bf417e8231058622ac0da85a32a7a5f1c242857f155a596c540414dafe20d542f2414582ee0b7a09fcb21008504d638f860d0ce21ccc46188c1256221d4432898129ba17149ed89cb2a2626cc26883db03ae245208fc7030dfa0ed42834071823e290a037c071175a1ccc0378aeb00e61a5c50e813516d208ec8ac950f066a2a745d7407180e6003c5d7867300de2bac34b8b2500e222d44568875224e62545d0801506ba05145b48ba90e7231b2037c06f0bfe04fc5d6814d0d4e2e9a0a6c073029a2ebc59293f9154504fe039814d175e2c941ab813f087d053603780730d2e003c5d687330c1a2e9c998817f16d101be1ab8b2500e605345b481c7175a003c0378bae838f01cc1ab814d16d21a5c399817e829b01cc5518677052e1fcc7b081e90e66222c5d6413f868e2872039cbab00e61a1c09f835706aa2bac21c8b68827f04fc5b48073001e2eb459287ff154504fe0398b2526620d64a878ba71546071c930407380e600545b48baf11322872039c07317522ebc5d6925b117e1e6c38e8aa3269a0d2450e4073975604fcc158b2503f2010c0a68aeb00e60ca417284c103731484cc9414d829a2eb439981fd174e08042ff93ff11864ac40dc4201829a2eb43999405040107f60a68bad0e66137430c820083f305345d68733027e2c940fe8aeb03f22e9c30c97bb040309a45cb41fd884e1a1c5d780d305262da20fcc589164a4fdc46192b103fa4fdc45f879b03f22eba0fec13f164a1a1c1dd85ff03734f8c551413f829a2eb40dc8baf17422c9409f804315461c843408345229e346c45986a510ca371c575413f964a07f45cb84af29fa04fc5518ba7229e22d495893e30bfe0ee426341fda63222fc3cd81f9a29e2a8a09fc1bd027e01f403f8589029a2eb4592895b12be53f45518ba703ce0ea48a781d9116a22b4822904b1f964ac489383d901ce4f8c98c86132e2d06e65d08b25029a1aa434381b9154607840de81fd007e53f436d81f9052a2e9c2ff82fd18fa08845b441fd943a12bc5cb86a30d762da4110859f015907e634381e1037a2a8c3b68b250d5200fca7e85af24824c443878ba702b6118a0f0c1810d5214ac03c840483031aa425f818083732e8450e8bad0086143c0019328829b053400a8b6880d7138c37185b105660ac4035414d90f22ebc551833f1a32583c2ec8ba70cf2179c0a6417f826a28720a6d2d515d504e6bdc86f906aa4eea09ad1811649047634b83ff1bca12442a6912881e303c4075800f17e503ae399809b023a0cd45bc8b39119203ac57a411d823a03c604d80f116f1047608e809b16f2003c74097e117e62fb45f8860d167204e4559411d9566026c08e800f17e62de409a8bf1029a22fc8a19163147d053604d97fb16f104e619b81d90f2d04d608e800f17e61ccc04d8b7924a61cb459c8bed05720cdc0ec9461206e2bd4a79983a823b15bc51f809b16f20bf459c833902fa05b47cf409b813628fa07ace330a6265b204dcb3901ea2bd404d800f17ea5b34559409b81ea2bd41ab86a516722fcc08e8bf501362aca08ec0f515ea1a941ab8bf30e661e4446192b116724cc45f6811d17e2353c559411da6622ce408e92532fc21c1409a800321920d0c559413597da0474b6a8b390ad207945d18ab32dc232fa08ecb3906962fd407a8af50d4a2acc1ab809b002a2fca07ac23b2a1e0a4c5f787390d3a2acc5fa868116721c94a8d913a81d70d7451f831506aa05b40be8fac80d30f0c2bd806901d61422078c6cb17e901a62bd806880e71aa431081f92789011e2938a490e66144c023807314961c744ed80f50ea217fc0788a470d2e026c4fd40f591461e6c8a789fa81e314a4292805500e6292c3718227095e12e451f8a2d242e2872039c9db0a26149c52480470a52149403989ed01e2291c35686873076101415485ff0c5608841af40f193f65a8c4e28a432662283a039c0470a4e292429289fb0832283c289835913b627ec03989ed0d4a026c525834b24c64cc42d08a43062e5a8c523409b8e421cccc05407393f61c844ed873322760a4c19a834b148a292c34e9828808f14a429285270a260d3c023835706aa291c4f68a0f00aa10e435688ef24aa1dc43a486870d0a02740fe872f01061dd2023ca490e660d5c1aa89ed141e44ec149833506962914525860715ae011a034c3c302fd011e49f990c807b198432c80f10cc5005658e888b061a1d0c1ac82bd0ee2005401e804706fa087c25387692cee5a2c15b86d91262080c984404781f6055c0a18c8f07e6169408e403d802a222c186835922760ddcb45821f00d100561868359002a03d40df80f906ee02bc1868359002a03d407c8377066a222c0df88a7163a1dc48c280f301da035404d81570e86003c3a582bd0ed259dc498998118aa0a4c2f681390276))))) (q (q (q (ReplayFast.packedGroup 6 0x17e7f6803902a24a8484e8fed02a206ec061876680273fb40a3808709ca13d428090c5217e054402683d5230a3bec01c81a7020a37dc009805e841309d481b4013a18a0f540268fed02a235142c49303218e004c0d882471ce2105c21b964121761ec4410820880273fb48629303213a3bec0a880090026085c4a9969f0f8251ec7d14247a13a3bec01c90c51072432cbe1821b282904168c284f50a0242fc7f68087020a4c0cab690c71ce25a440cf8fa2820b3bec86283d509ca431cae18101020a263c7d141a789ea091c98181a70387070c127c2db2171069e7f682db2d3e42e40d38e70848f021c27a81fda18e02b452041c39fda06847d1405f80be1e9a0a3c0e701be03648608df72ada39c2043d1850392270c6e4810f131d01f63a5800280830f7c11594792181004e738838d1fda42740048d451a82028c0d390b9033e37148648fa3021e572c862814720c2021c02082eb002642fcb24850100fa079c0e1807f08ea0f24af787ab0bd6173c2fc41c38062077a009c087049e091c12f8037042e053c07283d503fa266c9a78cb52386145c009986308ba11520a3cfed034e0b9c85c4063828e139c85d90cb07ae00dc024828720ee0a8c1cd85f5103a206441381c318a617842f1860b08ae418414880628547012486590bb09ce051c14390770a260f5c01b82a3104e213428f97c30c261e8406f83731fd90a8e143907707ae00dc0e18c530bc2178c301860508ae4184a0a8291ab6a035c738428787ae00dc07082190f461e84a0a87e3104e0e6c30181c285030364a5f8e7084eb4274106821b20c2106c8654269809a0e34adb90be848b173cc84422b87aa0f6c85f8385217508565d9947a84130e0c1e8839683fb01341ea82e883d7215c3f340fd84560fb407e88cc83671684ce341b1900210b4b508471087a127a0c9c02f2b7905c6c948d89193e06b46d881971d5902fe0a68a4b145a02fc39997d1117e1e6c89589db068a27ea05fca49029a28b41fd81930362292c46c88dd242e02fc51f89ed02e2496c2248a450526283a0b8c4e507f61a644619127107a05c422f8043075623420d8ca2d029a0fec0c981b1017e27b40d99895147906ce51683fb0d32064c0d941b18362295a0d9c8c3107a21d422f85c1075617fc6bf99e283630fec98c9463017e230c539892513d905360078a49029a28b40c984170d6e06cc0f581b105fa442a0f5ce810f16195c1048a0f03fa0b4c0f5420981364abc11841b3945a0fec34c81930366107c4619942836729045168a4303665d120fec3fb0d3219d41a0823513b505360fe800f145a1a641a58a1713ce05345a141fd8696283c4ed81f98ffe27ea0f5c69906aa533c3228cd105ed06ceca288908363130c6d6813c8327123c51640a78d1a029a0c3c25308de0a920b8cdc1092619d434b8867112216342c886c70d860f8c0a880e50432505209ec5a301590236a4687472dd6023491797492e9a194409e412f85de04769b882f0814f100c3db409b801e0d2c0538697013604742d985bf0ce204bc2c491f900de51541fe8065157a2d0c0ec817110e21714abc835923b244ec3a3954d24c6553c57e82fd06ae40f20b8c1712439019649d860d0ce216cc34b980328860194a2b88c307b6054c958887530f214742e286c3139608244298495048a242c6c5412f8136003c02180a7023a19c42df8697069604bc347818714922af40db816f1bca47ec5e78be709e22bf49fb8233052e0d5c4618d690fea21d42459673139602f41439578830f105c33885b30d2e1cccc48871f0c1a510c03288c3117e515c28b851b0a320e44958888110ea483c10485c50d865d144e5848b093257741d7818707f210042278aa7297e25bc4be82871329061e4428541048a13544858aa6825f010c338806f09260ff4176883710ea1094a76860d2dc5047604d80a7030e04740c9806e823b0d2c053809b030e003c021868f26621a5c6028a433122230c45f88c5107a2204907879d0faa06dc0b7811d28024e2ca9f85911796133c37584d70a26146424c812f09e206c41ab8af8825f2f844c6812f1d5e2efc600945719765d9a0c9c00f00861a5c1a5849307fa0bb420f8875180a2adcc2d8905052e05ac91b8af8830f026c05386970696003c8fc933100de3014399878f117e483c0c38a42814f0d2c05389070d1e010c3c581f9014e1a3c1a5800f032630340fe84f1181a07f4b6a809b02de303439998d90f1e22fc9078afb133a266422b841723f6150c5f284cf0dd60854a028c070e661e3c46287d50f3a06dc5298357036254fc2c881b3028e146406e9283040e182c0f5820520cd0856606873331b21e3c46287d50f3a230443288c311022bec4ce899908ae17fc3a9875102a614640db8a5306ae16440d9882501ba4a0c9a58c0683fb026c5e6816f0781064e483834b001e1db4929870500064e3c3f08003032655f4ab8829083274324789818d0326065c7e0900f2ca2384a0fcc0a7148e241c1a592530e0a4e3c4f6918d0eda07e43f096e7111228b20fcc2f50b05029e05381f903fa05fc17e8215008e02b4a198a4726620d2cb6a81e50d0e10e44f6835706b20c1a10ac1f903fa0bf40bf933106965b540f280a7001e0804343925308721bf438187052dc2089c04d806f04d202ac10a8d9f1be6374c1678b4284d3) (ReplayFast.packedGroup 6 0x43041ef87c12496010427390bf09ca004c864802f260501060038f4f00ae3bec3dd80071e9e015c77d81410206002c86280130b12008486083df21920484001874b01be147a010d0c90082001c6e280130b12018c02690bf07ce002c86280071e9e015c77d8103028201246a280fb04da131420b802109ca14549be83c52d4a11d485d83810d52022c5538397009e20640b187c5213a048c10d92d9103e432a010c04d217e0f9c03180130b1203ec2628417008239c40038f4f00ae3bec0818141004204840d487c11f461eccb2080a48043004c2c4804d217e09b407d800b218a001c7a780571df6040c0a080490042017cc08909d042e086c83b86d92195013603180410026162400590c5000e3d3c02b8efb0206050402483d509ce432402f80e701f6013485d8087088a105c24387e3109e01f2043c00b218a001c7a784e707aa015c77d810302824a9ca5a80cd082e184cc0490ca80c70104003800b218a3d3c03190bf09ce115c02b8efb010e371407d90c90026162408181410092017c02690bb18a620a441387bd109a048403ec07d0a3d017e01c94150e96017a043c00b218a0f5485f806388d24322020c041219101361f680d88083004c2c4800b218a351402083cf07be056486040418026002c02090bf00c6430498190c7009a025ca9e854f261a481400f938e809b03b400590c5000e3d3c27380571df6050401c8fa3297e37dc04380e507e2432c187804d0185039604380571df6001c7a780d902060504024818b2b51036610380c302c6013a031c00b218a001c7a785891a8a11c4a3581591bee0fb41fa80628083004c00580071e9e03647f693032d3e010206cc01308f616246a280ed2c6e20acbe495c11bee50c47d1809901b20f9c0ac40d99a8a43048638087058e17e4221960e810f001c7a780571df6050485d841d0429004e00590c500ae001c7a7808701ca432427390bf0202036402b8efb2c6e20ac0094101810e039427280072192039c7388f4f00ae06a47d196352ca230c2073c0071b8903960438021001643140038f4f00ae3bec0a0851d01bf1f1c4264021801643140038f4f00ae3bec081814107be0f6c1f1822b218242ec86580210a6204cc3e487bd01be4b647f140dfabce10ec21b8c30810f431c0438a410b2e4322043c00b03f900be01790cb009b08641b99076805f001c7a783eb084639c40d48fa32c6a431a005c04d00163fb40178589000e3d3c02b8efb028200e40248dc5033a069406f8fa32172057c00480e52542002c7f680071e9e06747d18087218243246e283d307b242fc08390ba8017002c02640e58416085c83082d92139037e02b80d9a97e244202fc0032b5101360038f4f01b23fb4864819d1f46371402694bf218e587c2a7805f231a15b43aa92050efe57d45b09799268103660038f4f338e364c076800f1ce243240d490c72c3e3e8a026c04d33923fb2026c0d9009a3e8a06cd9c9010d02966fb9691218d021e0038dc52d3e432202bc057000e3d3c0438fa3014a03b40d48e70814b431c02b8c3f219102262d19326810f5b1402bd57100ad017eb0f854f0e79015e7d18fed009b001c0ce8f4e808306747d1402f81ce00bc860403781be0a046fb402f81be03640178df71ce21294a13402f9a8a039406f80d920ee37dc73894272b1a10bc220826e800f001c86440139dd63e8a005c5a1218d001e0038013213a021c7d1800b0b3613d4cdc8efb029658c485f804d2bd2430401b802f1bee03cc7244037a13a08341099061114e40da017c0a5146242ea005c087000e055c0898d45001600bc6fb80d701c6038473890c120ee4c04238859d0362157c2c1400b801637dc017c00700ae431a005c013213a43140a9808700be3e8c0038157001642fc28080412c92055401781011df651e48608215083a42ec13480c32b51002e009909d218a054c1ea8037009a002c92587c1010e3e8ca3d91851df5002e0438fa30112017c009909d000e055c10b821b018641dc865800b056e4302043c087218d041607989013385021e087854f0aba4c32009c0071a8a1f3438282db0026461402f99cd021e021c618854f261a51d4195408781e6240472c405f800e461477d8fa31a023bac02bc0f31bc1004e0098e71000e0b6c85c82dd20c2098c4f683730511004e00380ed1bc2431a005c7b52175001e7f68013020a001c8638589002658cc7f680070b12002c98190c71a8a3e8c0cf8e7103620dfa005c0070b12004c7f68147010e35140ad95eb1f46015ccdc81931df6572c08990bf005a009c02681bb213a068400590b9206e0b9c1b08c6f29060f9486583d7101a1d2cc5640579fda57ac7d1819f1ce1001e7f68013020a044485f80131fda051c043909d029e05448628041034e11ecadb8acb28d6055485d90c11bee017c02b8006834f044485f8151218a01047f68013028e021c1c6815500bd05460888151217d064e1f495bd005e572a0a8d5eb1f460fa40098fed033e572c0c98e708223021c7f68d45009a05440ad95eb1f46069c77d8039038642740cf81a12b96044c73890b9005a009c08882eb0bb631bc00482e918760f5c96c94832195070e0a881bbabd6070a0d3c01302a905460098155218a0f547f6804d0026051c043805f020b4a5c7d181a1049d017e77d805f2189030e84e82130411)) (q (ReplayFast.packedGroup 6 0x46140ae406180c2002c156804d031a5a5cb4a809906c6372204cc00b12ed0186005804d031a02640309185001601340c6809907660d8c0e4409981920ab415980cb23ea00a401380990d56073c2ba87090add0326005804d031a0ab415980ad0192064c1b1819d033e0184ad380cb18b2223a0cfc2b3230a5c3cb118710833b064c1b1800b015a01340c696972a8e0b0a0c9c00b015a032413c859f009a063415681932d2e551c161819d055e0d5c57f419d869666a20c9c3b30fe20c848fa418d85fa000a012c0251fe5055609e806e829f053c729414ba6f21c0c0aa868f26d245acc78965702b2052c1d2418b90fa01ba035c4e300460c4c188806b076258540c4406b86260ec40354189815a16c20c3c0d90ab1038607480e11c15060e13c85ac82731e4c45f914310da486409c4181a4b62962041c0830a19057e0de81bf0016148c371414b8d1e1db403d84b5016a00ac0a5870082b305f4ba084072e7d052e9b484db029505563479246807704f403781551b9a00ecbd28155027a01bc34787850e0645acb89813d00de1a3c3c2870302aa45ac048803b268a226c00185770296369c05a403b827a01bc9a2815511361a3c3c2870322d60514b28803a82ab026cc4c80f082a305bc7df414f9c562eea0a5c5b103ad04f620b80a3036a04f405181b52f4a028c0da8147aae22eea09ed6ef074504ce11a81010f3e0962051c133201a04f40518db2828b1674001413da01a5b1409980a3027a0d2c618413da01a5b1409980a3186240340059369295e105c0be9741074e04cc051836f06ca04f40a287850cae4abcce681471d7e15620a3c17d0b3a15e4320965f134a40fa0a2c36506de1bf438181450b3a21f20a2c5590912104c0878ca2827b0d949b4841702fa5d041d394af001e000c918813d0e061564244840d021e04feb2f8ed4827b105c7ea968910f904ce20b85112019048e03d807901f603e41ee40bbad4e5c9405d97bf0dc601ec03c8304824353c4bcb86e2823f38bc87583d121f1047600a800f00fb0d3403e411b81a21aac33141138aae2042088c76f0601041e1b38270819b11f4066410380a20512080c3370851039e476818881cb0bf4b0f40e3b25a026a01ec6690079037e4d7809a81b7071c4b640d98b3e04f206bc37700160de2066c0ef0fa5030e7928774809b01341b18015010f003c03e404d861a002c1bc80151c4900de344844a80170dc4005837306d60334624866f05de035c01b829904e6021c14d403786e60dc407c8037019a0dac33799c73126013462480d70016030c8ab829a818705f42a8930d28fa04fc889404d81f200dcbff99c7275a48c4066837100160dcc1b5866f05de035cc4980d92656494c061972518b6015c4dc804d032e387c0d78ea081b300dc1b980cd06d60dc49d680d70dee002a06bd54d22760972066c157006e4fb2061c371231a003cb55400d801a0adc2d3408bb26e026a043c37124a60b5202fd651065d010623280c2806f00dc0de837106e60dac096804100be27b41ab89fb0eae328203ec29b000d017e03e80870116017a061cfad031a3c0a052c6fd0861022e03e83712e4a47e40454087806e0dcc1b584e30e860b54be3822d25ba516a03ec037037a0dc41b9836b057a0cb403e82d52f8e0474624407d86e2456432c836b057a0cb4aa68037037a0dcc15881e1010e5dec178405f837a04b41b8805f00aa029406180cd000e0a6c92986fd06e20dac01b82fd0b420dcc003829b24a61c14381918d056206f402a894f1d8a047c11382f1040a00a40e5837106e630a42d0829b00ae1db48fc8565082a10cc03e40cd83021a1c04540c385fa05f442d808a814b017c1b897e101171bdc0034087a6e21d1cb7d405f806e0dc41b9836b00be021c8ab86fd0e0a5f1c178408786d60dc401b805f037a04b417e856502fa22ea03ecda10e9e0b8202fc1bd025a017a020c37306d608940208dd880bf001c232804d9c02065c7814041806e0dcc1b587490e8e23fc1779523005a5aba01bc2ad054e06f41b880f906e60dac020918d23f2003c0f39433025a00dc026805f0aca0bf404d807d141e0d54183407d82fa04b46148057096e1d3c6d08f2f223618ca02fc037037a0dc4020812d23f250cc00782ad06d60a543c4805f00c7137c3c6405fa31a30c450782d306aa5364b3789e680af177c5a1404d837a0dc4020812d23f250cc153806d01f20dac0d9849d0b360fbc3c4885b02fa383c08d8a1c80830dc401b913b053500de1b88006804352fc010402f84e647d2010cbbb00423664076835d332a032a010cd99230a3dca009c0590651001e003800b006e3fb2005c0071a8a002c73880dd01ae036c8608df720ee43242ce90c704a61b440c3400ba97e001c6fb80e32182351486484710b3a48c43be400780164314009802121820f7c0038f4f00ae3bec08181410092010428b802f0246017c84e804d1019017e009800b00424c0c2c480071e9e015c77d8103028200bc09090c9008213948638e591dd616042a78fa2809b015c17d820d25b2229c830402f801643140038f4f0082139c85f84e50042430486483df00ae3bec0a08039009235143e0924b005e4274230820d042e086c81b906120ee432c0e285f31c5a060c122863504d617e2017c0071e9e012402b8efb0072050400590c50042) (q (ReplayFast.packedGroup 6 0x46e01d834b006e0d6406b40db948e0194396870300761ccc0a680db14824cbc04d8a0f02360d548f9411b807601940a687030e5a036c520932f0136283c01d89fb0e5a290c07588dd11b204d2032c0652662042e4fd81018076283c3ff89da80cb0404032803b148616cc51686a33286230c507973113b50406032834b24a605345234065807627ec032804301b600ec523925313b60d2c3ff8a0e81b7290c30694ed03de2242032c0650f0e1e141a585650076105c0b980ea80cb1a1c5238101310e00ec2c4800f01b6290c03280ea820300ec4fd8231147a237452189db053e283a01fc2fd027900ee0078a49020200fc06f800f2afe05f401d85690635040601f80df001e2d0c347982311364ccc2b38407066a1c0c396916b02d6040400181592ca2052a080ca0f13ce29ac11a82b9063e204c95887ed2272538c12c403f801e046c524800f16860d0c01f8b830696001a01fc11b001e2924037803f001e0cf409e8b4301e215940b681012af62ff201fc10b023601bc0078b43231a0cd452482350e5a1a2c0078735033614cc4098693052a108424586bd007e303208dc00f1579042e085800f14923014b718abd02662d0a085c00f14920cf455e4105a01e50cc709410385122ae40a18c8681e7071410e88ff2fb6078a064c00b001102ce293825480bf16042578586806f1db401b89fb00be032434397e106ce0ab415989ed02360d5c4bb80b3020a4c32064c05f052a27ec8c682fb14861c843998a470d2e183427b405fa31a00dc17d80c90012017c4fd87210d0e5f8407999b70f32276a079c2fb0dc21b8c3498b2881930dec1a7807180e2291a02fd18d2a5500de01b800b06de0da400389fb00be1a1c07a92690215017e01b800b13f61c841b7918d06d2002417d830901921a5c081805f0f322adc306875280bf001c079805f0217283c19b89da82070dbc8c681e681930c2401b836f231a079c02a800b06de3964004879913c900de064800b00120c2419a836913f60a6c0829159283200dc89d87ab2a7a27b4cb48261059e397202ac05513f60c241b4836f02c60414003807d231a04b40f38102820b001c1849159006e1eac081cf03059e410202ac36f0016058c32a800706120d5c4f681030536001c4fd8309061a463409696eb0c66015478a82cf03ce415a081c3b10d5a00fc03e40b39cbe0b6c051c19903e50266226818a8117043cce681570209009e0b180268113540c2bc840d0ede158c3469539263e539468284a508a25b640488117073e19fc1ce838b0472569a043c44f0b46114a031cda3059a375202dc23d0f9e0a1414740418e9251141794027804e594408e8041004e5b141b7805a8083010400580f506d2009c1b7830d229a05f403e836f231a1a1c42d81233021010618680272d8a0dbc020805b80060bf4618404180b6009c1b7804102fa216c03e404180b606fc043808b004e5b141b7836900824564b498007059230c4044994e80b7021c04580272d8a0dbc1b4800b302248c4993848100b655348ac866b000e02cc9d5918d0f12026cc07855130ca040a02dc05b00c5021e04c80fb004e5b141b7800b0146042c043805b800e016c14d410b81460dbc031c063000d028e051809901f6022c01396c506de0da4aa6810b000e4eac8c6809b0206208c1c08e1322163c4c74b894b21e1042e1b780a3013203ec0df808b004e5b14005830d23b245643358485000e02ce059805ba31a094402d40b386ea653416440a3813206fc186800281330c24013816b0016013c5998f2f07ce028cae7803b0131028eb62836f0192016c9d5918d03ce080204cc1b5089a38a46078b4115762d94037408b804e0dbca9e80ed2cbe070489d817d01321544997807c804f009ca5f836901160b7414c408b804e03cc045836f06d20cbc005800705121194059899e811b0a243e5828a8117009c72c836f004e47e4a1940418116573c3c4402786de001c013836f28320c341b48041011a0a6c8c697e10d0e55f409181c10b2e40fc46b408daaba0dbc0138369011a02240b8408d86de506414d8063061a015c1b4802700820bec005829d0bfe46340e3903f1a51010600589a505120a6c3c58203231a0224abe8c870082018a013c36f28320c341848369001603b40e080c9004e0a6c8c691f9025a0234be4823d297a028c1d886ad007d028e14d800b036a018c319829d1b4202240518a1a811b0a6c3b684e91142018c04680418c660a72013c36901da0704064836f2832002c0659431004e04a402098450535010618484e928320c3417d8041231a015c03181c7053a17fca2b40c986de001a04cc17d2cbe025c8a9811702f101868cc8f6f1819016e75a81971ce501564bc956f181900de8d1935d02160cb2015d54d295d00a6064943b0052018400597a480530acc03080c900aa5a5c0058f0f05665c9405a84090d1200dc1b1806105620324013802900560db4156804d00061664ae5844b16c253f4b7d405582c25a6201bc0c900c20ac4005805b02c2015424e83ef07ee32b404c80372e490266064800b00c2026402d40c980c20ac4026800b0192000c2d886d709725a9c36883b1028e002c02d88fb06da3c940b4810f011e07b20a3c00b009a032400180610b6212e4b5381468193018488a4099aa8e36f2030c00b009a063415682b300c2) (ReplayFast.packedGroup 6 0x35c0cf837a80630aac063827e805b19ac01680312db6174c2764019815a0062098c01b2229049e4f389df23a6277207bc4ad311503be53d812b0c0229fa037c029009a05440378a2d19de2922017c02f01de09cc10f80692b75015e07b96190c9d015606b805506f5007655e81c315fa0a5c33b801d00ae049c2f3835303721fa4c1281630262001c004800306c6437a098cd350a9206eca818146824f070c00e805715fa05541ab8127168500760e18afd06b20d5c01f8afd03860d5c1ac801d0376008486f412784661a6c14b8677229e1c949fc88b5024e5ecc3fa887503a2075439c82650b8e1b1c30b81eb03e1007635b835716860d0c119869b052e19dc00e873b32165b3424d803f1ec2471446188c102f205cc0b083e10b1217fc0f4820f0fda2124a43982704ae05040cb81632e2e178c044813102fa13aa0e1cafd02de5b345a141bb82b229520dcc23706a61a94939415982b206ec0dc84fb158506ee5c3889902b106e692d93f718320a4c581406d80da0df20d9d0a31cd606bc7a441b1a29e276a0d5c19d26a60cca0d4c0031481069e7b293a7221d06868c28d98833f009c02a419d84764e5a034c069035501f61fb8167009d003e007807c8337003c1984199801e0eb20cbc00f088d064e0078c7a831b003c50c4185801e33f20bfc00f319505f6007945282f3003c4e64173801e27420b8c00f185505be0078a7882db003c6194169801e2b520b1c00f178505860078bda82b3003c60e4155801e2e520a9c00f13d105460078a4a829b003c51d414b801e29da0a3c00f1849050e0078b528283003c61b413f801e0d3209ec00f152904e60078b5e826b003c2ba4133801e2cba096c00f178104ae0078a848253003c5574123801e2b4208dc00f177904660078a6c822b003c608410d801e303a085c00f157d040e007857080cf003c397403380ce641c08c83330822104c16280328203003c14d40e5801e039206fc00f0ae5037673d80dd21a9024634b80710ce6535c456912701220054c4a9803160502463258ade80e3003c57f400d801e4abcb6c8071001a60dc397810d098214a4291408ba65a50c42d84085801e0d5c5844039ad3e597c2d84021801e15ec04285770b12008401c859d0b36024406f808b1cd1037e01c965f02fa0d6476a4091807248149d080df012240041b7819081bf4e840be83250072597c1c68f2509ca037c27e85032d8a176c013800b014a42b400488a72222038410b8c2d02a6381488440dfa74204fa01cc039000e4e8406f8f6b2f4a13cc06040dfa8d640040604039866a27d440489c28043003c01c8085004234c201cc00f010a18b42ce800b001213d42728589230a009c88480e9222242b40108f11042e054c1c680391c09006621a96d90219003e00c800e81375b2c0bd810f1a9901e606093531d9900fe00190de8033037c03c853f013600640be806f02de00fc7e040df80f214fc04d801902fa15a40a8407980f203c2006c5ad0b4e236c6568165001901e603c856502aa006203cc0df0aca1a3c203827d2a064d1403c81592e264c5cb288da7031101e69b4817f0aca0bf42b4872d0d160064095987f017222ea038d5090aee01e403840eb80ba24d42ac40e38dc60fac2f982232bf6076c018962481b763044228b84803b0d5c00e894c80f31c5c15f8115091101ce25e900e80e31d243a6403b830a2db42588e42806f00e40a082a0803715bc007c01b06960d6400c800f004e035a007c01b283a026c1a5800f0032000cc0783592dde601c6e4401b806e006c0078019000600ec0218733248623143ce9853113601ba02dc00326d900de007801902fa000c7e0816f01e1006e00d800f006e0064001807100b60064ab8889b2dde23541aa836521bd016e00d800f0032000c02d40718032003c001801b02fa016e0b68fc08037003c00c80030036003c00c8003008603c444d8003036e01cc54c80ab020900de0038019006e2c641a18a98806f0ce419e8a8c803327ec00c803700b627b401d810101364cc42b382d706ae01e403882cb06b23bfa03cc05b13da00dc080809b0696159c1ab835921650196058850e803300dc02d89ed00761ccc4fd80df00ca00646284065806e037c4fd805b13da00ec39980652fc2006600c8a0e80cb00ec01b85691482037c02d89ed141e03ac1a98138806f016c4f6803700761ccc4fd89d7023612ec505405b806e016c4eb803700b6452c50581f90075016e085823b06b6038a01bc0db006e016c2b28221141e0d5401b80db0d0e019402d85650442283c01d89fb0e665f8419a88c913da4904260872d307653cc1fa835d037214842ce957d1265016e03c803701b61a1c01d806513f61cb4399809b141e016cbf080d9248227b449184bb0245016e01d809b141e01e401b80db0d0e27ec399876d066a23244f6983b055a490435683f509820d740dc805b037a5f2408140bb808e16aa03cc06501b600dc34392bf0bfe1cb4381932f0136283c96782ad13da0d4c1af40378216036c20b868700ca1cb403c86ab2f6e00ec52087050e66003c1a5809b271e00dc4f680bb01ae4ffc22d88c522a21e742878ae310f6163203cc0db0d0e00ec03289fb0e5a105c007811b141e04a44f6983b24820fd4c048079084e18e2094c7330d4a10641a987910247230c4ec98571485)))) (q (q (ReplayFast.packedGroup 6 0x6734005953d0af200bc20684ff2d3a00143578057038e03947b74057833e19ba01ac02b0026047404481bd0af2103406c807d09d2454c38b96f880271acc015801f02a610342bc801300f601fc04084ab327a0014797843500163dba009c579002603ac007401382a615e406c84cb018e0d742908035339a004a01ac0ad2bc601ca015c11d02a610342bc915522ce003c06c817702ea0c74033802b0d661edc0ca85d72dc900ae007835901b200aca9e819f06520ef40fa80a4805702b4039803d12ed007e0d8803501a6054c08e8579022200ac32c8107003e10d4a9e80f902b6002c0668939009e5c441ad805682b715e4069801f037a10d200fc11d005600d40698579003e14140b285ac803f06c40a9811d0056369c9b1876f01a600d404b85510222041c6208067003e09dc2bc85a1125a01ca00fc0cd03e217bc1df801f0bb5054e2bc8064809f05bc0a9804e827f11b41f3877c81770ccc32c8661047620b2032c10100763f0400781ad24aa019201dc03b02020eca01dc58f297e04fc0ad80d911f600ec09f80d90175056e01d94bf027e10d445280468077056c01d800e82b7056c007813f086a0d648fe8015125a06720adc00f159606748ff413f827e04c201dc77123fe0d6492a86590cc21fc4416803a827f08a400740e7a60207ca003c13f000e0b42057c093031d00f6ad3815b26c650349a9810f1ea254f4b4a84f9007a627c0ad940d09de4dc48a69185015e453400b86b500d2019c073804703ae2cb201ec6610cd600f49cb419d8cc219ac0ce823b007b00f423f41a3835e068a0aed1a32d8a0b4202ac00100a902262bc82550712369c0ae4045850601143608088835f34b44874187a1b63a4c0d78f648197025c9a98187019506b686f81ad1d2d086e2c180210b0d073e17782730181055600a8002826b04d4075410d800204340e7402b82aa00aa0b9c1730055065e0cb802a81f303e40154019803200aa006c00d0055038e071802a81eb03d4015406b80d600aa030c6b700c103ce079802a82430484015415f82be00aa026c04d0055086619d802a822304440154215887200aa011c02300550316062802a842748fc01540e781ce00aa000c0010055083ec70802a841b1014015420b881600aa104c8310055081e35b824c83b7076c01542038d6e3252100c6b71eed07fe35b8bdc83fb148c01541fbb2d600aa0fcc7fd005507ce46d802a83e30d4401541ef8d6e5a220c2c6b7030907b6c00802a83d71adc89b41e789c600aa01ac0350055078e0fd802a83c323bc01541d78d6e25520eac6b718b50746b22802a839f217401541cb898e00aa0e4d8330055071e35b970c83635b5c01541a9876200aa0c7c6b72991063635b9490830f4a3401541798d6e18ea0b7c6210055054e30f802a82331b4c01541138d5a00aa086c6ab0055042e344802a820f1a1401540fd8d6e133207bc6b70c79039635b863281a712bc01540cd8dc600aa04ac0f108e6042a044c60f012901f6270818680df011c0dc405f86ae2532026c0013059010e117807c805704345a0872501a62e0455d86812d9a00ac57d8293180d00be2b18089031d0096012837e8057542c086402985fa5e92012c00701ad000600082ad0566001c005802f001e1dc4012818901860344b4a847b08d647fa012c0290016001c1568001005e0094007877105620a5436b86d10762017c0bc8113243d009617e80470232022c1c94001800e0ab415882b300160044012837902a65a84051810700024a5c07b8582800300943b7880102a6004436886d7000e002c1bc82ad05620acc051810701ca00ac3898001252e03dc07e8243101e01ba012c04300520ab44f68007001601340668357004903360b7801b0ede001c00581350a9e1a24066416f809a010c0059960809b0ab402680070016143c0a984f502de006c1e59695073105be27a8007055a002c2be807882a7001c017414d837629748e48a2a81ef05341db80f70afa1aac25689570c9a357c8ac850a829b23341bc405380a60bf4259414b891a010a080c359001d001e1b1800706b2040209fc0d700220df208cc4af0af616b205ec6e30ed20182032c0ed3256032a008c13f00220db41b1800b052a0cd40328029009a0ab44fd89ed0d4a0d5c9fb88c3117e1fb43fa879b036205bc0a987330466471497d8267276e07a408c80bd029a0bbc34280a30d56043c047881080cb00441b1800b052a0cd400a8003035227ec032835713da052c34b818d02a21c9487b95190e7207161498a70829730340a589e50e661c84149868130a25462032c065181a052c4f2941f282d0196c618697031a230c43a86c7091601940ff40cd8146033425440c3818257ac051401186c60044017c00b063229944bb4011805e030c0218363001635e40e295e3281a4454246807713422edc4bb8403087a00443b041c586c6002c18c402f80160d8c18c802f06c6002c061992712ed030e1b1800b00e500be1b68363038a1d2426c800b12ee025c01780a50185071626c8363001615848a8841324b20eca0e1c1b90942005c6c941b9894250e207dd0df1d2e06bc7b440f981f603e20cbc029037a11dc37141938326010a07cc0f901da38c20bec3191d9a0bf4316417980121c3c0514173926a1c520aac4d92dae04448a88749012e1a1403380c2828f) (ReplayFast.packedGroup 6 0x5b42f4883d03d22484b8281632e165bfc207404780b62ff2011c23b001224d41499255000207ec10481f9023a05cca5f88a703ee058c0b48b43020e02ac0b6802303b22ff40db8db8805b004c02e8293227649541a7801502d2050400a8b4303865944b628009004e032401682ef0cde07a4453831d00c606ec125904d00963cf2016c009057a055cce6937100ae000c178850703d2659a009c0090e96004c01680470006015c1ab8090808f00b4004800d00ca05d402396952b4e54f40ae88d4808f01941a7800912ee03ec00593ad2ca2055c8da802706ae3764cb2812a805b1d2c009834f001208ec016800d00ca011c4bb80fb004e002c9d69231339a39248c580d7116202c40eb8060808f004c3a5802d001a019411d834f001200d4013800b2462597c07699c701ae1accb88804501fa024c88a40458c9e00e60ff80bc806b52fc00680650012001c8d188d4805b1d2c1a7800900060bf4002803302ee00b4a5f97c9268201dc0e9402d80121d2c001834f05fa00cc0128175011e05dc2bb823b0026006401680b52636023403b91e32cba080c022402d8e960d3c004800300320bf46dd803280330bf40198025037e011c00c4013869e0d5c03880010476084c3a588a703d207eca5f823b03f2002492a8293227605cc0fb816b066a041c011802d002604cc0a18139224249f492d402d824621fc55b40138e960024001802d03b2004c654812c805b1d2c0048003023602ac0b881b70209008e0008009001a001403f802d03e200e2009c5bb2f9d00260a880090026008c00d842a8013008c009800f00f2015419a89fb0e4a00240f3806f00da1a0401a89ed2fae2974044810d0b0e019a01ac01300f200240f3806d0d02015401189fb0e4a0cd40e4808921ee1a7403d8a5114b20c0c5134009801e01e40008013018a017c4f68113042a07ec1ad88e5020e52fc1be80a100d601b416e800932ca00d476640898046004c0a6405f80f2031401189fb0002004c352835702020df403583cd00da507c3c8405580f201540074013801e01e4009833500be290402ac35900a9017e08e805f036a004c01183cd13f624fc1a28249226501d607a915880bf004c03c8001066a003c1ac837a8027004c520805f0d0214fc011800f00f204741e6808913f624fc02996cd00ea546445a88b3020e042c324869d0fda21945288a7111d2299c4c88a27253e1cdc12c92fb0c220bfc054989c8113017c03dc00f13f65b3413d401380f2017c0078013039201ec4f6405f80be04744f3405f8046003c38e89dd0ef222b4893925b00be09ec4f1406d824e008e011800e80cf279c51c806700f201942d5965f03f617444f6406780f202b417e85d1037e01944f6934103f5008e01189fb011201b403389ec80db1ce4399806c81134f240b585cb00cf5b344ed4023801e019c520805700f2008c4ef8a5d0e660d644fd914f116a22b4440912727fe5f444f68a2f0526034c10c8a5880cf01e400789fb00ce041c4ed807580f2453cb6688ad13da449c0b982930301019e00789fb023a18240338a6b156e5b341a289ed21ee0a4c34e8a6680cf003c08e83590b1201d4033831c80eb27ec15e8a5d13be006cb8096cd19d207640f289ed0c06413c03a8a5880ff0bf4006407d81860622031c0631bd501eeb6689fa80f3054400782bb115a449c6e093f724b627b4036c0150389015e2bb800c808f4c5ca4e800b23c500d617e8025052a00bc2d8800f052a011c160402f9c520332012d69f0b3a0bf41c99951005e0b6c012402f8646003a016c59d05fa00b4b8997a4805b5a7c17e91850b3a654200fd7a5230a0302009c00d0aee00140168013005e0d6c17e808b003e0342017c001001a15dc002837d05fa00d4035802f007100b60fd8001001a15dc002801906b200b41be4053927e1dda028c00106f900d6019800e805f369c9a0402d80f24a5c0514019801a15dc002859d0b36165c00980192cbe5b14ce69613005a062c9be8a031daa2e841918c31017d00b600c9613002600342cb859d0316002cba083a107e238a2009c013003300342cb800f00660d940294013801a16742cb96130002057c090818a801b0064000801303ce003c016800d063a03640af8066805b004c03299cd001e0014b2f835901f50066007801900ca004cce680052cbe0d6401685a3030d00b6009801900ca6734002965f00160d640dc819f2aa200b459896512d8a0bbc4538c2d037e06f400481b301c2085c06780bd164e047c67995c8805b0064002949f0179006600984d90e92540c007831d057a0474033800b06b212840cf85f105e2583c45381ff0bba195c2ac80d90179004e00980b30026003c0328175063a1d2426c800500ce006421a85f1015a5b649578489005a528a00cc013001e006403281772a0602e43a48137000a00bc7b88046805f1494294800f00ca0af43a4813701b20d640238977035601b49a198b50057063459640198026003c18e806700ca05dca8180b909b2001400c81070a5214940b993530056156406c81cb00ce07f400080fe8057004c007831d00ce041c00c85250a52019432f8051005607340ee820c805707d410640138026001403293410b7a10d400fc11d1b4d004e68580652bc60952002c101000a036401a870b22a5001600f802b0026047404481bf02a6)) (q (ReplayFast.packedGroup 6 0x1c98b900100ee015ca064007a30a00241ac800123cd001600a8359000200fc0044001800e00041a78009002a000c0398009000200540018007069e25dc0038001001a002400a8003000a0d3c7a8803d029500360048001000e055401d4007800e00040aa8008800f002c003800d06de01d2006c00d02ae0d3c003800b0002035c0e1806503824c9c192937101f2005417880e3027604c2006c34f003d001e00380270011001e002834f00ca54f407d800b069e035c0329651064a0014a9e800124624eb40e1833502ae673408791b5231600546ec82f132ca001c01c813a800f0024a058069003222240774001800a0d3c003800d0026000400b81bd09420194b80801b064a0dbc010810f236a0054178999b23320072010c017069e001c00fc00500ca54f407d401b8016051a00bc00704aa0d3c00380650002004c002801b031a005a00dc34f12ee0d3c7a8803d2d2a388c0d28dbe8003004c003800d000a0d3c000806502ba007c1be8255004203340269713003500860b38065001a08bc02194ad0352032c0d1900101fd007e1a7800700ca00140de953d003e503407d401f869e007c0cf84a1037a06d4000800700ca0c94006920502d65c040048013000a008408791b505e20814ccd8081019a013424580d3078e141c2678023010a066c1ab91cb0255008e002834f003e00040de800700ca008408791b5033e0c9417880f300260034b80999b094248141028081019a034c1e385070e060744267833502d6182417c88ad117a150c0784021869e067c00384a10081007e00081468027007c0098007000a0d3c01093c1037e1a7a010c19f12ed007e0098007001a0d3c1b7806512ee0dbcc9380728037002406f8f7080270d3c009800106fa06f40df804f019a078c0d44013800e0194002834f002e54f407d8013000e01941a78005002e59440de800b064a05ac006937105e2229ccb28094803304a432d8aaa802f1eb41be4013869e035a003c007000a0d3c17e8009029e00942d8807d2b4e35ca003c0090042165c003834f00666734002953d1da9001e00480210b3a165c1a79701001206fc0058005069e1dc415e819f000e3d7405d801183420a62003d9cd04ba0bbc111802e800b0d3c92a8009000a0044003821b05fa00940108031262e004c00581bd033e673402c802f016e0262009d25500120014003821b002244ec1a7801f009600b413f400780220014004829322764954003834f00261d2409b80170096008c00c80c501b202b401582d0802f004c3a4801104760054002913b066a0a4c92a8007069e002c25081bf01365c4404b809d03ee229c0fd89a50d260ca43398053116a21d400b848b07ea0fb436185dd2af1005e008925500261d24002823b0942026c04b81fb00160d3c0df97112ca2027c0de817f069e26940438b271edd004e008801524aa00149028293000e0d3c0098017001612840df819f339a016407d8329268212ac05e80e5014e05fa00bc011000e495413c80192d2e005a00cc00524aa008c00bc0190011004e0049255000207ec0f081f701ce004c12a82d1024a060a009c1bd037e597c2748197041d004692a8005240a0d3cb808009052644ec00880130036044c0fd811d03c20274c9381f702f6045c01480172462009c0e1965f03b60f2410a81ed0232040c8cc81a702b100a61a787492b0e064200dc34f24aa44ec00480052e02004c008801500361d24058809b012e027414480fb12ee055c724805b264e080c030401ba4aa44ec008834f000a005400497010026005c01381c3339a006c07d4017a4aa44ec008834f000a057400497010026008c46a40138006086c0098580800b00540028009069e000c00b803512ed005e89d801700120014001801105264eb49188027038605e4014820100c100a689d81c30012009c92a80050022005c001834f006209fc724801b8052006a00bc005001204740b9810b000604d2002c34f001a002417e801724aa009400282fd0b6201f4a358d72805300240139231275a08ec1a78771000603ec032965f0d6600a402280a703de0e1a022c0f7030a08fc05e4029842a07b408381208037597c359823b01da5c4400d80450261006eb2f845724621dc4233813f03de02bc23c841705c50066ab88f70802f0014019965f0031004e35987410022005c13f809d324e11ec0414007869e49540048013000e002c01396c52ca2006cc93815726e2359c13f8dd904366594679813c803744ec00a81c30012009c15e82f30e9200a4004801b03260e3a014c23b00120af492a802705e65c0402c81df0cde0bbc89d801503865944005920505261dc40de81bf0052051410d82fd04fe1ee40238e29040e2c9c346818a808f002c0e4820b031500a688a80d901be02f40e482070d1a07aa003d2552ae2495401480070012011c3a5802900060d3c92a913b0026012c02e4029a4aa004c1a7913b0096008c02a802900bb01cc02dd92719bd00a6014800880470024a5f9001004501561a792552276004c168804b801200441b69697039e5e94c9382fd12ed007e0049255069e551c4048109015a05ec04b801e808f005408a402d801252fc014402384fe086c0d74013869e004c016823b24aa0a4c0bb8023002a00240b48b430282011c006800500fe015c01281610376496c06d81991186) (q (ReplayFast.packedGroup 3 0x60018b1d06b20004004803f00060d64002819f23460024000828d01810016001835905de001402880c103aa0df2002c359000200142d190dc800b5b14b28800b00060d6417788a700020014a9e825b03ee03241948f592082128c78190d501d20f3c0248211006d001661680d701ba001a001c359057a000400296512d8a055cce68009004e04bc4538c2d0006003402b99270192437456c80d9000d00364538009004e055c1ac80011fde070499380d5000f070c064904121b20e3478190a321aa08440a4400386b20af40028157021e0054ce68009004e04bc45396c52ca200048ac947500ae000c1834005800a) (ReplayFast.packedGroup 1 0x7800100ca00240aa800123fe09040048359057a05f403282fd00121dc405d96110021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34558 : (runProg 6 (evenMask 217) (s34558,get4 s34558 0) p34558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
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
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R (R Z7473 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R (R Z4793 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1888 53),(R (R Z5774 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2667,(R (R Z6855 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R (R Z7666 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1169,(R Z5069 u86 86),Z1169,Z1169⟩,⟨Z2025,Z6114,Z2025,Z2025⟩,⟨(R u53 Z2762 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z4134 u86 86),(R (R Z7832 u64 64) u128 128),Z387⟩,⟨(R (R Z1415 u27 27) u32 32),Z5277,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,⟨(R u121 Z2932 121),(R Z7142 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4557 u42 42) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,(R (R Z5547 u42 42) u106 106),Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),Z6719,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3203,(R Z7316 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7510,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4841 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1946 u46 46),Z5829,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2699,Z6901,Z2699,Z2699⟩⟩,⟨⟨Z225,Z3858,(R Z7702 u47 47),Z225⟩,⟨(R Z1203 u32 32),(R Z5113 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,Z6182,Z2056,Z2056⟩,⟨(R u53 Z2819 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4258 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1473 u61 61),(R Z5336 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2267,Z6486,Z2267,Z2267⟩,⟨(R u57 Z2950 57),Z7186,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4577 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1760 u106 106),(R (R Z5663 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6746,Z2493,Z2493⟩,⟨Z3351,Z7360,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5966,Z1966,Z1966⟩,⟨(R u53 Z2724 53),(R Z6928 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,Z3883,(R (R Z7758 u64 64) u128 128),Z304⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5157 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2076,Z6253,Z2076,Z2076⟩,⟨Z2878,Z7080,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R Z4308 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1510,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1510,Z1510⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6565 u64 64) u128 128),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3028 121),Z7220,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4680,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1805,Z5700,Z1805,Z1805⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,⟨Z3417,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R (R Z7596 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1137,(R Z4884 u78 78),Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z6034,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2745 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4016 u78 78),Z7798,(R u4 Z346 4)⟩,⟨(R u91 Z1378 91),Z5227,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2128 121),Z6310,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2909 u128 128),Z7118,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4476 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1633 96),(R Z5412 u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2347,(R Z6662 u47 47),Z2347,Z2347⟩,⟨(R Z3099 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4761 u78 78) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z5755 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6827,Z2613,Z2613⟩,⟨Z3495,(R Z7441 u47 47),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R (R Z7482 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z4797 u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R Z5780 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2672,(R Z6871 u47 47),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R Z7675 u47 47),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5076 u86 86) u90 90),Z1176,Z1176⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R u117 Z2782 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4150 u42 42) u86 86) u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5290,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2237,Z6402,Z2237,Z2237⟩,⟨(R u121 Z2936 121),(R Z7159 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z655,(R (R Z4563 u42 42) u106 106),Z655,Z655⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z6727 u46 46),Z2454,Z2454⟩,⟨(R Z3207 u128 128),Z7338,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7518 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4845 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1950 u46 46),Z5839,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2704,Z6909,Z2704,Z2704⟩⟩,⟨⟨Z244,Z3866,(R (R Z7726 u64 64) u128 128),Z244⟩,⟨Z1215,(R (R (R Z5138 u42 42) u86 86) u106 106),Z1215,Z1215⟩,⟨Z2060,Z6210,Z2060,Z2060⟩,⟨(R u117 Z2833 117),Z7062,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4273 u42 42) u90 90) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1487,(R Z5357 u90 90),Z1487,Z1487⟩,⟨Z2275,Z6494,Z2275,Z2275⟩,⟨(R u121 Z2973 121),Z7193,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4582 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1764 u106 106),(R (R Z5667 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2502,Z6768,Z2502,Z2502⟩,⟨Z3357,(R Z7367 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,(R Z7554 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R (R Z4865 u42 42) u78 78) u106 106),Z1087,Z1087⟩,⟨Z1970,Z5986,Z1970,Z1970⟩,⟨(R u53 Z2729 53),Z6937,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z323,(R (R Z3935 u42 42) u106 106),(R (R (R Z7767 u47 47) u64 64) u128 128),Z323⟩,⟨Z1299,(R Z5169 u86 86),Z1299,Z1299⟩,⟨Z2080,Z6270,Z2080,Z2080⟩,⟨(R Z2884 u64 64),Z7086,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4382 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1520,(R Z5390 u90 90),Z1520,Z1520⟩,⟨(R (R Z2321 u47 47) u61 61),Z6578,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4696,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R (R Z5710 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2585,(R (R Z6792 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3424,(R Z7408 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,Z7633,(R u68 Z161 68)⟩,⟨Z1155,(R Z4890 u78 78),Z1155,Z1155⟩,⟨Z2008,Z6054,Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z6985,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4031 u78 78),Z7810,(R u4 Z353 4)⟩,⟨(R u91 Z1385 91),Z5247,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2210 u47 47),Z6330,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2916 57),(R Z7124 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z595,Z4497,Z595,Z595⟩,⟨(R u96 Z1638 96),(R (R Z5522 u42 42) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2388,(R Z6678 u47 47),Z2388,Z2388⟩,⟨(R Z3103 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z917,(R (R Z4766 u78 78) u86 86),Z917,Z917⟩,⟨(R u68 Z1853 68),(R (R Z5759 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R Z6836 u47 47),Z2639,Z2639⟩,⟨Z3527,(R Z7450 u47 47),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R (R Z7488 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z4818 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R (R Z5786 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R (R Z7682 u46 46) u47 47),(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5084 u86 86) u90 90),Z1180,Z1180⟩,⟨Z2038,(R Z6154 u46 46),Z2038,Z2038⟩,⟨(R Z2805 u86 86),(R (R Z7030 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4174 u86 86),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),Z5305,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨(R u121 Z2940 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z663,(R (R Z4569 u42 42) u106 106),Z663,Z663⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6736,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7348,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7526,(R u65 Z33 65)⟩,⟨Z1023,(R Z4852 u78 78),Z1023,Z1023⟩,⟨Z1955,Z5858,Z1955,Z1955⟩,⟨Z2710,(R Z6914 u47 47),Z2710,Z2710⟩⟩,⟨⟨Z251,Z3875,Z7733,Z251⟩,⟨(R u96 Z1226 96),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2065,Z6226,Z2065,Z2065⟩,⟨(R u117 Z2845 117),Z7066,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4277 u90 90),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1498,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1498,Z1498⟩,⟨Z2287,Z6514,Z2287,Z2287⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4608,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R Z2506 u128 128),(R Z6775 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3375,Z7378,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R Z7562 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z4871 u78 78),Z1093,Z1093⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R u117 Z2737 117),(R Z6943 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3993 u78 78),(R Z7783 u46 46),(R Z332 u79 79)⟩,⟨Z1310,(R Z5185 u86 86),Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R Z6284 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,(R Z7091 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),Z4405,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1567 15),(R Z5397 u90 90),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2328,Z6630,Z2328,Z2328⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z869,Z4723,Z869,Z869⟩,⟨(R u4 Z1822 4),(R (R Z5715 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,(R Z6802 u46 46),Z2600,Z2600⟩,⟨Z3452,Z7421,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,Z7647,(R u68 Z165 68)⟩,⟨Z1160,(R Z4895 u78 78),Z1160,Z1160⟩,⟨Z2012,(R Z6086 u46 46),Z2012,Z2012⟩,⟨(R u53 Z2754 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4038 u78 78),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u91 Z1389 91),Z5261,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2220,(R (R Z6346 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2921 57),Z7131,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z609,(R (R Z4516 u42 42) u106 106),Z609,Z609⟩,⟨(R u96 Z1646 96),(R (R Z5532 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2398 u78 78),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7299,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4780 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),(R (R Z5764 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,(R Z6844 u46 46),Z2648,Z2648⟩,⟨Z3534,(R Z7457 u46 46),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7503,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z4824 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,Z5808,Z1928,Z1928⟩,⟨Z2693,Z6892,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3830,Z7688,(R u65 Z213 65)⟩,⟨Z1189,(R (R (R Z5105 u42 42) u86 86) u106 106),Z1189,Z1189⟩,⟨Z2050,(R (R Z6168 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u53 Z2809 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,Z4212,(R (R (R Z7852 u47 47) u64 64) u128 128),Z436⟩,⟨(R Z1469 u61 61),(R (R (R Z5330 u42 42) u90 90) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2259,Z6466,Z2259,Z2259⟩,⟨(R u121 Z2945 121),Z7179,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4573 u42 42) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨Z2485,Z6742,Z2485,Z2485⟩,⟨Z3317,Z7353,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,Z7533,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4856 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,Z5869,Z1962,Z1962⟩,⟨Z2716,Z6919,Z2716,Z2716⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3879,(R (R Z7740 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,Z6238,Z2070,Z2070⟩,⟨Z2865,Z7076,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z529 91),(R Z4291 u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1506,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1506,Z1506⟩,⟨(R Z2292 u106 106),Z6538,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z7201 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4674,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,Z5694,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6779,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R (R Z7387 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,(R (R Z7577 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1101,(R Z4878 u78 78),Z1101,Z1101⟩,⟨Z1984,(R Z6018 u47 47),Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6952,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4009 u42 42) u78 78) u106 106),(R (R Z7790 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u91 Z1372 91),(R Z5196 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,Z7107,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z580 68),Z4472,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5405 u90 90),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2342,Z6646,Z2342,Z2342⟩,⟨Z3092,(R (R Z7264 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z882,(R (R Z4757 u78 78) u86 86),Z882,Z882⟩,⟨(R u4 Z1831 4),Z5748,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z6823,Z2607,Z2607⟩,⟨Z3470,(R Z7431 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R Z7656 u46 46),(R u68 Z169 68)⟩,⟨Z1164,(R Z4901 u78 78),Z1164,Z1164⟩,⟨Z2020,(R (R Z6098 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u53 Z2758 53),Z7007,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4125 u86 86) u90 90),(R (R Z7826 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u91 Z1393 91),(R (R Z5271 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R u57 Z2928 57),Z7135,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4536,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5543 u42 42) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2429,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2429,Z2429⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7304 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z950,(R (R Z4788 u78 78) u90 90),Z950,Z950⟩,⟨Z1871,(R (R Z5769 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,⟨Z3547,(R Z7464 u46 46),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7475 u46 46),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R (R Z4794 u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1900 117),(R (R Z5775 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,(R Z6865 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3791,(R Z7670 u47 47),(R u68 Z174 68)⟩,⟨Z1172,(R Z5070 u86 86),Z1172,Z1172⟩,⟨Z2026,Z6122,Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z7017,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4141 u86 86),(R Z7834 u47 47),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),Z5282,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2234,(R Z6386 u46 46),Z2234,Z2234⟩,⟨(R u121 Z2933 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4558 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5548 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6722,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3204,(R Z7317 u47 47),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z7511 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4842 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1947,Z5833,Z1947,Z1947⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨Z228,Z3859,(R (R Z7704 u64 64) u128 128),Z228⟩,⟨(R Z1207 u32 32),(R (R (R Z5128 u42 42) u86 86) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2057,Z6186,Z2057,Z2057⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7053,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4265 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1476,(R Z5338 u90 90),Z1476,Z1476⟩,⟨(R Z2268 u42 42),(R (R Z6489 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2951 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4578 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1761,(R (R Z5664 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2495,(R (R Z6747 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3352,(R (R Z7361 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R Z7543 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z4862 u42 42) u78 78) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1967,Z5970,Z1967,Z1967⟩,⟨(R u53 Z2725 53),(R Z6929 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z310,Z3884,(R Z7759 u46 46),Z310⟩,⟨(R u121 Z1279 121),(R Z5162 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,Z6254,Z2077,Z2077⟩,⟨(R Z2880 u64 64),(R (R Z7081 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4373,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1517,(R (R (R Z5379 u42 42) u90 90) u106 106),Z1517,Z1517⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6566 u64 64) u128 128),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7229,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4682,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5705,Z1808,Z1808⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3418,(R (R Z7397 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R (R Z7604 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1146,(R Z4885 u78 78),Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z6038,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2747 117),Z6973,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4025 u78 78),(R (R Z7802 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u91 Z1379 91),Z5231,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2131 u106 106),Z6314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2910 u128 128),Z7119,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4484,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1634 96),(R Z5413 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2376,Z6666,Z2376,Z2376⟩,⟨(R Z3100 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4763 u78 78) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1838 4),(R (R Z5756 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z6828 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3498,Z7442,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R (R Z7483 u46 46) u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4814 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R (R Z5781 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2675,(R (R Z6873 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z181 1),Z3806,(R (R Z7677 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1177,(R (R Z5077 u86 86) u90 90),Z1177,Z1177⟩,⟨Z2030,Z6142,Z2030,Z2030⟩,⟨(R u117 Z2784 117),(R Z7023 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4151 u42 42) u86 86) u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5294,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z657,(R (R Z4564 u42 42) u106 106),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5563,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,⟨(R Z3208 u128 128),(R Z7340 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7519 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z4846 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨Z2705,Z6910,Z2705,Z2705⟩⟩,⟨⟨Z248,Z3868,(R Z7728 u46 46),Z248⟩,⟨(R u96 Z1216 96),(R Z5140 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2061,Z6214,Z2061,Z2061⟩,⟨(R u117 Z2835 117),Z7063,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z4274 u42 42) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1495,(R Z5358 u90 90),Z1495,Z1495⟩,⟨Z2276,Z6498,Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z7194,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4600,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,(R (R Z5668 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z6769,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1088,Z1088⟩,⟨Z1971,Z5989,Z1971,Z1971⟩,⟨(R u53 Z2732 53),Z6938,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3985 u78 78) u90 90),(R (R Z7768 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1300,(R Z5176 u86 86),Z1300,Z1300⟩,⟨Z2081,Z6274,Z2081,Z2081⟩,⟨(R Z2885 u64 64),Z7087,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4393,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),(R Z5392 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2322,(R Z6590 u47 47),Z2322,Z2322⟩,⟨Z3052,(R Z7253 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z849 65),Z4714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R (R Z5711 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2597,Z6796,Z2597,Z2597⟩,⟨Z3427,(R (R Z7410 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R Z7639 u46 46),(R u68 Z162 68)⟩,⟨Z1156,(R Z4891 u78 78),Z1156,Z1156⟩,⟨Z2009,Z6074,Z2009,Z2009⟩,⟨(R u117 Z2751 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R (R Z7811 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u91 Z1386 91),(R (R Z5248 u42 42) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2215 u47 47),(R Z6334 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7125 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4500,Z599,Z599⟩,⟨(R u96 Z1640 96),Z5524,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2395 u106 106),Z6682,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z924,(R Z4773 u78 78),Z924,Z924⟩,⟨(R u68 Z1854 68),(R (R Z5761 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,(R (R Z6838 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3530,Z7451,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R Z7498 u47 47),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z4820 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5792,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5085 u86 86) u90 90),Z1181,Z1181⟩,⟨Z2044,(R Z6158 u47 47),Z2044,Z2044⟩,⟨Z2806,(R (R Z7031 u46 46) u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4178 u86 86),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),Z5308,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u121 Z2942 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z664,(R (R Z4570 u42 42) u106 106),Z664,Z664⟩,⟨Z1718,Z5582,Z1718,Z1718⟩,⟨Z2481,Z6737,Z2481,Z2481⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7349 u46 46),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7527 u46 46),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4853 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨Z2713,Z6915,Z2713,Z2713⟩⟩,⟨⟨Z258,Z3876,(R Z7737 u46 46),Z258⟩,⟨(R u96 Z1228 96),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2066,(R (R Z6230 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u117 Z2848 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4282 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1499,(R Z5365 u90 90),Z1499,Z1499⟩,⟨(R Z2289 u106 106),(R Z6522 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7198 u46 46),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4609,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1789,Z5683,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6776 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R (R Z7382 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z4872 u78 78),Z1098,Z1098⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6944,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3994 u78 78),(R Z7784 u47 47),(R Z333 u79 79)⟩,⟨Z1311,(R Z5188 u86 86),Z1311,Z1311⟩,⟨(R u57 Z2099 57),Z6286,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2897,Z7093,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u63 Z1568 63),(R Z5401 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2330,Z6634,Z2330,Z2330⟩,⟨(R Z3074 u64 64),(R Z7261 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z873,Z4724,Z873,Z873⟩,⟨(R u4 Z1825 4),Z5728,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,(R Z6803 u47 47),Z2601,Z2601⟩,⟨Z3456,(R (R Z7422 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R Z7649 u47 47),(R u68 Z166 68)⟩,⟨Z1161,(R Z4896 u78 78),Z1161,Z1161⟩,⟨Z2013,(R Z6089 u47 47),Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z7003,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4039 u78 78),(R (R Z7822 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u91 Z1390 91),Z5266,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2221,(R (R Z6348 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2922 57),Z7132,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4520,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1649 96),Z5535,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩,⟨⟨(R Z942 u27 27),(R Z4781 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1862 68),(R (R Z5765 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R Z6845 u47 47),Z2649,Z2649⟩,⟨Z3536,(R Z7458 u47 47),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7507,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4838 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z5812,Z1931,Z1931⟩,⟨Z2694,Z6896,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3837,Z7691,(R u65 Z214 65)⟩,⟨Z1192,(R Z5108 u86 86),Z1192,Z1192⟩,⟨Z2052,Z6170,Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z7038,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z446,(R (R Z4214 u42 42) u106 106),Z446,Z446⟩,⟨(R Z1470 u61 61),(R Z5332 u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2261,Z6470,Z2261,Z2261⟩,⟨Z2946,Z7180,Z2946,Z2946⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4574 u42 42) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1736 u42 42),Z5659,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2487,Z6743,Z2487,Z2487⟩,⟨Z3331,Z7357,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R Z7535 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4857 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨Z2717,Z6923,Z2717,Z2717⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3880,(R (R Z7747 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1245 57),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z6242,Z2071,Z2071⟩,⟨Z2866,Z7077,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z535 91),(R Z4297 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1507,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1507,Z1507⟩,⟨Z2293,Z6546,Z2293,Z2293⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7212 u47 47),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R Z784 u32 32),Z4676,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1799,Z5695,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6781,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z7391 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,Z7583,(R u4 Z153 4)⟩,⟨Z1129,(R Z4879 u78 78),Z1129,Z1129⟩,⟨Z1990,Z6022,Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R Z6956 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4010 u42 42) u78 78) u106 106),(R (R Z7791 u46 46) u47 47),(R u4 Z340 4)⟩,⟨(R u91 Z1373 91),(R Z5200 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2906 u128 128),Z7108,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4473 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),(R Z5408 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2344,(R (R Z6650 u64 64) u128 128),Z2344,Z2344⟩,⟨Z3093,(R Z7268 u46 46),Z3093,Z3093⟩⟩,⟨⟨Z885,(R (R (R (R Z4758 u42 42) u78 78) u86 86) u106 106),Z885,Z885⟩,⟨(R u4 Z1833 4),Z5750,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z6824,Z2608,Z2608⟩,⟨Z3471,(R (R Z7433 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R Z7657 u47 47),(R u68 Z170 68)⟩,⟨Z1165,(R Z5062 u86 86),Z1165,Z1165⟩,⟨Z2021,(R (R Z6100 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u53 Z2759 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4126 u86 86) u90 90),(R (R Z7827 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1394,(R (R Z5273 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2225,Z6362,Z2225,Z2225⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7136 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4548,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5544 u42 42) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2432,(R (R Z6710 u64 64) u128 128),Z2432,Z2432⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7305,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z4789 u42 42) u78 78) u90 90) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1874 53),(R (R Z5770 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2662,Z6851,Z2662,Z2662⟩,⟨Z3548,(R Z7465 u47 47),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3582,(R Z7476 u47 47),(R u1 Z7 1)⟩,⟨Z966,(R (R Z4795 u78 78) u90 90),Z966,Z966⟩,⟨(R u117 Z1903 117),(R (R Z5776 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2670,(R Z6866 u47 47),Z2670,Z2670⟩⟩,⟨⟨Z175,Z3800,(R (R Z7672 u64 64) u128 128),Z175⟩,⟨Z1174,(R Z5071 u86 86),Z1174,Z1174⟩,⟨Z2027,Z6126,Z2027,Z2027⟩,⟨(R u117 Z2780 117),(R Z7018 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4142 u86 86),Z7835,(R u1 Z392 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5283,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z653,(R (R Z4560 u42 42) u106 106),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5555,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6725,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R Z3205 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7513,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z4843 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5835,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2701,Z6905,Z2701,Z2701⟩⟩,⟨⟨Z237,Z3860,(R Z7715 u47 47),Z237⟩,⟨(R Z1208 u32 32),(R Z5130 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,Z6194,Z2058,Z2058⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7057,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4266 u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1479,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1479,Z1479⟩,⟨Z2273,(R (R Z6490 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 Z2953 57),Z7190,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4579 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),(R (R Z5665 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,(R (R Z6763 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R (R Z7545 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1077,Z1077⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨(R u53 Z2726 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z311,Z3885,(R (R Z7762 u64 64) u128 128),Z311⟩,⟨(R u121 Z1280 121),(R Z5165 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z6266,Z2078,Z2078⟩,⟨(R Z2881 u64 64),Z7083,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4374,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1518,Z1518⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6568 u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4683,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R (R Z5708 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2582,(R Z6789 u46 46),Z2582,Z2582⟩,⟨Z3420,Z7401,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1151,(R Z4887 u78 78),Z1151,Z1151⟩,⟨Z2005,Z6042,Z2005,Z2005⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4026 u78 78),Z7803,(R u4 Z351 4)⟩,⟨(R u91 Z1381 91),Z5232,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨(R Z2911 u128 128),Z7122,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4489,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1635 96),(R Z5415 u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2377,(R (R Z6670 u64 64) u128 128),Z2377,Z2377⟩,⟨(R Z3101 u128 128),(R (R Z7287 u46 46) u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4764 u78 78) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1848 68),(R (R Z5757 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6829,Z2634,Z2634⟩,⟨Z3505,(R (R Z7443 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z4815 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R (R Z5783 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,(R (R Z6877 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z182 1),Z3809,(R Z7678 u46 46),(R u1 Z182 1)⟩,⟨Z1178,(R (R (R (R Z5078 u42 42) u86 86) u90 90) u106 106),Z1178,Z1178⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4165 u86 86),(R (R Z7842 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5296,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z658,(R (R Z4565 u42 42) u106 106),Z658,Z658⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6733,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3209,(R (R Z7342 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7522,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z5854,Z1952,Z1952⟩,⟨Z2707,Z6911,Z2707,Z2707⟩⟩,⟨⟨Z249,Z3873,(R (R (R Z7729 u46 46) u64 64) u128 128),Z249⟩,⟨(R u96 Z1217 96),(R Z5144 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2062,(R Z6218 u46 46),Z2062,Z2062⟩,⟨(R u117 Z2836 117),(R Z7064 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4275 u42 42) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1496,(R Z5359 u90 90),Z1496,Z1496⟩,⟨Z2278,Z6506,Z2278,Z2278⟩,⟨(R u121 Z2977 121),Z7195,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4604,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1782,(R (R Z5669 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2504 u128 128),Z6773,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3372,(R (R Z7369 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z4868 u78 78),Z1090,Z1090⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z6940,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z3986 u78 78) u90 90),(R Z7772 u46 46),(R Z329 u79 79)⟩,⟨Z1302,(R Z5179 u86 86),Z1302,Z1302⟩,⟨Z2082,(R Z6278 u46 46),Z2082,Z2082⟩,⟨Z2891,Z7089,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),Z4397,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5393 u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2323,Z6594,Z2323,Z2323⟩,⟨Z3062,(R Z7254 u47 47),Z3062,Z3062⟩⟩,⟨⟨Z859,Z4721,Z859,Z859⟩,⟨Z1817,(R (R Z5713 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2598,Z6797,Z2598,Z2598⟩,⟨Z3430,Z7412,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R Z7640 u47 47),(R u68 Z163 68)⟩,⟨Z1157,(R Z4892 u78 78),Z1157,Z1157⟩,⟨Z2010,Z6078,Z2010,Z2010⟩,⟨(R u117 Z2752 117),(R Z6997 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4033 u78 78),(R (R Z7812 u46 46) u47 47),(R u68 Z365 68)⟩,⟨(R u91 Z1387 91),Z5251,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2216,(R Z6338 u47 47),Z2216,Z2216⟩,⟨(R u57 Z2918 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4513 u42 42) u106 106),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 Z1643 96),Z5525,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6686 u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7297,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4774 u42 42) u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),(R (R Z5762 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z6839,Z2646,Z2646⟩,⟨Z3531,(R (R Z7452 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7501,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4822 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1919,Z5793,Z1919,Z1919⟩,⟨Z2683,(R (R Z6883 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5086 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2046,Z6162,Z2046,Z2046⟩,⟨(R u53 Z2807 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4182 u86 86),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨Z2247,(R (R Z6446 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u121 Z2943 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,(R (R Z4571 u42 42) u106 106),Z666,Z666⟩,⟨Z1724,Z5584,Z1724,Z1724⟩,⟨Z2482,Z6738,Z2482,Z2482⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7350 u47 47),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R Z7528 u47 47),Z35⟩,⟨(R u53 Z1032 53),(R Z4854 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨Z2714,(R (R Z6916 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3877,(R Z7738 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),(R (R (R Z5150 u42 42) u86 86) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2067,(R (R Z6232 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2857 u127 127),Z7071,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4289 u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1500,(R Z5371 u90 90),Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z6526,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),(R Z7199 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨Z1793,Z5687,Z1793,Z1793⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6777,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z4873 u78 78),Z1099,Z1099⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R u117 Z2739 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,(R Z4004 u78 78),(R (R Z7786 u64 64) u128 128),Z334⟩,⟨Z1313,(R Z5190 u86 86),Z1313,Z1313⟩,⟨(R u57 Z2100 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2898,(R (R Z7094 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5403 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2334,(R Z6638 u46 46),Z2334,Z2334⟩,⟨(R Z3075 u64 64),(R Z7262 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z875,(R (R (R Z4752 u78 78) u86 86) u90 90),Z875,Z875⟩,⟨(R u4 Z1827 4),Z5729,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R (R Z6805 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3465,Z7425,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,Z7650,(R u68 Z167 68)⟩,⟨Z1162,(R Z4898 u78 78),Z1162,Z1162⟩,⟨Z2014,(R Z6090 u47 47),Z2014,Z2014⟩,⟨(R u53 Z2756 53),(R Z7005 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4040 u78 78),(R Z7823 u46 46),(R u68 Z372 68)⟩,⟨(R u91 Z1391 91),(R (R Z5269 u42 42) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,Z6350,Z2222,Z2222⟩,⟨(R u57 Z2926 57),(R Z7133 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,Z4529,Z644,Z644⟩,⟨(R u96 Z1653 96),Z5538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6702 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7302,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4782 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1863 68),(R (R Z5766 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,Z6846,Z2659,Z2659⟩,⟨Z3540,Z7459,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7508 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨Z2697,(R Z6897 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R (R Z7696 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1195,(R Z5111 u86 86),Z1195,Z1195⟩,⟨Z2053,Z6174,Z2053,Z2053⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7042,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z452,Z4243,Z452,Z452⟩,⟨(R Z1471 u61 61),(R Z5333 u90 90),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2264 u42 42),Z6474,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2947 57),(R Z7184 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4575 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1744,Z5660,Z1744,Z1744⟩,⟨Z2489,(R Z6744 u46 46),Z2489,Z2489⟩,⟨Z3337,(R Z7358 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R Z7536 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z5958,Z1964,Z1964⟩,⟨Z2718,Z6924,Z2718,Z2718⟩⟩,⟨⟨Z281,Z3881,(R Z7750 u46 46),Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5154 u42 42) u86 86) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2072,Z6246,Z2072,Z2072⟩,⟨Z2869,(R Z7078 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R Z541 u79 79),(R Z4298 u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1508,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1508,Z1508⟩,⟨(R Z2294 u106 106),(R Z6554 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4678,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1802,Z5696,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6782,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R Z7392 u46 46) u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R Z7585 u47 47),(R u4 Z154 4)⟩,⟨Z1134,(R Z4880 u78 78),Z1134,Z1134⟩,⟨Z1996,(R (R Z6026 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u117 Z2743 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4011 u42 42) u78 78) u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u91 Z1375 91),(R Z5206 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2907 u128 128),Z7113,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4474 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5409 u90 90),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2345,Z6654,Z2345,Z2345⟩,⟨Z3094,(R (R Z7271 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z894,(R (R Z4759 u78 78) u86 86),Z894,Z894⟩,⟨(R u4 Z1834 4),(R (R Z5753 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z6825 u46 46),Z2609,Z2609⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R (R Z7659 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1166,(R (R (R Z5063 u42 42) u86 86) u106 106),Z1166,Z1166⟩,⟨Z2023,Z6106,Z2023,Z2023⟩,⟨(R u53 Z2760 53),Z7009,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4128 u86 86) u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1409,(R (R Z5274 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2228,Z6366,Z2228,Z2228⟩,⟨(R u121 Z2930 121),Z7140,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4555 u42 42) u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5545 u42 42) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2438,Z6716,Z2438,Z2438⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7306 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4791 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),(R (R Z5771 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,(R Z6852 u46 46),Z2665,Z2665⟩,⟨Z3550,(R (R Z7467 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R (R Z7478 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z970,(R (R Z4796 u78 78) u90 90),Z970,Z970⟩,⟨(R u117 Z1905 117),(R (R Z5779 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2671,(R Z6870 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),Z3801,(R Z7674 u46 46),(R u1 Z176 1)⟩,⟨Z1175,(R (R Z5074 u86 86) u90 90),Z1175,Z1175⟩,⟨Z2028,Z6130,Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z7020,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4149 u42 42) u86 86) u106 106),(R (R Z7837 u46 46) u47 47),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),Z5289,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,(R (R Z6398 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z2935 121),(R Z7154 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,(R (R Z4561 u42 42) u106 106),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5556,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6726,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨(R Z3206 u128 128),Z7323,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7516,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4844 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),Z5838,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2703,Z6908,Z2703,Z2703⟩⟩,⟨⟨Z243,Z3861,(R Z7720 u47 47),Z243⟩,⟨(R u96 Z1213 96),(R Z5134 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,Z6206,Z2059,Z2059⟩,⟨(R u53 Z2822 53),Z7058,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4268 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1481,(R Z5354 u90 90),Z1481,Z1481⟩,⟨Z2274,(R (R Z6492 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4581 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1763 u106 106),(R (R Z5666 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2501 u128 128),Z6764,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3355,(R Z7366 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R Z7549 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R (R (R Z4864 u42 42) u78 78) u106 106),Z1079,Z1079⟩,⟨Z1969,Z5978,Z1969,Z1969⟩,⟨(R u53 Z2728 53),Z6934,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z317,Z3886,(R (R (R Z7765 u46 46) u64 64) u128 128),Z317⟩,⟨Z1290,(R Z5168 u86 86),Z1290,Z1290⟩,⟨Z2079,Z6269,Z2079,Z2079⟩,⟨(R Z2883 u64 64),Z7085,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4381 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,(R Z5382 u90 90),Z1519,Z1519⟩,⟨(R (R Z2320 u46 46) u61 61),Z6574,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7245 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4686,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5709 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2583,(R Z6790 u47 47),Z2583,Z2583⟩,⟨Z3422,Z7406,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R Z7630 u47 47),(R u68 Z160 68)⟩,⟨Z1153,(R Z4889 u78 78),Z1153,Z1153⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨(R u117 Z2749 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4028 u78 78),Z7806,(R u4 Z352 4)⟩,⟨(R u91 Z1384 91),Z5233,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6326,Z2198,Z2198⟩,⟨(R u57 Z2914 57),Z7123,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4496,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1637 96),Z5521,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2382,(R Z6674 u46 46),Z2382,Z2382⟩,⟨Z3102,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z4765 u78 78) u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1851 68),(R (R Z5758 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z6835 u46 46),Z2635,Z2635⟩,⟨Z3506,(R Z7449 u46 46),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R (R Z5784 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,(R (R Z6878 u46 46) u47 47),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R (R Z7681 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5081 u86 86) u90 90),Z1179,Z1179⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u117 Z2787 117),(R Z7028 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4166 u86 86),(R (R Z7843 u46 46) u47 47),(R u65 Z424 65)⟩,⟨(R u91 Z1429 91),Z5303,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,⟨(R u121 Z2939 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,(R (R Z4566 u42 42) u106 106),Z660,Z660⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6734,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7343,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7525,(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4851 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨Z2709,(R Z6913 u46 46),Z2709,Z2709⟩⟩,⟨⟨Z250,Z3874,(R (R (R Z7731 u47 47) u64 64) u128 128),Z250⟩,⟨Z1218,(R Z5146 u86 86),Z1218,Z1218⟩,⟨Z2064,(R Z6222 u47 47),Z2064,Z2064⟩,⟨(R u117 Z2844 117),(R Z7065 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R (R Z4276 u42 42) u90 90) u106 106),Z493,Z493⟩,⟨Z1497,(R Z5361 u90 90),Z1497,Z1497⟩,⟨Z2285,Z6510,Z2285,Z2285⟩,⟨(R (R Z2998 u90 90) u106 106),Z7196,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z722 15),Z4605,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1787,(R (R Z5670 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2505 u128 128),Z6774,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3373,(R (R Z7376 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R (R Z7561 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1092,(R Z4869 u78 78),Z1092,Z1092⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6942 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z330,(R (R Z3988 u78 78) u90 90),(R Z7778 u46 46),Z330⟩,⟨Z1305,(R Z5184 u86 86),Z1305,Z1305⟩,⟨Z2083,(R Z6282 u47 47),Z2083,Z2083⟩,⟨Z2892,Z7090,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z563 4),Z4398,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,(R Z5395 u90 90),Z1553,Z1553⟩,⟨Z2325,(R (R Z6626 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3072,(R (R Z7256 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z864,Z4722,Z864,Z864⟩,⟨Z1818,(R (R Z5714 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2599,Z6801,Z2599,Z2599⟩,⟨Z3451,Z7416,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R (R Z7642 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1158,(R Z4894 u78 78),Z1158,Z1158⟩,⟨Z2011,Z6082,Z2011,Z2011⟩,⟨Z2753,(R Z6998 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R Z4034 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u91 Z1388 91),Z5256,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2219,Z6342,Z2219,Z2219⟩,⟨(R u57 Z2920 57),Z7128,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4515 u42 42) u106 106),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1644 96),Z5528,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6690 u46 46) u47 47),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7298,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z940,(R Z4777 u78 78),Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5763 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z6843,Z2647,Z2647⟩,⟨Z3533,Z7455,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7502,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4823 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨Z2690,Z6888,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),Z3829,(R (R Z7687 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1186,(R Z5103 u86 86),Z1186,Z1186⟩,⟨Z2047,(R (R Z6166 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4190 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1450,(R Z5328 u90 90),Z1450,Z1450⟩,⟨Z2248,Z6450,Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z7173,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,(R (R Z4572 u42 42) u106 106),Z669,Z669⟩,⟨(R Z1734 u42 42),(R (R Z5653 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2484,Z6740,Z2484,Z2484⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7352 u64 64) u128 128),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4855 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z5866,Z1961,Z1961⟩,⟨Z2715,Z6917,Z2715,Z2715⟩⟩,⟨⟨(R Z277 u86 86),Z3878,Z7739,(R Z277 u86 86)⟩,⟨Z1235,(R (R (R Z5151 u42 42) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2068,Z6234,Z2068,Z2068⟩,⟨Z2859,Z7072,Z2859,Z2859⟩⟩,⟨⟨Z523,(R Z4290 u90 90),Z523,Z523⟩,⟨Z1505,(R (R (R Z5373 u42 42) u90 90) u106 106),Z1505,Z1505⟩,⟨(R Z2291 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),Z7200,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z762 15),Z4616,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5693,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R Z7384 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3732,(R (R Z7566 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1100,(R Z4874 u78 78),Z1100,Z1100⟩,⟨Z1977,(R Z6014 u46 46),Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z6950,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4008 u78 78),(R Z7788 u47 47),(R u4 Z335 4)⟩,⟨(R u91 Z1370 91),(R Z5194 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2102 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,Z7098,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),Z4416,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5404 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2336,(R Z6642 u47 47),Z2336,Z2336⟩,⟨Z3086,Z7263,Z3086,Z3086⟩⟩,⟨⟨Z879,(R (R Z4756 u78 78) u86 86),Z879,Z879⟩,⟨(R u4 Z1828 4),Z5732,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2604,Z6809,Z2604,Z2604⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R (R Z7651 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1163,(R Z4899 u78 78),Z1163,Z1163⟩,⟨Z2018,Z6094,Z2018,Z2018⟩,⟨(R u53 Z2757 53),(R Z7006 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4044 u78 78),(R Z7824 u47 47),(R u68 Z373 68)⟩,⟨(R u91 Z1392 91),(R (R Z5270 u42 42) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2223,Z6354,Z2223,Z2223⟩,⟨(R u57 Z2927 57),(R Z7134 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,Z4532,Z645,Z645⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5542 u42 42) u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2428,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2428,Z2428⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7303 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4787 u78 78) u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),(R (R Z5768 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,(R (R Z6847 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3546,(R (R Z7460 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7509 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4840 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),Z5824,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2698,(R (R Z6900 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z219 65),Z3854,Z7699,(R u65 Z219 65)⟩,⟨Z1198,(R Z5112 u86 86),Z1198,Z1198⟩,⟨Z2055,Z6178,Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z7048,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,(R Z4257 u90 90),Z461,Z461⟩,⟨(R Z1472 u61 61),(R Z5334 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2266 u42 42),(R Z6478 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7185 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4576 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨Z2491,(R Z6745 u47 47),Z2491,Z2491⟩,⟨Z3341,(R Z7359 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7537,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z6927,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3882,(R (R Z7753 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2073,Z6250,Z2073,Z2073⟩,⟨Z2871,(R Z7079 u47 47),Z2871,Z2871⟩⟩,⟨⟨Z546,(R Z4306 u90 90),Z546,Z546⟩,⟨Z1509,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1509,Z1509⟩,⟨Z2295,Z6562,Z2295,Z2295⟩,⟨(R u121 Z3027 121),Z7216,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4679,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1803,Z5699,Z1803,Z1803⟩,⟨Z2560,Z6783,Z2560,Z2560⟩,⟨Z3415,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R (R Z7587 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1135,(R Z4883 u78 78),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z6030,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2744 117),Z6964,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4012 u42 42) u78 78) u106 106),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u91 Z1377 91),(R (R Z5225 u42 42) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R (R Z7117 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4475 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),(R Z5410 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2346,(R Z6658 u46 46),Z2346,Z2346⟩,⟨Z3098,(R Z7279 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4760 u78 78) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1836 4),(R (R Z5754 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R Z6826 u47 47),Z2611,Z2611⟩,⟨Z3489,(R Z7440 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R Z7663 u46 46),(R u68 Z172 68)⟩,⟨Z1167,(R Z5065 u86 86),Z1167,Z1167⟩,⟨Z2024,Z6110,Z2024,Z2024⟩,⟨(R u53 Z2761 53),(R Z7012 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z384,(R Z4133 u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),Z384⟩,⟨Z1410,(R (R Z5275 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R u121 Z2931 121),(R Z7141 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4556 u42 42) u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5546 u42 42) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2449 u79 79),Z6718,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3201,Z7310,Z3201,Z3201⟩⟩,⟨⟨Z956,(R (R Z4792 u78 78) u90 90),Z956,Z956⟩,⟨(R u53 Z1885 53),(R (R Z5772 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,(R Z6853 u47 47),Z2666,Z2666⟩,⟨Z3563,(R Z7470 u46 46),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34558 ok34558)
