import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s28616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 1153040263674527792) (lf 90117)) (node (lf 10805829777) (lf 7600842271570151194654) (lf 10805829777) (lf 10805829777)) (node (lf 46734412161093) (lf 9298122895628379537484) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 990874390789013516) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 12550774955) (lf 9371981904228622581790) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 1144040757645852762) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17248936113) (lf 6789122473134578204686) (lf 17248936113) (lf 17248936113))) (node (node (lf 1204243) (lf 1089590) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 927837186790375470) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 1022413882503069718) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 7674539171474529533974) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 6040240156) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 954875276826345526) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114521807) (lf 124807187660848) (lf 17114521807) (lf 17114521807)) (node (lf 3326223) (lf 990883188224344096) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3293521) (lf 120959433932868) (lf 1335435)) (node (lf 125906229502117) (lf 918821190502891550) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 963883575995449422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 990879888347234316) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 98964972404764) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 1135001672419295276) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1022407284762116108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153051262549885104) (lf 120958896685070) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1220629) (lf 1089626) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 125356003328046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134705007206597) (lf 138001327013914) (lf 134705007206597) (lf 134705007206597)) (node (lf 208915598884972) (lf 7010591492808599076886) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 102265185853578) (lf 1135019264605519900) (lf 102265185853578) (lf 102265185853578)) (node (lf 1564735) (lf 117653784674358) (lf 1564735) (lf 1564735)) (node (lf 17248788697) (lf 124809335210040) (lf 17248788697) (lf 17248788697)) (node (lf 3408159) (lf 1153025968949411872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3440987) (lf 1044956073788506192) (lf 188423)) (node (lf 1035923583082487942) (lf 9371783745845017919518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 9372081009808703979598) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 140750105968652) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723245044590043142) (lf 94566925910060) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709974640019669132) (lf 954857685043019820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714383) (lf 1022401787338113038) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 846764700808249364) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 86865042718748) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 112162266251316) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 138001327063072) (lf 14564384919) (lf 14564384919)) (node (lf 17249067255) (lf 846764701210902554) (lf 17249067255) (lf 17249067255))) (node (node (lf 34636831121431) (lf 1026938369496236060) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 9371864826031473524794) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930430971941) (lf 140752723673156) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375405) (lf 846773497975144484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3309929) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 116558836432926) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1135024762163773526) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 1022407285298987028) (lf 14027432081) (lf 14027432081)) (node (lf 7852564565) (lf 990896381558767636) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 11543085084) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 9371909858729212428340) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547387064394) (lf 1022435873675477028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3449251) (lf 936852086921494554) (lf 3449251) (lf 3449251))) (node (node (lf 10805829775) (lf 1144052852273938460) (lf 10805829775) (lf 10805829775)) (node (lf 1441185969377509408) (lf 9371972912422530613306) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 140753059471464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 1153025969352065062) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 140750106329144) (lf 548871)) (node (lf 11208532131) (lf 8486285987109820284958) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1144026463994593356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 846761401736445964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 7895990184446622285868) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 9371981942711529554020) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919761) (lf 7674566188674247294990) (lf 17248919761) (lf 17248919761))) (node (node (lf 5570224147) (lf 12483338298) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 954858784554647598) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1022425977131155478) (lf 64327403610133) (lf 64327403610133)) (node (lf 139654554501334) (lf 6789122477532624715798) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 32437673631771) (lf 918836583665713180) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 1135019264605519926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652339712158) (lf 124809335144496) (lf 139652339712158) (lf 139652339712158)) (node (lf 3162391) (lf 1153018272367902752) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3473749) (lf 120960776110168) (lf 1597603)) (node (lf 8412526040113556504708) (lf 86867458834462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 9371909873022863589454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 990882087370522636) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017453136398098436) (lf 125353251864604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 124807187365900) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 990910674807488526) (lf 958515) (lf 958515))) (node (node (lf 46732801187861) (lf 1144039658604183652) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 139649654702126) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 1022431474957811738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127525053) (lf 120958896750614) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888236557) (lf 113255738097692) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341883) (lf 125351037190198) (lf 8523341883) (lf 8523341883)) (node (lf 17248755921) (lf 140752723574840) (lf 17248755921) (lf 17248755921)) (node (lf 3178785) (lf 990900780410650656) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 918821191442595870) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 9298122900026426048596) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 1153029266142167052) (lf 2072813) (lf 2072813))) (node (node (lf 113811198828687) (lf 1026915281966759980) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 1022413881966198798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 1153009475469443092) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 954849988058529820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 927840485325258804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 1022431475360464928) (lf 14430134423) (lf 14430134423)) (node (lf 17114783935) (lf 7969714100451206758426) (lf 17114783935) (lf 17114783935))) (node (node (lf 34636696870927) (lf 1144031961552699420) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 113262180548666) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 1044959921408114758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7231952429390097743908) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3539307) (lf 1646725) (lf 1646725)) (node (lf 12416589993) (lf 8486466131094915432478) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 9371972927815693402198) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 7231799294908138962958) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 98964972716084) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 9371756733043346669614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1022421578950361108) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1153030366190682132) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893717) (lf 98959670804508) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 125356405981236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 1022413883576811558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 990896381961420826) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 7527046288075924013086) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 7674485122781442850828) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 990893084902883376) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1153029269094957112) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 810734797969588254) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 139651667968076) (lf 125907840344261) (lf 125907840344261)) (node (lf 892971) (lf 1153006176397639692) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 810742494550982700) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 139653412798566) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886961) (lf 1153012773601722382) (lf 17248886961) (lf 17248886961))) (node (node (lf 12013707411) (lf 963886877416013908) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8412679163596036030510) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1044959918186889238) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 7674566193072293806102) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707979) (lf 102260621656092) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021045) (lf 113255738097718) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810593) (lf 140752723509296) (lf 1810593) (lf 1810593)) (node (lf 3293463) (lf 1153022670414479392) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3473751) (lf 140752253861950) (lf 303109)) (node (lf 56628540203047) (lf 1144001175226859550) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1144027563506221134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 990888684440387596) (lf 1859755) (lf 1859755))) (node (node (lf 918828891447050372) (lf 229383) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 8412634126500250615852) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1022431474018287628) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 990874391325884436) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 1144040758115811430) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 12080037940) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 1044959918455324698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 1153025968278323222) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1279039888305635340) (lf 963886874261880860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228243487) (lf 15301640246) (lf 4228243487) (lf 4228243487)) (node (lf 1153042465383121056) (lf 15235514556) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3326241) (lf 1153035864554209312) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 7896134291938117009438) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1144030862041104468) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 1153035863212032012) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 1144008872278605868) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 11543461932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 1022425976594284558) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1859795) (lf 1153012774004375572) (lf 1859795) (lf 1859795))) (node (node (lf 711652314142883974) (lf 10603446300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 9371873829932193398836) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1044959918857977888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067261) (lf 7010510430214329516058) (lf 17249067261) (lf 17249067261))) (node (node (lf 10551816850933027094542) (lf 138546787336220) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139650796044446) (lf 9371900854828492554298) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108474179749) (lf 1044959922079203408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 140752253648932) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384601) (lf 3391859) (lf 1384601) (lf 1384601)) (node (lf 3154485291) (lf 1026907583170691102) (lf 3154485291) (lf 3154485291)) (node (lf 927853687049044106) (lf 139652339056726) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718439) (lf 5903651735997144842254) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 12080021511) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 1135002771930923054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 124809334915092) (lf 6107586579) (lf 6107586579)) (node (lf 16443416757) (lf 140752253517844) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893333) (lf 98962086723612) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 138550545711156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717709) (lf 1022424878693253158) (lf 139103053717709) (lf 139103053717709)) (node (lf 3293449) (lf 990906277566218266) (lf 3293449) (lf 3293449))) (node (node (lf 10671546511) (lf 774706003366477854) (lf 10671546511) (lf 10671546511)) (node (lf 13624713411) (lf 9371873843126332932172) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 6789068428839538032652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 140750106263600) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1044956072177893432) (lf 1597573)) (node (lf 99517413499043) (lf 810734800385507358) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 8412670173988967317582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811083) (lf 846764700271378444) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 9371756731943835041836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 1022398488668962828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362330144944) (lf 7010591488410552565774) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14161207443) (lf 117653784674309) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1035923578652672046) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 1022408385213284378) (lf 121510599237829) (lf 121510599237829)) (node (lf 2072701) (lf 990882088041611286) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 963882476215304220) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198964) (lf 963886874261880886) (lf 138551150198964) (lf 138551150198964)) (node (lf 2105553) (lf 1022421581366280248) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 120958896832544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1351813) (lf 3277145) (lf 990906280519008326) (lf 1351813)) (node (lf 127004935774371) (lf 837756398149779486) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 126457662455886) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1153022669072302092) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 10604290078) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 113261241024556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448463) (lf 1044959917515800588) (lf 14027448463) (lf 14027448463)) (node (lf 111830139851395718072385586) (lf 990876590349172756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 16912449543) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9371783757939645825076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 1022413883174158368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 990910675344359446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022454295) (lf 14227767324) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 17046683702) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 124809335259198) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 140752253616160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 9298086841542593069086) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 139652204838996) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 1153049057351761932) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155303) (lf 9371972904725949218860) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 140752723230734) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157))) (node (node (lf 963857191810515078) (lf 94561624227868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11511025036863824265240) (lf 9371900851529957670964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549287205720621080) (lf 124807187562532) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3195139) (lf 990893083426488346) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 15435874332) (lf 10805829787) (lf 10805829787)) (node (lf 4228325425) (lf 12482986042) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 140752723837016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 7231952430489609371686) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 3959775267) (lf 8486529181489698734110) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1135032458745249882) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 7231817309306648477710) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 1144013269854748679) (lf 11879587985) (lf 11879587985)) (node (lf 3288719401) (lf 9297996778346138517550) (lf 3288719401) (lf 3288719401)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 6789095455934860443670) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 112155286749212) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 954865381221548086) (lf 103916399648939) (lf 103916399648939)) (node (lf 1761439) (lf 124809335062566) (lf 1761439) (lf 1761439)) (node (lf 3260685) (lf 140752253567002) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 9371720695450234617886) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9371900864724097204300) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1153002877862707212) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 1153030368069730352) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 140752253747248) (lf 155653)) (node (lf 88521290481808) (lf 7822203200455068467230) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505183301) (lf 9371909871923351961676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257833) (lf 1153003977374351372) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 16912449626) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040730801) (lf 846764700405596174) (lf 16040730801) (lf 16040730801))) (node (node (lf 1543675923) (lf 139647037456438) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 113261375242286) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1022418280549646358) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 990876590483390486) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 442396) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 963882476215304246) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430101663) (lf 1022421580829409328) (lf 14430101663) (lf 14430101663)) (node (lf 3195157) (lf 1153012774809681952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3342673) (lf 140750643232836) (lf 1597579)) (node (lf 6641602578041397330052) (lf 927828389891850270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 8412679181188222074958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1153009474932572172) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1144008871808253996) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 1022408384273760268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 140750105985038) (lf 974965) (lf 974965))) (node (node (lf 29139004465171) (lf 1035953267547095140) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716797751741415444) (lf 9371972905825460846638) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510330671253) (lf 1022421579353014298) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756268) (lf 990893083158052886) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102264984453258) (lf 1144026463994478620) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341815) (lf 14362001462) (lf 4228341815) (lf 4228341815)) (node (lf 17248788689) (lf 138003474743352) (lf 17248788689) (lf 17248788689)) (node (lf 3440927) (lf 990899680899006496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 319495) (lf 3473755) (lf 140752254009424) (lf 319495)) (node (lf 1035923583015338118) (lf 7600977379558972555294) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 963886874530332756) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 990896381021896716) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 837764097616855084) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1022405085873045518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 7010483405318030360596) (lf 2007219) (lf 2007219))) (node (node (lf 47832447049751) (lf 837756396002066460) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 9371864822732938641460) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1022421579755667488) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953151) (lf 7010483408616565243930) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636831121423) (lf 1035945568885194780) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216672799) (lf 7822347331036307374138) (lf 69823216672799) (lf 69823216672799)) (node (lf 64328477483045) (lf 1022431477910601798) (lf 64328477483045) (lf 64328477483045)) (node (lf 3391789) (lf 7010555471708161441828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187973) (lf 3359083) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 9298113863140357341214) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 8486529212276024311894) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 6789077437138304417806) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 5435957261) (lf 5435957261)) (node (lf 105015105904783) (lf 7600869301964008489006) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712329) (lf 1022408384810631188) (lf 1712329) (lf 1712329)) (node (lf 7852564533) (lf 1153025968144105492) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1144008871808172060) (lf 5972893719) (lf 5972893719)) (node (lf 12416516248) (lf 1035926877187555380) (lf 12416516248) (lf 12416516248)) (node (lf 1558312547387064346) (lf 124809335046180) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3514795) (lf 120958896783386) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 6641602572536254922782) (lf 12819112095) (lf 12819112095)) (node (lf 175926021652528) (lf 126456320278586) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 5534662810227242549260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 846777896827027504) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 990896383974686776) (lf 155659)) (node (lf 12013854883) (lf 95668115193886) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 7010456379322219577356) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 95669054717996) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 138553766936676) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248919729) (lf 990879888481452046) (lf 17248919729) (lf 17248919729))) (node (node (lf 5570256915) (lf 13691297868) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 116559910174766) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1022431474689376278) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1024123) (lf 846764700942467094) (lf 1024123) (lf 1024123))) (node (node (lf 50029859676187) (lf 927843783054671900) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224218816401005428890) (lf 1144026463994478646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810649) (lf 138003474677808) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 846777895753285664) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 140751985410136) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 1026907583170396190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1026933971449757774) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 7010510422517748121612) (lf 1958091) (lf 1958091))) (node (node (lf 774698310208405636) (lf 125353386082332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 138001326899212) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007735) (lf 140752253468686) (lf 1007735) (lf 1007735))) (node (node (lf 83417800140907063963435012) (lf 1144039658134208519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 9372080992216517935150) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 1022435873004388378) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345131228) (lf 140750106050582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 13825064988) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 737334) (lf 4228309039) (lf 4228309039)) (node (lf 14564335777) (lf 124807321976894) (lf 14564335777) (lf 14564335777)) (node (lf 3211553) (lf 1153030366995988512) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 112160789856286) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 9371909876321398472788) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 990900779068473356) (lf 1941709) (lf 1941709))) (node (node (lf 6420178585566483398790) (lf 1035922481221517356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 9298122878036193493036) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 1022418280012775438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 846766899831537684) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279848181766) (lf 963857187447488540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 8486430114392524308532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 1022435873407041568) (lf 16577650887) (lf 16577650887)) (node (lf 17114718399) (lf 990879889286758426) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696838159) (lf 125351037190172) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866527) (lf 9298086856935755857978) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 140752723689542) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 990893084097576996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253521) (lf 3285391) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 117658348077086) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 126458199326806) (lf 13758980235) (lf 13758980235)) (node (lf 2089199) (lf 7674521152677973508110) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 963865983540707374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1022425976996937748) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 990906277163565076) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 918833285130780700) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 9371972909123995729972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 1022418281623388198) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1153025968546758682) (lf 3211529) (lf 3211529))) (node (node (lf 10671579279) (lf 7600833264370896437278) (lf 10671579279) (lf 10671579279)) (node (lf 5033746499) (lf 7896134317226884448332) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 990869992742436876) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391803) (lf 1153022671488221232) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 990900782021263416) (lf 1138821)) (node (lf 55528894341157) (lf 6862999530218191224862) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 9372081008709192351820) (lf 125908377247941) (lf 125908377247941)) (node (lf 909411) (lf 6125039685380314759180) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 11068262641749675245580) (lf 7896017206044386557996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 9372081023002843512934) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638077617) (lf 990888684574605326) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161191059) (lf 116557158760532) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 140752723296278) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 7969714098252183502870) (lf 2072827) (lf 2072827))) (node (node (lf 85231410240267290920763402) (lf 12482723868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021037) (lf 13825065014) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777873) (lf 140749300523056) (lf 1777873) (lf 1777873)) (node (lf 3326231) (lf 855787294031331360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3490135) (lf 990906280384790596) (lf 565253)) (node (lf 88858040197222780681601030) (lf 7527109338470707314718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 125358150811726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 1153018271025725452) (lf 2056363) (lf 2056363))) (node (node (lf 918828891648401540) (lf 1105948) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 112161729380396) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022435872064864268) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 6789095454835348815892) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 1144040758250029158) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 1135006070465806388) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 140752723329050) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 990900779739562006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1279038238836817932) (lf 116554273030172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341871) (lf 1135032458745249846) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 16846127292) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 990910676015448096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3506533) (lf 335889) (lf 335889)) (node (lf 7046766629) (lf 927828390697353246) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 125358553464916) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 990910674673270796) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574514024582) (lf 1144008872412823596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 1135001672419590188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448525) (lf 1022431474152505358) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 990888684977258516) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1134993975837704220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 7896161325630509187124) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 140752723378208) (lf 1777753) (lf 1777753)) (node (lf 2105599) (lf 990883187821690906) (lf 2105599) (lf 2105599))) (node (node (lf 88521357615255) (lf 139646433181724) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 117660227125306) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307497435301) (lf 140752723771472) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 990888686185218086) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 3020251171) (lf 10603937822) (lf 3020251171) (lf 3020251171)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6789095451536813932558) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1144009971319881774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 138003474448404) (lf 14430150867) (lf 14430150867)) (node (lf 1135041811574325428) (lf 1153049057888632852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805780631) (lf 1026919677798285340) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 139650057355316) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553297895628) (lf 1022425978204897318) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 1153035864151556122) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 8486276979910565527582) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7896161338824648720460) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 846758103201513484) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 990896383437815856) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 140752253812792) (lf 1138823)) (node (lf 125905692565667) (lf 98966650126366) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 116562057658446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811051) (lf 7010483400919983849484) (lf 811051) (lf 811051))) (node (node (lf 42333143932939) (lf 3506559) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532859376786243596) (lf 954857684640120876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306960629901) (lf 1022399588180606988) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986469257216176) (lf 990893082621181966) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12013756563) (lf 14362001413) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 11677679662) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1022413882771505178) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065756268) (lf 990888685111476246) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 112156226453532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198956) (lf 116554273030198) (lf 138551150198956) (lf 138551150198956)) (node (lf 1712289) (lf 1022425979412856888) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 140750106132512) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3342681) (lf 990910678565584966) (lf 1613957)) (node (lf 783718705347707014) (lf 8412553054010376405022) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 9298194954321929224270) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 855787292689154060) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 10604306462) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 9298086849239174463532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 140752723214348) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1153006176934510612) (lf 2023669) (lf 2023669))) (node (node (lf 954846693886673028) (lf 17046741118) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384979) (lf 792721503602212896) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884832141374) (lf 1153040261929697302) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022454287) (lf 1135023662652096540) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 1144052852273938486) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 138003474792510) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 1153049058693939232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 9371873817837565493278) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 9372081013107238862932) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 990873291411587086) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 95666437832750) (lf 3288473615) (lf 3288473615)) (node (lf 97318524477583) (lf 9371981911925203976236) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1022399588717477908) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 855787293226024980) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 954857684640038940) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 963869282344288308) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 1022421580024102948) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 1153022670011826202) (lf 3219847) (lf 3219847))) (node (node (lf 88521357582479) (lf 1144040757645852700) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228325409) (lf 1135009369000984634) (lf 4228325409) (lf 4228325409)) (node (lf 9003074083391570215076) (lf 127558584336488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 3959775243) (lf 125354929586206) (lf 3959775243) (lf 3959775243)) (node (lf 59928820162573) (lf 1144039658134208602) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 7674539167076483022862) (lf 17248936169) (lf 17248936169))) (node (node (lf 14027071633) (lf 102263507337270) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 9371783754641110941742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 846761402407534614) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 113254932594716) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 12482723894) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089167) (lf 1044959919260631078) (lf 2089167) (lf 2089167)) (node (lf 3162383) (lf 1153049058291286042) (lf 3162383) (lf 3162383))) (node (node (lf 18144022470673) (lf 6641611579735509680158) (lf 18144022470673) (lf 18144022470673)) (node (lf 8338874188302428700867) (lf 963882476483821644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621353597059530792) (lf 5903633720499123699724) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3522881) (lf 990906279042613296) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 855787295641944120) (lf 548869)) (node (lf 2617548835) (lf 7895990176750040891422) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 13690945612) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 5903651734897633214476) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 139648580960286) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 17046683738) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919785) (lf 7010483402019495477262) (lf 17248919785) (lf 17248919785))) (node (node (lf 1812111379) (lf 954865384510095418) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 9298086850338686091310) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327403610181) (lf 124807187447830) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783959) (lf 1153006177068728342) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161576596) (lf 138546787041308) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 112156226453558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114521759) (lf 1022431476434206768) (lf 17114521759) (lf 17114521759)) (node (lf 3227925) (lf 846773497706709024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3375445) (lf 120960239239248) (lf 1335443)) (node (lf 8412490009117514285188) (lf 954849988058726430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 846766899294666764) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 117656804573212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7822257251347178405932) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1022413881831981068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 990896381156114446) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 15301910628) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 126455514972206) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 1130507970409906202) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224653501) (lf 1153022669743390742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 837756402512576650) (lf 954876376337989660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341807) (lf 1135024762163740726) (lf 4228341807) (lf 4228341807)) (node (lf 14832771233) (lf 1044959920468590648) (lf 14832771233) (lf 14832771233)) (node (lf 3473695) (lf 7674737335355692335136) (lf 3473695) (lf 3473695)))) (node (node (node (lf 581639) (lf 3490139) (lf 140752254074968) (lf 581639)) (node (lf 1384489) (lf 7822338308443889827870) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 8412679184486756958292) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1153025967607234572) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 954857687928700972) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 9371900847131911159852) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1022407284896333838) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 918821190502694940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 7822347327737772490804) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1130507970812559392) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 7231844337501482516506) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 17044242358287) (lf 14362001436) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 7896134307331279798330) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 990888686051000356) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3391851) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 9371900839435329765406) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 125358687682646) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 846759202847375374) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 98964972421172) (lf 3288604689) (lf 3288604689)) (node (lf 105015105872015) (lf 810743596478529582) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712273) (lf 1022418280415428628) (lf 1712273) (lf 1712273)) (node (lf 7852433461) (lf 990899680093700116) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 95661135872028) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 12080332852) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547386998810) (lf 1044959919126413348) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3547567) (lf 140750106083354) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 774706000950558750) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021652512) (lf 138550948364346) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563297027211302) (lf 5682236762817187397644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 7010591507102250238000) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 1153025970560024632) (lf 548875)) (node (lf 1351717) (lf 9297942726354516951070) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 9371972922318135263308) (lf 125908377182403) (lf 125908377182403)) (node (lf 893027) (lf 7969687071156861091852) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 139653278580836) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906513073) (lf 1153009475066789902) (lf 15906513073) (lf 15906513073))) (node (node (lf 10134659219) (lf 13690830855) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9371900848231422787630) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1022435872735952918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040507) (lf 7010483406417541988374) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 954865381221548060) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 954876376337989686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810641) (lf 1044959919931719728) (lf 1810641) (lf 1810641)) (node (lf 3227927) (lf 7010591498306157215776) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3408215) (lf 17181671612) (lf 106501)) (node (lf 1368103) (lf 10603642910) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 13825163342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 990883186882166796) (lf 1958059) (lf 1958059))) (node (node (lf 918813498284261508) (lf 126452897726492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511117) (lf 7896125292435443646508) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551566) (lf 1022421578413490188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859493557) (lf 918833285130797108) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 124809334964250) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 7674701301061115166742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143888187405) (lf 1135020364117164060) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309023) (lf 138546787336246) (lf 4228309023) (lf 4228309023)) (node (lf 17248755873) (lf 124808529936464) (lf 17248755873) (lf 17248755873)) (node (lf 3244321) (lf 7969930276531855818784) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 9298077834343338311710) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1026937269984641108) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 1153030365653811212) (lf 1941677) (lf 1941677))) (node (node (lf 7600770206283894702214) (lf 11543814188) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 9371909854331165917228) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252525584) (lf 124807187382286) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056403) (lf 990882087907393556) (lf 2056403) (lf 2056403))) (node (node (lf 87421443301523) (lf 1026907583170199580) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 124809335013408) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099734106302) (lf 1153009475872096282) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551816850933027127318) (lf 126450683035676) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015844126878) (lf 954865381624414266) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 1022435876628267088) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440943) (lf 120958896865316) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 9298122870339612098590) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 9298194958719975735382) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 990874390923231246) (lf 1958095) (lf 1958095))) (node (node (lf 10805715087) (lf 12080021509) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 95663551856686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1022431474555158548) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 1153035863748902932) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972959257) (lf 927840484519739420) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 126455917625396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 124807187578918) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 990899680496353306) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 7822194193255813709854) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 113263388508236) (lf 5570617411) (lf 5570617411)) (node (lf 128108608413863) (lf 1152999579327774732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 855787295105073200) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 990906279579484216) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 7527082316872943042590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 7896161339924160348238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909387) (lf 6493974566855176880140) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (node (lf 11068532859376786292772) (lf 810742496966901804) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 139654889193596) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248690353) (lf 1153018271159943182) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403111059) (lf 14228168788) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9298122879135705120814) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 1022405086678351898) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089211) (lf 990879889018322966) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 1144016568389681180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100905971885) (lf 1135020364117164086) (lf 139100905971885) (lf 139100905971885)) (node (lf 2105561) (lf 140754334122032) (lf 2105561) (lf 2105561)) (node (lf 3162395) (lf 882808891795603488) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155205) (lf 3178841) (lf 990910678431367236) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 7600896314765679738910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 9298185947122674466894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 7231952416195958210572) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 139646432673799) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 7896134299634698403884) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448519) (lf 124809334849548) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 846761402273316884) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 16912449541) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 1144013269854765108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1022407286104293408) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 990906277297782806) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305586188) (lf 1026937269984591900) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341855) (lf 15435874358) (lf 8523341855) (lf 8523341855)) (node (lf 843875) (lf 127558584074344) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 1153040262600785952) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3539301) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 8486430102297896402974) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 9371972926716181774420) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 1153040261258608652) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 810743599364210734) (lf 1187857) (lf 1187857)) (node (lf 105015240155307) (lf 1144008871808548908) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448525) (lf 1022435872199081998) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 1153018271562596372) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 1144001175226662940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655849) (lf 954862083089530932) (lf 3825655849) (lf 3825655849)) (node (lf 12691760790363645214744) (lf 1022408385884373028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105597) (lf 990888685379911706) (lf 2105597) (lf 2105597))) (node (node (lf 88521357615247) (lf 15301640220) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 9298122885732774887482) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 124809335472216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 1153018272770555942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646761) (lf 3473779) (lf 1646761) (lf 1646761)) (node (lf 3959791659) (lf 1134993975838195742) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 1035953265466703962) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 846761401870663694) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 1144013269854748677) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7822257252446690033710) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1044959918052671508) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 12080021532) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 9372080995515052818484) (lf 105016045559979) (lf 105016045559979)) (node (lf 1761487) (lf 1022431475763118118) (lf 1761487) (lf 1761487)) (node (lf 3195149) (lf 990910675612794906) (lf 3195149) (lf 3195149))) (node (node (lf 12819095695) (lf 94568603549726) (lf 12819095695) (lf 12819095695)) (node (lf 13624729795) (lf 954875277229064268) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7010429357724455305228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 1153025970023153712) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 120959031279678) (lf 1204359)) (node (lf 125906229436579) (lf 9371756724247253647390) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 9298113889528636407886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 614443) (lf 7305631306099873546252) (lf 614443) (lf 614443))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 94564040228908) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1022401787203895308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362329948336) (lf 1153022669206519822) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161240211) (lf 14362386518) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 1135002771931217966) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311307415701) (lf 1022418280818081818) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 1153018271696814102) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86871821664394) (lf 1026932871938015260) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135011022429913260) (lf 14227767350) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2105505) (lf 1022431476971077688) (lf 2105505) (lf 2105505)) (node (lf 3490077) (lf 7674701306558673305632) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3359067) (lf 140752253927494) (lf 1105927)) (node (lf 8486285992611741450374) (lf 102265185058846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 138552290541646) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 936852085981970444) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370651179753903570950) (lf 1144001175697211422) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 9371873825534146887724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197967) (lf 1022398488803180558) (lf 13893197967) (lf 13893197967)) (node (lf 2056437) (lf 6051252713483388846100) (lf 2056437) (lf 2056437))) (node (node (lf 954862087049461892) (lf 774706000279355420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 7896125296833490157620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384967) (lf 1022418281220735008) (lf 14564384967) (lf 14564384967)) (node (lf 1720444884832075838) (lf 140752253534230) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636831121435) (lf 1144030862041055260) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 918836584605384762) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 6789149506826970382372) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3506535) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 7896161313535881281566) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1026938369496268886) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 1153002877996924942) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 1026916381478387758) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155279) (lf 138550008840236) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 1022401787740766228) (lf 14027432137) (lf 14027432137)) (node (lf 8389566549) (lf 120958896734228) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 963864884028997660) (lf 1677910037) (lf 1677910037)) (node (lf 12416614568) (lf 117659824472116) (lf 12416614568) (lf 12416614568)) (node (lf 14564384921) (lf 1022425978070679588) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 855787293628678170) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282391) (lf 16912449564) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228259873) (lf 1144016568389943354) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 17181728988) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 120958896881702) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 11745468587) (lf 9371972897029367824414) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 15435874394) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040927409) (lf 990876589946519566) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027202705) (lf 116557158711350) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 9371864819434403758126) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 1022407285433204758) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 116553870131228) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 1135009369000722486) (lf 103916399583387) (lf 103916399583387)) (node (lf 1695903) (lf 140752723427366) (lf 1695903) (lf 1695903)) (node (lf 3244303) (lf 990882088712699936) (lf 3244303) (lf 3244303))) (node (node (lf 2214846493) (lf 783713200205316126) (lf 2214846493) (lf 2214846493)) (node (lf 1613893) (lf 8486466156383682871372) (lf 1613893) (lf 1613893)) (node (lf 1621353596925313064) (lf 6124994649384040972300) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3547567) (lf 1153035865627951152) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 120958897029176) (lf 90119)) (node (lf 2885984291) (lf 783713202621235230) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1135019264605634636) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 6789095450437302304780) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 9372080983420424912926) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 1144052852273938522) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906709681) (lf 7231844330904412749838) (lf 15906709681) (lf 15906709681))) (node (node (lf 1812127763) (lf 1026922978548154426) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9371873826633658515502) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1022421579084578838) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 6125039690877872898070) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 139646432886812) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 13690830902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114456223) (lf 1022435874480783408) (lf 17114456223) (lf 17114456223)) (node (lf 3277077) (lf 990888685782564896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3424597) (lf 140751448539216) (lf 1597587)) (node (lf 8412526037914533249156) (lf 963857187447685150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 9298122896727891165262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 7231862344203410636812) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 8926216220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 837764094731173932) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 1022418279878557708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 1022425977399590938) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224522429) (lf 855787293360242710) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888236565) (lf 963883575726948380) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341791) (lf 1144031961552699446) (lf 4228341791) (lf 4228341791)) (node (lf 17248788641) (lf 140749837197368) (lf 17248788641) (lf 17248788641)) (node (lf 3522847) (lf 7969885240535582031904) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 7896125284738862252062) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 117661971955796) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 990899679556829196) (lf 1941733) (lf 1941733))) (node (node (lf 96217938911371) (lf 963864887183458348) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 963864884297777196) (lf 34637904994343) (lf 34637904994343)) (node (lf 1513254010252525640) (lf 1022408384407977998) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023635) (lf 990879888884105236) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 927828389891653660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 7896134304032744914996) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134471) (lf 1022425977802244128) (lf 14430134471) (lf 14430134471)) (node (lf 17249067199) (lf 7674566195271317061658) (lf 17249067199) (lf 17249067199))) (node (node (lf 34636696870935) (lf 1135024762163740700) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911243935) (lf 927843783860142138) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 124809335324742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 1153018272636338212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 15637749925) (lf 963857187716382750) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 9298185951520720978006) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 7010438366023221690382) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 954862085975212084) (lf 5436088337) (lf 5436088337)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 124807187431444) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 990900779605344276) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 11677319196) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1144013269855060020) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 140752723410980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 7674701303260138422298) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 6862963501421172195358) (lf 10671579287) (lf 10671579287)) (node (lf 175926021586976) (lf 139650460008506) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309881) (lf 7231952435987167510576) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 990899682509619256) (lf 548883)) (node (lf 55528894275619) (lf 9371729702649489375262) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 138552156323916) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 990876589812301836) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 9371729710346070769708) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 9372081021903331885156) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248886993) (lf 990883187016384526) (lf 17248886993) (lf 17248886993))) (node (node (lf 10403094675) (lf 13825515598) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 963865983809404974) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 124809334931478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 7231844335302459260950) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 963872580610506780) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399665325) (lf 963883575726948406) (lf 103916399665325) (lf 103916399665325)) (node (lf 2105565) (lf 140749300326448) (lf 2105565) (lf 2105565)) (node (lf 3277079) (lf 990893083829141536) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3424599) (lf 990910678028714046) (lf 172037)) (node (lf 56628540153895) (lf 1134993975837900830) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1135020364117262414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 1153012773467504652) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 1089564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812916909) (lf 918828888023990316) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920480632667160590) (lf 1022425976460066828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 7969669061156398088212) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 15435874311) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 98962086740020) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 138003474497562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 990896381692985366) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279039888305635348) (lf 1144027563506122780) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8523341879) (lf 139646433181750) (lf 8523341879) (lf 8523341879)) (node (lf 17248690337) (lf 124809066807384) (lf 17248690337) (lf 17248690337)) (node (lf 3277089) (lf 990906277968871456) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3424613) (lf 139271) (lf 139271)) (node (lf 3288670245) (lf 9371864810638310735902) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 14227816532) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 990906276626694156) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 1135001673023848492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 1035922479141044268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010252492816) (lf 1022421578547707918) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056371) (lf 1153011674492731412) (lf 2056371) (lf 2056371))) (node (node (lf 118208171548823) (lf 1035914782559158300) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 9298086853637220974644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 138003474546720) (lf 16577650839) (lf 16577650839)) (node (lf 17249067261) (lf 990882088310046746) (lf 17249067261) (lf 17249067261))) (node (node (lf 10551816850933027127310) (lf 737308) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139650796044462) (lf 116560715481146) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644005) (lf 124809335406672) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 1044956070835716132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 138552827412566) (lf 13893197963) (lf 13893197963)) (node (lf 1958063) (lf 1153003977508569102) (lf 1958063) (lf 1958063))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 11677384750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 1022435872601735188) (lf 6107586627) (lf 6107586627)) (node (lf 16443547829) (lf 990910675210141716) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 954862082686615580) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 9371981916323250487348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 1022421580158320678) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 990900780007997466) (lf 3260681) (lf 3260681))) (node (node (lf 105014031999119) (lf 7895981169550786134046) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 9298086866831360507980) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 120958896963632) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 990910677626060856) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 7600869293167915466782) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 954876376740692046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 6789122472035066576908) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532859376786292748) (lf 98967589650476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 1022395190134030348) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144976) (lf 846777894545326094) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12013723795) (lf 1144030862041055239) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1026916379263713326) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 1022407285701640218) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056379) (lf 1153009475603660822) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 954875276826345500) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916332548268) (lf 1144027563506122806) (lf 103916332548268) (lf 103916332548268)) (node (lf 1777825) (lf 124807187726392) (lf 1777825) (lf 1777825)) (node (lf 3375389) (lf 936852087324147744) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3227993) (lf 140752253911108) (lf 1220741)) (node (lf 96218610196643) (lf 7822257243650597011486) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646665) (lf 9371972923417646891086) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 990893082486964236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43433863553039) (lf 954849991347306526) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884109) (lf 927836087278747692) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 138003474382860) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1022408385615937568) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 1153035863883120662) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1302559) (lf 1035944469373550620) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 16912449590) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 17181728956) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 1044956070567280672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3408231) (lf 598041) (lf 598041)) (node (lf 7046832169) (lf 113260301500446) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 138552693194836) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 140752253452300) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 95666437537838) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510351) (lf 125355869110316) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712335) (lf 124809334865934) (lf 1712335) (lf 1712335)) (node (lf 9224480056518695862450) (lf 990893083023835156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963857191877664902) (lf 810742494416699420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655833) (lf 116560312827956) (lf 3825655833) (lf 3825655833)) (node (lf 1549287205854838808) (lf 1022418281489170468) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162371) (lf 1153018271965249562) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282395) (lf 1144039658134208540) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019321196232862) (lf 1026922976333479994) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074085041039229092) (lf 1044959922616074328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 7010591501604692099110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379454317793767374980) (lf 3506547) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 1144001175227154462) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 15301640282) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 7010456380421731205134) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 102266258800686) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 140752723279892) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 6125012669280108625942) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 1144013269854748700) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 927843783054671926) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089175) (lf 1022435873809694758) (lf 2089175) (lf 2089175)) (node (lf 3244301) (lf 1153040262198132762) (lf 3244301) (lf 3244301))) (node (node (lf 7010483411371519295630) (lf 9297933719155262193694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 990873291277369356) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1153029268558086192) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 140750240579646) (lf 1204363)) (node (lf 99517413531813) (lf 837756396002263070) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 9371900865823608832078) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 7674566187574735667212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143965709) (lf 95666437472284) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511147) (lf 11543167020) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1022405085738827788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362061512880) (lf 855787292823371790) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 7748434236364146507923) (lf 1144031962157006934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 8486529190285791756334) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704738771093) (lf 124807187480602) (lf 134704738771093) (lf 134704738771093)) (node (lf 208915598884980) (lf 846777895082197014) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 102265185853586) (lf 13690830876) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150149804) (lf 1144030862041055286) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832836817) (lf 1022435875017654328) (lf 14832836817) (lf 14832836817)) (node (lf 3522845) (lf 990896382364074016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 122887) (lf 3391835) (lf 990910679236673616) (lf 122887)) (node (lf 1035920284480454790) (lf 9297996769550045495326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 139651802185806) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 120958896668684) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 7896161321232462676012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893165199) (lf 1022399588314824718) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 6789122476433113088020) (lf 2007267) (lf 2007267))) (node (node (lf 954862087250813060) (lf 810734797835190300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 918833286070501428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 124807187529760) (lf 16577667287) (lf 16577667287)) (node (lf 14093884496544902529086) (lf 6789122479731647971354) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022421519) (lf 117653784674332) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 112162668904506) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 124809335308356) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3539303) (lf 1253511) (lf 1253511)) (node (lf 12416524455) (lf 954849988461625374) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 14362034262) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 5682272792713718054926) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 11678031918) (lf 2214731789) (lf 2214731789)) (node (lf 131404458762415) (lf 139649520484396) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712333) (lf 1022405086275698708) (lf 1712333) (lf 1712333)) (node (lf 8389566517) (lf 140750106034196) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 94564040146972) (lf 2214797335) (lf 2214797335)) (node (lf 12416614552) (lf 9298122882434240004148) (lf 12416614552) (lf 12416614552)) (node (lf 977398781112287384) (lf 1022431475628900388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3416479) (lf 882808891392950298) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282383) (lf 17046683676) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825606689) (lf 125356808634426) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 17181925596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 990896382766727206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 11611234467) (lf 126454441230366) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1135033558256894042) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936145) (lf 1153006176531857422) (lf 17248936145) (lf 17248936145))) (node (node (lf 7674638256168252850316) (lf 125353251864630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 7896134300734210031662) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1022408384944848918) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7231817313704694988822) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 117653515976732) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 1144016568389681206) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089119) (lf 1022418282294476848) (lf 2089119) (lf 2089119)) (node (lf 3260687) (lf 7010510433512864399392) (lf 3260687) (lf 3260687))) (node (node (lf 10625473221738958618640) (lf 6862972508620426952734) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505150531) (lf 117661435084876) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638257893) (lf 7010438364923710062604) (lf 15638257893) (lf 15638257893)) (node (lf 3227973) (lf 990910677089189936) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p28616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218e3a7874c8f170f243a6476384c2096c2eb47618c8a18fc5a08b6908ce16dc31b475b8b7216f411e47238ece218c30f42738c3e0b3c43288870f9508de30f88831126218a085c4df08e1020e5b28717046e23cc041810b04e62a5c14090f50c9a430c19f8637057616e42de82fd047909ce08584650cc61c3438b823704e644cc5b886490c6e16e43698b6d07161bdc0c3912284e7198c13942398ec62112085c66304722a5c085827384de0a14573822d220e0ecc17b90d88473198c386823721ea44241c98b690ece2dc436d863b0e45042e23286630e1a1c5c11b822d22662dc432486370b721b4c8838b6d112a1bdc3af8239107e2b9c89b856481072d94331822d0c6a020c10590eb0e6e224444a87670ebe220c41f810b16e21c34896871e8217119438687170aca061c1c6838b072625d48948a968107444c5a0911916e21c3423291150cc608b42b285612106042c35786b30d6e13bc2768895112e1d7c3b088650fbe09cc54b86450106187a139c1870c6a189438b88f3072643cc1c491350475020e04188f111da09cc00887590eb61e2c5988975075e062c1a7834b06ae051a89bc1870e2e0e3489ac3c721fe286a88cc641226144563319118a22718d4331822d11e623bc8929115152e444c88cd119107d444e18b863508ca1c3438b9113071a25d4894c4650cc61c342b2856103161abc50d8239225144ce3219130a22b0c5c23286630e1a1c5c88491070ece2254441875f107e4454889838aa2631c34896871b225f220c3b3883d1122420a896c4650cc61c3435186a70e6e421c2b0512b910e20fa894c3c715cd449e41f911316c9449623584690055448e2b291218e6e421e843883ea23f009c0ce511d8dae446e04a83f9023a00aa88cd087220d445e18b802aa22b0e4c8718b70a227061c2b251118d5e1cda887d08f166144362dd85bd0055442e37c8736902321b440851099122441e8758736a20b15bc32a8730a207065c0cc802aa203196485f50ff831625d287ec8950ebe20fc448876711061c6c3538560a1f71c3439c50f98b6e1b9c32785d68193032414283c705dd43de14282eea1eb16dc32990be846f19ac5b982370cde2b9c874c3c1166117761dc8b30846f188431485dd04c2096c11b8b7121d219ac5b990eb0e16196c39c871f21e3436c44850e98db21b6c2eb8b68a1cf19e45a647eb875e2cc211cc70d04e243a211bd0f1046e23cc1628669048508de3358b730e1a177411b8ae716620eac11c8b6d0dfe196c3168621045a1fac59b90f3152e09c487350f38726430a3f5c70d0e7e22543af87eb04ee438242cc87d10b117762ee90f18cde2b9a877c41f0bc943b642d886d106143ae37d8b308bbb17743348b6c8bbb0b1447985dd048143a61d990e785ee1cfc86cd0d9059d439630f884310da219a871c70f0ac21a9c38f50e1861a0da239bc70d0e6d437e2b686e90e55437641e90db9126220a3e7c86d0f9d43663e7886d1131435e06980d1003e01ac0a950d5847619d411f476f90d61dba869c3ef085d0cfe01c825b0412089a19ac3350d860cfa868c04b04ba0b6411d40ab806a0ab405550cf8f06433644087aaa197044c08886d69f5b0c3c1c24fa78b3a166c34e453b8a7614fc36b4fa59f4a3e9c21d8fac9f4b10f42238fa4a16b00dc0bd80768bdb17b422990b4a193082411250c7809a0fd4233842ca18b16dc2dd8416a187097412d82ba897712ec1fa842ca183411c8608433086212d41f7849ca1831134227849ca08f12ec82350bf8e2e0a0431b50bd8ce642ee2338636a16b012c85a50b9821e04e285bc10f02f604e285ac23f005210c2859c54b0a8e1b5a858c17f040542be026845300ed42b638b83d0a15716e438a87030dad42a615990a7806a02aa3d9c8810f65428e02590a2a14b096c0258209047d428e11f801700ed4286025825d048100060068007000201642108769100b21fc402509f8e16426c2b2836b107a1aa484ec7670e47220c391509b8e161fa43f887670ec6220c42290998ac6159435390978c1e1c8a84ac36f21271adc2b3480f8426203a848c7130c9e1b9c396508f8e1a1bec1e1873ea11b116c03b508ba1161c8c44187670fd221bc1b4861b0d71422e30686110d720da43f6c87310fa1fb2407c4070dc202842d985cb109e1d843e2880f20d2187423f508991261fa2843c75f112941a63229068a0cb16cc371863f20c94216187833c8bab16dc2ea50838e1a198c23287370d5e158282ec18b20b9420638683bd031241fe13a836c8ff722741f387658eca1fea83ec18f06e141ee0a181cca0f31c843088368a0ef088483ac5b70826176a839c6df0c861c72838c70d20e141ae386906aa0e31cec39e86a30c161c72831c36b0d52418a835d06b0ece220c38f86a30d521cec1b5906f912a41b644387eaa0d71c343f4889106d61ac439d506981420a62833c30b06d1419610985caa0c70db4308871ca0c31c3441e883f0ece1d7c44188950e36182c39b505f8ef621fc40c505d88c6159282dc70d0e7622543af883f08c6191482d86b30ac1416e386866504e21ce41afc61f112a221c432435d86be01c41ae5059861a0dba82bc315047d415638784eb0ac1414e387818f06d9414617b866507660f8c39c904f8fee41364498890a0971ba43995049814206c2823c3f50869) (ReplayFast.packedGroup 6 0xd401d84df094d463e2329054a31b06ac68a504f875e0ecc46b4fbda09e0f9242fc3ab06120d4c2d986610dfe08c47de834b0bee1f8c2f187fd10bd1c7e385871ea0cf09dc833518b9d9206ac7115189853e18da8c3cec91c4606ac7a651858cda135c34e51838cd21a6286dc4ed0ac5224638e90db112120564368814a3030ecc1d488d8a2ff45fc70c81ab1e8145fe0d381ad1c11427684e87e8a2fb223c3b283e291e723cc8bc485190a221b43eb517b84ea4172427c03500720bf413e82bc8f8b213c43e87c4a2e30bdc8b8517986120d4c1a551778c5a1a723f6c7ed0d7145d61238d7aa2cb459402c517385ae0b741c640a980b245940544fdb8cda135c34b4fd98cd61d327dec03900763ef47ed85c51fb11fde84487f6a2e309c4167516f90da21423bdc03f10fe1dec05e516d8e2a1c5c16e83d28edb21ec3b680588f63208c0ff87f50f6145ae2679117a22e01628a5c059229608528b4c2d90479459e41a878990fe1e22438c88710e21ae28acc1ff22b21e323c1c8810f0545968aa876aa2c7040c0a350ad8e2a42b2866c17702a11dd68668774a2c3139403b47df90fa1f7a8afc6e310e721f443986b8906f21ec41b515d8f52456e43f877aa2b321ec3d6481b903645564408774a2971ecc3b551458ab21dbe02c876f107144e602c84d1222f445c3b65137888e05b42ac84d1224f20dc88bc87b1039443e02382f28f6b21ec3da4845a09e0f8a39fc18300ed068637c84ed0ac6211442587f111360db430b873e833f068400f819ea1ff0ab41cd50ef85fa425e33782ee8ad3415436e90968a670db43f985688a5714ac3608532a1bf190c390483d862e0c54892478b8e2a19dc3c547f38fe61ff442345dd8e2a1c0c338874c869f1c041a745818e26437a237d0ef16ca1c3c2ee8b3708de2dcc31c87211106224c41e857f143643fc2328b4d0b022d742769154a1ff2d9438790ff0ac9441e8a5874c905f21f441745dd8bba43be3248b70902f212c40b50958e22063484a50e18ffa1fca2eec5dd0c9a2a5a479c7e110b721b442d45dd8bba224c44188f28bbb17745b250938e220ee487050598e220c341db83688bbb1fa413a87110bba286c0c790588bbb17742bf8b728bbb177413a87e90e220da41868b30912322443f487398e1a1ce43588368a0b341645985083a112220a82ec711074643825b6c711074e063c3f5836b0c3a424a479c7110c721c823f5c3a720a51d9e38b872d0d860e123afc5b521dd11be237883f0ebe225438687eb226d11be386846f220e18543318b4d16ca158435784ed0e762d741da8583143511be2378b41010641745b847618dee197439b446f8c9611ba39ec0ef019911be0418b710e7a2b9c1428717221e11bc2db85b90da62da45b6838d0db618ec1d0871a88df1c348878b650e2e1cf457382850ec2158435786a701062dc447988ef0e3e220c3b388912106441c39d8b4d0cb60e8431b838d08da11bc18a9116a2230bd41f3434f82860d3a2f0c41f0bc1443e0c3808316e22d94873d1232221417687e8b648107020c4ba476188be1194873863681071cf457382850e2e23cc477876120ba286c1e38389070a065c0cc81eb0da60c5401586490cde18dc179846d010541761da87610e1a443c82e883f0ebe225489b505d8e1a4172887c73d15ce19bc32482850e1a1c5c398873322721afc36188950c6e0e2c3af845f224d417682e8b648ec3443c50d83b507262a5c5b287550c921c340c58761112a1d7c41f915ea21f1c3459883af22b244a2874c26906c92196050840708fd1d8639e8ae70cde0a14386871710ca15d43b084d716ba1a7437c84ed05ea1cfc30a86170cba15a45b6883d0b721d9c8a287c11682028414b4865969a198c887473d92ea456c50d8b650316219487486650e1a07f48ae8b7107262a5c17b87fb0e79457e2b2856308ca13b45a6857516b9457638691230e79426617b83e6a097119c24e486596ca456c50d90e90cca1c3439e88950ebe219484c8b7090cb457487486650e1a1cf444a875f10ca20fc5b2915b14361c5c8af904b16ae13ac8aa515f8c72195432b864f16822a5c5b4846304e216cc30f515da1d21994386873d112a1d7c41f8b6522b6286c8ae8b7120bb45542758b570ae22d0482e8974a2bb43a4332870d0e7a22543af8b6522b6286c84cd0ff2131456e87486650e1a2cc437d873f22b322543af883f0afa15e45a68b6516ba119427685608f2b21fc3ca51578ede0162041c08316991f9e42487e6a2ab43fc2b151538ece1f028a8c64b0d2d453e8718736a29b06a414b514b8d920e12433c8670c3d45260fe8143017207428a3c70b0df21cea442c75f1109438e3878891112a1d9c3af8883107e438c3078720a1fb1c3c231864121f9451638b865b0cc619945a68ae708ce450e1428636a2831d4c5b9513f8d861b54296513d912620f2888c70f0aca158c30a9110a1331c3c41f8885213144ee386873ca2731d3c5b983b5226f44a459851358cc61cf2899c885110e1fe2894c6fb0e75448e3858891112a1d9c3af8883107e426288ac11502b1444e3248636a0b70ecc82d44f589ea13dc015510984d60c1287ac64d073d43ce332870d0df60f0439c50eb8cda18da86cc46f08da00aa38dc70d0e3643c4478c70d0dee197439c45e58b6a1792476c4672201)) (q (ReplayFast.packedGroup 6 0x4836094850f0e3a20ac446520b87de10b2904c71d240f420c1b551dd8ade4772902c1b91e61030e14380c305dd480e7d88fab09563a32900c261047547fe1928138a3fb44ac2b047f588121fd402c51fb8c9e1b9c39551f9a0c6130a8fbcfb51f5614dc78b44118ca210442ea5137880e44da8fac08d01952176132836290af0454419c17502a1205e23284ed10ae217489588171066159c25781c50a7147ce0bd8138a3e30a141c251efa39e15928f6c08d01a547ae8658138a1bf18f486f5137a26e41528f4c221066d479e44a912b20a94796321871ca3c7101c81b4569a25622142b451e18292477e3c4875c882715ac20984f30ab61bb429451dd8caa1caa8edc08d0e79476604680cca3af190438e51d58ca21bb420985d4a3a7437438f51d18c82470c8e7d0dd0e39473607880d0a38f205442151c58caa15c439551c389da46b62318560a2e702e475551699d1a0704737516384c608aa8a4c4650ac144de2858803108144a608a8150a20f062c2318564a1bf101c2e350db81de034286bc271104d43061f78430a0ab118c82a509583da0672845c045238902a601680a8a0ff0eb48a445338e2214ca83ec70b211541e63859078a0cf09d48e35063808e470a828c5b72359042e258810a9127118c84a41a18e2206822b4c70b0ad1221e385906291031c34828487f81ce44da2f0c6fd0bc121f638a910690f7013486048798e2241f22f1c5b50bc521de38b917290eb1c44833486f8082458a436c04b22d121ae38690da90cf1c4483f48638e16437a1adc17506b5218602490d690971c54431481f8e1a44a21b6c71106d9171e2d985c6825700bc095421580620852204c0330811029e01680a6814700b405140a5805a02920a4c0410291051e0208146829701040a5414580820512097c02f025d02ee01f80ba817f00fc05f40bd807e02f2060c03f018108d602182348467010c1194131805e04c210bc031042d04b6017812c884701142114425808a1092210c0450841109e02284268e771c3439d47c3910e1f0a3b8c8930ee11f6e44987da8f7b21ac3de477990d61de23bfc86b0efd2026435881e900f21ac40447ff90f61ffa3c6c87b0f191e1643d87848ffb21ec40347e38ffa1f8a3ecc7fd0fb11f263fe87c88f4f1ff43d3479f8ffa1e7a419c84b106520ae425882a8f3b212c3ce482790da219a3eac87d0fa9200e43e88268feb1fd4401483b8fea20ea411c7f51045202e3fa880a9093212443047d190921f423dfc8490f7d1ede42487b68eb322043ac475790fe1d5a3dcc87f0f711ae643c86b890d321dc35c477390ea1ae23b8c86f0d71187e434861e80b31dcc02c476b8ee201623b4c76b00b11d763b4805880231d7400847598eb200428e5c4070c7a1b8423f8099058208342e5483f877a063c1b586b70e1a0db430e86b10c2e43ec44a8887107e159a89ac70d22690da6388836886e31c441b8436b8e220daa1b7c71106dd1c8638587208acb1c3c2b245618e1e15822b1c70f0ac5159e38785668b9316cc2e445cb8b66172a407c645101d46ce02391b289b3193426c50cd809243327ecc7151fb11cf6023873ca337192c8cd51918c964642877c27d21dd435602590d4815703d405547638b6e1d8a869c04d21a5032633c80c8a22b012488a51058e2644128e4c66322153eb638b8faca08f013482344bb809a12ea864c25b219142de01b90b68bdb09842f650b9806e42e211dc04b047508f6025823c847f012c11f42438096090a218c04d086110d60268434885f0134217442d809a10b2219c04d08651d3638a874c8483012c12042258072089282bc04b20ad0e3638b838c8e5f1c4c39740b1806a02c2056c03501590fee2dd83fa827b00dc09e413b806e04ea09cc0370271033e02380ce81a7011c06945f58b7217d20a9c04902a50556024815482b301240ac41578092055a068c04701a1032e02380ca819b011c06640af806a02ba059c035016505460248150827f00dc09f45d78b6e175a2f9c5b90be517c62dc85f08bdf16e42f742238072088a115c0390455089e01c8226845300e411444178076105a20ac03b0829106e01d841a883300ec20c441d807610721c2c71707090e1e38b838687131c5c1c4438b8e2e0e2a839c70b20e517662db85d88bb716dc2ed47338e261cca398c7130e611cb6389872c8e571c4c39544b3808e12ca427c64d109d1d6e025875aa18b00ec86251c7831e426c82947578eae00428e2c43b22d5470e065808f2383024431b43f7886216ec1fb86d6a37f1b5c08f91baa37b18c414582890dae13e627c84fb005546ee318862f012e44328dccf9b20120f7c7f851b7804e007c23851b587f211c400f84fc8bc719742f144b381e212cc8d9c091019946c6023804b05d946be31f8213052946b62de8631044e0af226cc30309b13f8675382c91fc146ae76c81a71eb546a67d185c51ef9469e279852ea34b390c77081ad1f3d468e0d381ad1c1d46860c1835a9e1f07642d84e879d0e3c3c0e28f44a33f3d2c78a81c51d15467600d801d03393b967728f6d0356391a8cdc66d09aa1a7226cc66d09b21a7284ec70b21394666826884ca32b16d433086ff2329465e13b91538776454a8cac2310bc5454e33288918e1622423f4d1530fd1464e36d863b0e3b1c2c38e47d78fae1f1e43687c6a323) (ReplayFast.packedGroup 6 0x46637781188edf1dbc2aa47fd8ffa13229cdc10d02714e661f78418a72f097c11f5395821a05c40aa53938412088a8e2c6e923894e4607a90a6a71f089c19f82670be14e3618a828907094e2e2fa92010bdd4e262ed82670ba94e1e32c82c0a70b05f485c538381ea03f4250538181da47d29bfc68d0d0618da952c5b90e0e4a929bec64926f70e4494d52a589e64a92929c5670472226c8e446a18426494a34fc6a10c421a7a9bcc6f924394dde32584df0d2d17862da85e0a6eb009411d537382ea055a9b8c06b02a14dbe0438388a17b16e485e536d831e3c129b5d0e1113a43ea83ac6ed20e94da61d790faa6cf098c18253658c921cc29b1d0fb0c2e0da29b0c7070bdd4d7e23e84c50d2d4d762ff86690d2d4d6e39187c0a4a74c441849252a6b345bc421535788b210729aac459082d4d4e3aa91dca6a31d3c39547f78fee0f8a9a7c27506d125961d78964a69b1d442c052278daa4ce4913838aa0ef196483b47fb83fa0ed43fd90faa4e70c3c939482f905e49e2939d085066e05ec09d41198ca649ca08bc119022e1b5a998c08501d6429c056931b0196129e23386792661003e007800b095602f4210880b0f01127e07681d50405126e2538625093d122e24d848b0c6d1ec607387b109914ce618a8289071520060bc813a8f6f110c18d9339042a1edc400534b8bbe08d29a4c0e70f5a20740ff84c9036e12a498d50bb8832105432890ba8b9b00b4071875c891f17342478416a68f037c016804102061da43c19342a68b189c31a84a2a68706b40965341820a069c096532988b2192c994533f8c8e182299ec5a10b3e1a7299dc6ef0bb51e4e4058792a673141c1f48408a66f0e941d58b7ea66b1aec363852ca667188431584a2a663196494b532f83060d8a3bdc0810ef54cb621f876ca657195c3758732892b121424a86368a370944018804102c2455a288c5110a361b5a994c5cd082d046e08d86d6a64f040c09645cf8b9e089a992c25b04754c8e28e813aa643043c09d531f810e02b298ec09303394c6e04280eb01991ce63889319104e1fbc44c8738a6331ab435a9317a1f641be8378368a62b098c113531384ca0892988c30906a60c723c6c1bf02be1334083877d0f1a051a987d15700b21e3c4058149001e10828b5c44701ce45aa986c6e10dc62d5a985c6f109ea14ba984c60b21f54c1e3f68874a60b1ac41b4530382f60cac1b244cd810202f2263c4c700aa1332980c4471ba14bfe0bd833ca2db03bc16e916d20c54bf63db876a8bfb1dac42485fca5f701cc03a8362a5ef01b497b52f980da01ac1b2520d8dbe483297bc06b06c54bd60398362a183113486052f3840a0852978c2ab04494bbe16e80ef06094ba6187838b222e0e1a92cc28125d24962976c17d027d4bae1408388a5d31b0c1c552e7a1e21c82972c0a103694b8e878871ea5c303cc05952df82e6055a96ec0ed01a14b6e043819ca5b31f6c3e952d7811a0672742c1c51d094b563ea831ea5a71bac1c8830f0e5a189c1c552d18dca4b3e1a98309259b04a418f52b1875a4ac2965c38d062e0562964d1151e194b1e1299156a58b0f24142878b0d920e32961c6dd23c94b061c383890d9218b43a652bf8c7a4a423bcc7790f0d4af6185836aa5770a141c652b988c611fa95bc1290a1d4ad689e8796a567047427e802303394ac60a18701069944761e4911ca4b3195c1c9872ca0e3063c92c481b876a41c2053c0e309a2206c05352af8c821c82956c11502a50d361a9830906994aae1d8827105a141c644d888d20e149661d39258a553067c7a652a7841a0c8a952c6f10dad19ce050847e885719cc383842b0bdd4a8e1e1881ea5430f1494fc66522754a7636e871ea5371bac396529984fa0afa94bc27d0c6d4a56109831ca52713ac2b15291880e172a947c22106794a361bd86d6a5173e841bb8f4ca513436431b51e98dde47a2943d0f10e7520860c692588fa31f444105285a37a0e2a941c6ef0ba94a0630c8560a4ff021401541a1831a068293ec6df0e39423e331908ea4f7190c14a52798286107c29c50618dbe4184873527782e2054293ac30f071549ce11085d6a4e308c4167526f8df6210411c88731136184c847526d8b6a1bfc439526b861e0e1a934c3150475499e891873aa1af199c86b526585160e2283bc6ed20ed498e36f871ea0b309d482c42d18172199c16852618ee2220a92fc30d069d49763f98564a4b70c341b55259a1360daa92bc17702ad49563d38846a4a71f6435c424184be090288ec677050a21f23a2c06f082d1d0e3a28743223a42fa928c6ed089a105a927c6ed082d493617b83e2a49713cc2965249a1ba1592923c17f06c549160c4836aa4870c3c19c524186ee067a15ac2b50c6d48fe0b98150a47b088491dc6530bb5475e36e91d721ba415291cc30b06dd48de1408384a46b0c3c36b5117850a0f52265d1170995486e90d886aa46708e444d873aa463221438e522f8db61c72916c08f01a548ae1408faca4530a24913c28b09e9489604490a68433086415d521389d6484a911c88d24431e740d8521f876a44d21f9c3f30829487683085610c1e185438e90f10e6d486e11c889b242d484e36e856920c2158444a9212a43341bc39d5217876a1cea3fec7fd1039485682685612427185439b521181723a9a907d0f10e39))) (q (q (ReplayFast.packedGroup 6 0x178a437c15d10dd21b612e886c909719ac42542f18eaa0bc2a0cc08528314e662269398a7bb03ac9ee451988ae146291ec6ef2479482e226920aa1a7113486950c9807243229b5c3b926d6424aa54c27507720da2a53c703271551ee189947aa94b1fc411c8566a9470e943fb8874a5330bf494c54a1a1120da2208c6050821527e0fe83e4a5370e5494d5441a88217baa4ec7f306dd526e84390faa62f182c30893168e7f09a439f433182f604fc198942ea8a303dc059530f88b251420a4c0450a6e4c3c00280030f1e0522a4cc1f12399525e02081630ed94a0e11192830449525603a806f0cde0c12a49c00d017d524607884b9291f07ac8ec548d8ba2089aa45c16f0ed91ffe326869a881305bc2ac400980661ffc3b680090811522607a9468a90f03bc8fa505fa0be1322a42c31b0261520e07b8493263d52060dd9402a11b09ac846547f812a024c31b547d812a11c23b1c763047d51ee188802aa64b082499254798cda119c3258636a4a34cd4296852b24a2154291ac717246951de16b947581de418aa39d27d06124982a38c44f085d51be0bc820285e319242c042e985e218b417446ab8d5a1aac30f47338c4e1ccaa33d467093951b62dd85b7083151ae07691d8a8d3021c85354678cb2429c24d532782ba4c9aa32d1571072155aa31c6470bad518632385d8a8bf0a34114479186b21e440a2411b823a046a83ac07b28bd19463289074a8bf035c052545d80e201b4101545b840a08ca9f7c49501591e56019844122ad1dd63ba80a4832b0204a114193835201f401680e702be06e4020875d0ed21e243ca9155028a051c0ca819327de0294276917b0fe646b29dcc1f12771516622784b70859515e8ab87af03fd4fa607b93e8a8ab12e407880cca8a7069c0dc81fe8587207426842b98572189c161530b803e007400a8025261551462e88608a89f191c2ea544d803e429aa25c459083151262298430a88f125c056544581e602b2a21c0f3214d51061f7844d082950fe03e80a4a87b10ec210515982be06e48ac81468fcf09b403b47918fce1e42a1dc07b01ae02f2a1cc11702a550de0f59330a86b021407580aca8674c6c1e393dca86304340aa532d808a4cb2a17d0cb027550b61368608a8570cac8f9534182ca4d02a14c32b216d509e044808b0c6d50962e88416a727096c9c95423895602f2a10c1c509994fce01793f2a83f0fa42ef8422a83b07a48fa5323821e4c8a862c64d2189506e2b6872f8dd21cbaa0cc0eb214d505e01a80f300ed21d61d28874a82b1bec1d78353108a43ea995c39526550b863238fda85af0b5c1708636a55b079c956448581ee121404580ae8537041418d812a85270a4c308829aa827081402187690ed61ecc3df821505ee08caa08c029044d4b1e01881630082112c963540f897a46caa06c4bf0859502e035806f0abd00164039157000a1082a04c1ff219e04b2a03c44d097e482aa02c33106c9423607e908ca807020405d54018dd61b9c11353ff87b636aa9fec2bb058203d405653fb8a6e34421adc26906b54fe6046910c8f1b03643c64ce799ce365a9fbc0d919a54bf666f81691a952d2e2ef8b4aa2eb057408181449acb4bf48ba8d64a7eb05b40b28ceea7e7455c3c3812ca7e300e401a82c0a7df037c9f6c07d014536066cb83df1b014c562db85bd26294fae0b8810d0275339e673831b1ab14bd62dc85b704da4bd430453e9892602b297fc35d25fe0d8a97ec253049a355210bd2fd042d452e102914a8f6f195c35f87b70eaa1cb29f3c0df01ce32c29f2c523092e106a9f1c32f27494f861348362a7bf010c663c03f198d4f7604280ce8a7b430c11f42498a7a36341248d7a8a7b095c1268d6888a3114429e4cdb99d614dc66d53d980e64f629edc15f02ca34349cd8cee8f6f0e541ae87b6a7b301d41b253d78b5e169439547b78f6e1afc32b87550b221caa9eac179027d4f461b581af0f3a1fc29e6c14722ce15523dbc7b7279e36a29dbc10f02791ede9e693d10f6e18a42db86570eaa1a649db8cf7055a27540d68cbaa7a34f340b5875527a14f4e41c8558a7a30e549cd86bf0cae0a348ee85811a2604fc09e806b003e043c0568d33197606a49e8539b82e24e6a9e8c0df00fa06e405187758eea07fa3dbc7550f6e16dc2dc860904d636423dbc45908a6116c22e807500e60e549de86290b7216f432b828d0eaa1a742c082ad05fa04fc11e8dc11ace32ec6ec8dcb1ba633dc6be825108f208143db53cda79a354a9e7c7271b4123ce22a88f2a79b1c9c6a653a58b6e16f49d253b78d7e195c9db872aa797007c05653c99a3a345c18d8cdca78f057c0a353c5808a010468453c38d8a1b442dc85bb0aa212d421753c18b7216f411f53bf8c3a159a9dec5b70b7a099c11353bb9b82141c6ec53b989724c6a862c3030d3923ce2db85bb0832471486245198b6e16ec28c8418909321243b5453d8b7216ec29e843091471bfc1d59195046223ca450c8a1114601da9dbc6290b6e16ec34b86991bc20aa46b385c51b82123624693b588aa105a9d9c30104da1a629d8cb6506a62eaa9d7c17b027d4eb644a906d06d54eae65a81ad19e14ea66d283df1b194e9e6a68da107be36229d2c265044d4e8e0b2824d268d4e8637185c5063936466a98da907be36429cfc2fd0d314e7642390e106d5) (ReplayFast.packedGroup 6 0x1d4c38c830f245655d41c3826f0c4e0a2c14280b12ae655c457e80a105ee41a41ec92b91c6e08341fe8407065a176c5914119aab61d4c36e871909fe04641ae94ed0ae65454803871f07320ddc4478f590eca0f944ef81a72a6d0466aad875317ce304418786dd0e3e220c89e888b22de13fc38c85730c82046463d8c850c821b7438f888f0eca220c89e888b0f8e54244ef818b150a534c56f8b29213309c484c4c7b830e533ca8489d315aa028471f83771c85046627f864d050254441c794ff0232061c106950918f5560e0c481fd0361136e25184db094941f618686dd20f95606140839eaaff422430e905d175e11942be8b96aafb13ac0c68566aaf70624aa655798c361ad41b4507d89d241f2abbc18f0312274aab7d56f13a555d61c68389061e0e7a57ed55b0dba1c74444880311161f1c13786270c6a549c14b8afd013206ac28783fd0942168c252557395460eac5475571930e0eac4b3526daaa23fa25c5d26d12a92bf65c583ab15f91dd60dc8774a59f06ac71049af935e25da948cb97259e2d4263dd29118f555be5b392cf175d49b651892cf143926be4c389a3135e0c2432c90bd24da276aab6c30f29a555ae441871ea107420c8f255698cce209a83ec70120f9559e0c6950e96db422489e8b6caacb18d415e47bd84661ef43c755638dde48d2aa8d5511fe555860fe89ceaabf07f40c581aea2bb45740ff477580fa037c0d48774aabb0f641ef8f9ea19f433c0ff555b8ea61d5464a5553831a554aaacc3db035d54dea76835d2a6e3b5c0c393d5027e04f4a83955780d64f2aaaac18f2a121fcc95e5553aa9a2eeaaa8c3db1f0d0db61d2827706d9104637784108b8f18fc2e3554f84ea549c050886707ba06c2aa6c3a324b5552e33487fe8abb0e9413b818d2a861fcc1b641858aba0612aa4d13d2a11551e2b395458c3a0db2aa1c18d2a11550600f813aaa7f046c0d1553d8f8e0a5aa9dd509256a06caa4ed49d2a111fde3fb934eaa7344f42b355379eb24edc76b41198442046401193fcaa6b063453b46718ce21c0c2f855338e222104423887321c2186c1b8553183fa2772a97c76d2691205e20f88170bc10b06312863505810ae601c8035057152960c4818f13a1414e275818f08c65294829533ba67654bc2eb44db89b6106208cd23d023254be22c8414aa5b134c23384a2a51f1bbc947552ba02a11e471b5529a5f242c2a93c0a10c8a0a5aa92c07100d60c12a91c1fd0172073aa90cedd1c7e06b47cc551f8c8e4ceaa8ec2d12a1e44ac3e5551b8c8a209aa8cc2690609545e1f88470aa2b15cc805551382f64c82a88c281061e0e3c1c5522b871e48aaa87c4eb2a1b11942b3550b96e20d4c5db44998912126431b52bb87924aeaa84c4eb2a09541e7ac8f8f035238da8e5d16f1022472aa82c4630acd540ea1380acaa034c444c354ffa7fa021c16054fd81ea02caa7dc6210c561272399c733071553e67508f99037e3ca210ec21d0055088e9c482230829447e011911ea9ef0fc420a54f5878e5312a79c06f00e6080aa78cf591f1e069c76b54ef9dae3d640d58e36a9db2dcc1a98bb88cf30bac174867923b147e631686310c6a47e2a75c0f9040553a680b8ed70a0e403a27ec4eb0acd0fe61fc84fca9cf2ca41d58bb8a9cb0bac39e82f2a9c70c54a54838ca9c3537c1d883ad15e5537e50783ab1461088e9c4807508b2088c2eb4af195e20eac1d68a0c95e328bc1d88af0a9bb1c3c2758870a9b70d8c19d53898bb64e2411154d990b61792064c2fd0191535e37c8c46a9ab0ed48a354d3850a0f1c1c64893876a44ea30fc4630c3e209c87088431125534688584ed23fb47f444a54cf810e02c2989c30f299e043c84293130671533e1879273044a01c4132813b0671533604a819ca997193434e42cf86960b3c13fc7cf0fc1086613f8218a9932e7c1db8a64a98f05d40a94b7996f20ea41d18b9e96f32f441d78b78a98b0a147d654c3821a054aa60c6fb209a422487d861720b952fe17a869e8b9318ec36d85c8a61318fc84c514da6121c7284cc2f7229a4262a5ec03900ce00dc0328363066949262319249232552ee97f8336a973139498f54b78c9a0aee14082baa96b52a499c54b385ee09c48d754b184ee464c841905ca95f1c74441908907521bec82e8617241d52864418617294152b613e864d0c6d52ae229842ca9530084012819ca3df118c8f754a78e1a199413b83bb104e1fbc421837129331adc2b34e25814238929b7c0b101124dba3b3c65705021d9a907d20f21f545862719160a48b0c2c922534f86164d3a942c7172509052621e8148a4a313cc928540982ca50223c8c1610f2100160228004a2d705b48b5526f8e1a49ba8dec71723790fde02683f6a6d71bec9b55159820e45620c9c1070325514e0af9452801f0374007534782be4d1a93bc10d24ed4c663099318a26f1b8489b50518c464142a42c30d2951508e33894a68813112c204416782ce521214dc1670535065606e8194a83f0374a114445888a507aa02c17b28094f6e0b693daa76719349d9534382ca4d0a9a5c24d26954c3e133930ea91b12e4a4c543384ce5232247c45b091d173e13385cea61704d498540eb81d650ca991c17d2645509622c9424a5e7091c97945e18cbe17829aec64726b949661c99258a5e3098c97845e38dee)) (q (ReplayFast.packedGroup 6 0xf74806412f8f0e04bab03c64b09be1a6ab02c0b1299e0a2c1c55603803e01ac09c56018d02509aaffc3d51f5957f632594d30da620f48a155bda0e6084cade8888abf713b48a455f983be0bb2001d3cd00061dbaafbc18d18a1186e325861aabeb040c9f95083a10645eaaf9c463104d56a636995a8a2871c5c8a154e38512538a007c43b001d55c63239570abe31be4ae455638b6e558a95fc6e1257d54fe325953ea52f1c4c94b50df8dc2437a3b3c3930ecd1d0e38b8742a8e71b7ca3954138062504a8eac5ff23a92abe557929b167d175638185d4a667137c251849b266611a4a2593768c37137c34e436f9082211c43990e10c360dbaaf7c4570abd41663219058abdb1bac8ee51378c9e44daaf5c5b50cbe546a2ecc5ff0bb157a613b8368a40f481c38f55e792c64a6c4bb55e595aa4a6c5b355e38c921d5439843ef87de105a9dfd06d22564efa9cfc64d0cde4e7aaf0c66d0985577e2ff8c3aaae319a4ab8499d8c8218ec4ce52898cda4a229e6c1632799576637885290a5a103caec5319a6325722aeec1431595576e53a814318c1576609b8076a537195c94d55d784fa19bc17e82eaabab438444e87f1047213b487d95d38c2a159aae8c66f05d9496e0c6925aab9f0bf4ae6c6490eaa4612339c4630c8a19caae5c18d2a09572633190fa8c0319943005597861a0ee4acb55c78c4a18ac34c5221a4421fc233ac7070cea17c2300c663160917ce33485f2885318043838669085217baae2c2810609087632386ef0439570e98b920ea29b13ac8a6509988ce4262ae0c18b1ef14d8633a9360ab7f19a438385ff0bdd42768789192a0b3427482c55338cd254ca8a6d14d0c1a184c90755bd8faa0c7263dd2c3031631eaaddc1eb25ad49ce187833d021e49ca930c5b324c2464a96ad2d5111156e60c6856290971aec42545d58c921b9c2ea55b5822e0562a6cd4d9106154ce32395b4a77f4efc1b8551b8e2209d4230951a90f30edc186871109d6063ca9985670c3a18643f68878a29b1c2c4388873112a22248a65533876e0c340c79532a97f1994a22c86b210e442a90cc0872889426633684d521324e6424e44818142101c31f916f10221f1c86f84812a4e17dc26294bea1030ef490c9080833751fc0cd55b7816a0bcaadac5ff0d3155a62329568895b131425655b38c9a0af2205c40b07f556c63318736ab5f193415f515384ea190c8a955ad911a498aad5d1cf231d56a635f85b721920cda1b6c18906d9175e37385d6ab4f5144a7e869cab4b1c1436b53518c924d42ad1c1fd1e951ce632283a904ea1ce210ed137043949c613882f724e138ee0508e3a8e73198c2308738a267190ca5744a7a266129aa61c171298556861d9952ca3cf479c90b553b86ba406a955c2f725555106283953a8bab19a42ea42738b6a19841188272a243448482a45d58bfe51042ea5555874e55529afc63d080e118c335864920aa210c8b7881126be437aacfd357083a115434b535f8bee4d7aacec41d2b373bc48228507206d56667bc81a71de14a0689592808d731c3435c5597a62e52baab9c71120da55caa96c66521f5426626a90992a593cee7da8f3b03723ddaacac27126114d8e0fe8f9a9d9f3b3c3938ecca633421c8a446b9a6321ae443990e1112e4d8a98cc61b2631564e33283b325c643ea8a1c66f22855646321920ea95b19bca56558f84ba0c12ac6c7150cee450aac5c1fd03163d32ac4cfb91de206b472b558787921772ac2c1fd03123d32ac0d581071955fe1be8636aae755e443855718bfe1a6aa96c64b2a5955be3f99292aab73a9479781bf1f3d54fe26a8467094114ce232818f074e14caa9ec455083954de0c79508a05f40bc1ee8ffeaa2b51fca9f54e79086211c3e3879f21c2553aa70c7c9108d527e1e491f0a52f195c3db9296a677115c20e52918dce193c2ed505384ea0e9c8295137807600e42ed421d843a4cea7cac4eb226d386670c8f9708f23e52926d54f154542f61ef8ffe971711e471f4afd8c86479417b82712a7a222a064c753190a556c3a980c90dba1c7c4d7c883135e44f4abf84fd031a277a4d7cb6d150903263a980c9190921ee38f87d9111d129e1d5924c823319bc1ea40c98ea62f9c08c8afd2ab61b743a9871f110644f438b90bd050a032443d918f187d0326aad86dd0e3e220c89e918f050a1d4ca76835d2ab61b7438f88890faa1c5c27584730e1626bc94884a7019236845c585a703fa34f285ec75329da0d74aad8719217a0e7c2c79006a17b556c36e871f110644f48c782810ea653b4aad86dd0e3e223c3b288890faa1c5c27584730e1626bc85e857d252142f636e94e1293e2e2a43dc64b09be19b423390bd0b1e15d443d952d213350642614afdaab61b743a9871f061e2bf484c94d318f6277c0c58a84a1335444aad86dd0ea61c7c447876511161f1ca8a94e715be277c594864321315456aad90698dba1c7c63dc883227a4a4a57ed55b0dba1c7c441913d030e4a4a1f2c27105ee549a196d42701610466aad87530dba1c6427f8119065a0d74a768573200e1c7c1cc839f11120a043ea956f1822220c89e94ed06ba0e8427f9509030e0e3418b813d1dae277c0948b72865b1d4c608955b0ea613fc38c8573023232143a98be72ab61b7438f8883227a54240c384eb0c82222c3e388110742) (ReplayFast.packedGroup 6 0x44f482685650ac6185435790faa56b159495a9048a8d7413489e84ed2ba6442a3afc65f0ebd4de62769378a71711942b2528f8dca04a419051e9871e5444187928f23d241dca895305810e00aa919d2330ac94a6635b86af0d4e0ea498b95c329421c7290ac1d1007200dc19d519983a2019c01c803700ca536a198c1d1066e0cc419e4f259d3a3c940df8f90a297010c8a551518cd6454284ec4ed031e159a849c7471f71423e334938a935f16cc4d750878c9a4a627eec635093907ee07782db2b1d07560ea946a836307ec04f81b09d430eec5064c8b83fa4122632d09d21f5315e89e92149643421cad849af8c7e435a413c3b5075e2502378c3af1451171e7f78ea105923f7215fc19f263e0a0415f442b95de0ee457b428f8c3a0a3a0e8cb210b8e42740e8842b104e171c37889af14c2484c37d8a2c935f171c0e8842b104e26bca6a92a30aea2e8a4d7c5c7164218ec37886d9135e295c9518b92935f487cad58a60904f10ac2e381d1164218ec41391310afa2e4a413c1d1103f0ebc40f442b8b8e074441386d917b210ac35ecc2d0cc61c7c441904d2c5a589487d442b8de2313c2e38b210db21afc35e871f1116220c8b7904d135e2c6c1429479180a437c2fb842b0afa29ca215c3b529aa23c462f842b18f926be8798baa83a307446428b210b8e18ec36c871d03a2209c5f38c57110644f40e886bf0b8e1bc462c8a85231e30fc33689af15be31ec4ef4c578b8e1bc40e88c59164218ec38585b30db21b0c38e888b110644f462b857d187d315e232950f030e5444a698adf21ae2ca24d7c64d2a2242fc0c3845f09f9209e0e88b210b8e18ec37886d9104e316464289af0e39209e2e38b210752464c441904d21121bbe89d873b0c2e4c12375d52502ad074636c86f11642171c2bf857b0dd60744ab086ef03fa26aa377c63b03fa56ac4dc46eb8c76298452b95ab14e5074635d87531fb20e842bd85771642171c31d86f10db207443c588270dd6306c6128bc9126a2e4a375c8270dde1baa413cc5f189e2f6483e8baa8dd71194375818f213d1bae5e9899316f6062c83d41d18d761d4c7ec83a10af615dc37886eb03a22c2c58989671636463c0c588470f4e07340a18aee83a302e435d87531fb20e842bb8b210b8e18ec36c81d118be2714918818b0f42548a0e8c1d10ddf48c43d041d1839e07440a18bab0316260a375cc1b185a30944d584eb0316158c42387a720f62e4a2e3c6eb1906171c64a857718ca1bac4138b270dde171c64a86f118ae31bc5db81430af630f405c953103a21e84895918e98cb1bac2e38bdf1929209e37585c7192a209c5efc57f150524d63808878904f1bac41386ef0de22f944ee818918ae277464184eb0ac6211c870925b176d209e37585c7192a1aec3a9878a8ddf1bac2e38c950d760e842fdc7531fb1171e3758bdf164e171c1e08bb68b8f1bac2e385fb15b9171e37588271506171c61e86f118ae320c6328be52a22061c847950e8bf71bac2e38c3d104e2a0c6418bdf164e53643868b210b6618fcab48c8a8b8f1bac36c8b21126a24e43788c5729b2320c4138a830bf6303c3258c6517ca2f7c59386bf0d7a19b4a3c846709aa23b41458add0b8e54fc24e93910b1e466a2e3c4d508ce19b43258b210dde1bc436c86bf0d7a0ff49cc84c328ea1a6c2fb92a12332171a413c6eb18ca2f9459086f118ae53645ef8b270cca320c413857d1879209e275870d0b661194a6e88270c7e2b74a88818721262edaa6ec46509d6210c2b0450f89d6101c2874c658dd62edc3758bdf164e1bc462b8b210db243cc18686fb0b662254a6e8c8297bf1bac3788c5717be2f94b188c83187a0ea463256318dd62f7c5f286f118ae320c2be8a83031e58beab7883ea93708e49494bdf8dd62f7c37594d90de22c8436c949b2c5e320a645c899191558be62b8c0f127224d42fdc46309d618f4203870d0b66588482a8f95108621048b78811104e200c86f847f08fa197428782530892038c0b485faa9370a1437586f118ae1afc35e9479187a320c3318465293553663758bdf0dd6185c30e8c830de2315ca4dc4eb176e1bec8fe90faa127159c37d949a8a73536429c47ed8e1a0c343f69092ac5b0ebc5d556258df62eaaab5c6f92425479e8798b92a11f08e444d8c8ba11e2eda632d135112a44acab389dc97bf0ebc5db48178dfa205a590c6ef17621bc43778c5316425894441913d0af630cc8c78c7696431bbc64586d9191a55ac37d83af17be1bc43778c530d861afc35e913d209a43cc87d8b210c2a198c1428c3328f2302c63b84fd23ce061ca698a7a97bf322c37786d917be319464695978df6565a632c6ef19161b645ef86f118a627541d1830d240e41f40c48c650b0a29ea253c4a723c958ae3438636ac53192c8a15627912a221494e4ab18c961934558562599161b6438f4c8b8dde1bac6455623a93621aa424c3b12a450f0e1e18b7a851f0a3c23f45fb909217eab10d05526b24afa971d2e329a9069604681a4ac3f067c7bc47e788b61f9ab0ec46329a1586e232866329a15866324872aac2f0c243728870a6d31bec9b45615902a12ba8a5c2472295584e03d80baac230ab4a44539385524e4ab07c0ef28ea19b4068560d88ae00ec02380ef0e7d3fde8008ed50a0e3fdab05c3ad143958260bc90b88f0f)))) (q (q (q (ReplayFast.packedGroup 6 0x56a4b4095f92c9d07964998d9703ca53b20eec9331b2e07741a9893316e6079636986310716365c3e585b90d7e485419b83392d1242942f241dd8f9a170c68289331b2e1f2c2db85b90b7a0f440db81e503ba07bc68f964f1a7e3334040886d01b235b405d877d0f6a238c5b58b7516724c5436d8d5921064bca471c6d30b6e16f435f9215066e0ce497896508b871f344998d970c621b4c2db86230b7216f435f83471ada08fc852826121860cdc6ac8db515322dac5ba8b390b86420a3e6c93306a6365a3e5c04900965a423e1ccff1a22177c68445fd9a3233e41a38d1c8bcb49dcb48409d8b7216f41628243013a0f3cb3e8d6e813b02742dc82c52cf90d5e1a982131aad02762dc85bd058a090c4998d6b06a61b4c31888e3071616dc04e89db13ae25dc330838f0722258c4f091712cfe1f2a04ec5b90b7a0b1412188e3126635ac04e951129d9027656d86d30c62238c1c5964d0b7216f416282431aaa00c44998d6b06aa0d5c1a982f50b6e24c44958c8916d62b6433086ff072209c48b88c8f0f9a1f2c32188590f8646542f28297087e02742fe49318b7216f41218d190b6e16ec4988d37034e06a46be8ce31af2328c9f28d710d2235ea498c5b90b7a090c2db85bb01f20c1403a826b1af635c4a3684170ad635e2471c5b90b7a0b1412188e31ade0ddc6b648e395b60b1449985b911c608c4498968907aa2a044ed8d9903fa0d1c6a18d07192705cca754adb858a24cc2dc8d6911c608c44988adb2d120f54b228d8327020b246674adb8b7216dc1188c89058a24cc31886d307160e341ea969b1afe346c1a383531a022dbc0ee838f072234e456d8c9313b606a4b39569b8da618c41c685b9046224cc16482f715b654445b7835303ea332a6b4c5b90b7a0b141218d6f1ad20f542dc85bd058a090c4998d6b07be078c69b56919a0a0d1c6b6567d99222ee41188b2892675a4449992fb28d924ce499835ca5eb15e493b4933a5ea5a4401d86d10b6e16ec97b89332cfa0d8c039805f082e15acaec5695ad2a351ab4cc4a921a54c06980844b08923732980d3011bad5a5e21f843d1bad12362db85bb091935d66e885df1ae95a5669b85df1aa15a4e2dc85bd272d5a46b4992f50c521b4431186bf2d2a032462c852f0a5205ec2d19690ad2b5a4c97a86290da2188c35f869927c205ec29793bb18b15a4e97a8932ad234f8434d4933830618a431193e10d3216a434d4903ad12534a471c903126608c4471568f86560d72b46c32b275d5a2e6f08dc10b8a359ab44c19703324432881c2ed07a92bce0f6838a941f2bcc1d68a0e91c318c436985bd0b76238457988e307462bec881838cad0f1174b414cdf99be5a160d681a919b9590e1369642ad0709aca9848f38d2a23cab40c5b70b7a592ab3fc885232559f631485b70b7601d41349607082d59e62db85b904da59e2b3dc0c918b159e622c8608a7774eec67b5677993e34e41488d34aceb346c68e83df1a2959ce36d8afcace333e466081bf1a2959be68b8d1b052232728c6c6911b51337e8c68cdeacdb019c0318304acd71a446db566980de01b4a9856678192316ab32cd7f1aae0a446534d5b87fa14ba674cd5b1b320c6c67445458c52188c34c85af0d3512462488416886316e42dd8545086135c66aa85c51ae1598e28e965489c717dc31186290d321a6c36885b70b761afcb0384e30b4616a406484170a523162874c6d10b6e16ec35f90e927b2060c0bd852f0a5a59862b58416a2fb45f48c9565f92c6084c4eb565d991e084c570565b86363582b2cd41905d9595e6b38da9063633dab2ac45728d94ea69d48d50aca71b4c35f833b1ace36a467b831b16e5594608691baac9f360469f564d8b6e16f4154964b84c60892b24cd630b8a36fab23c00b26854fe608a93f8ac8b36646c183df1a853f3618d8fcc895b19bc256564388b654c2b20cb7513c204a462d563f8c4e18b434c558fab1e2252b1ecf7d1f0e0a44710563b8f861f2ab1cd0032c7240c2ac0d581070d58e61ee8fb8935f26bc421563790b6178a96ad2d50e39534623294d0896319b431284b10d2d12b632682fd21de1a7405a84aca2f31bec1d79178a5cf190c1d992e72a5958d6441904d075e23c2966c6dd2b2521ee36f887b259958ce16b9062a44302b4059864d284d0c9619292a485a70284910886684ff0d3c13f82d2ab6f08b4adb5631a0423b7428390288fd321d43f494b2a92704a4aaf442380b21db4405877d2926108ab16c2770a65589633288908c2f185ca9355d58dca4b32ae9c187288941ae1de818920d5570e4429262a4bf0edc92f51c788ca57ec8e384aeab1f44ac9c55569819647d4932437189da57549df8371112a185c87d550d89da54322ebc5ff0bad113e2278430aac31aa438e475f8dfa1d7aaa2c3a90df213b40c685672baa551291cc18d247108de2d9863b046e464aa98c5b90b6e1822837c6db295d224644895310d5241baa98d0fb0d462242922c3a7248948be31e922e8ddf08e444d884721c20ea437755238bea17c41fa94aaaa270744992823b04be0cdaa6ec2670449536e18a828907195366a1380aaa94322544428862a56b118c95a5223a44641ca1f8c647271a450c8f883f10d864e2278fc1d1067a0ce413292469d473cac0df8ea29d2f3a5c0df8f1e84e709c417b8272a8eb) (ReplayFast.packedGroup 6 0x16ec04384970e8a511a3dcc049022a1ee2498c9310b2216746ee49319a9a163c6a9492b8b5e3772494d46d00e604ea3e5c7cb1b7d240e23984d091ef1b143688049009a1542479c107028d238e023927e91c34b1c9e948d3ad1a1cb2468c10d221922f6aa090a68927124ca2841a5808e06923f2c68f1b21113e2dc85bb089d1f2e2c78dc08f7316f42dd803526091ed612e82db0eb51a6612b932c8bcb0b74a0e45c3808609343b444e38da61afcb26833926290d663dc87e506b1131e04280aa86af092c1a3823285f70bcc2fe82ee85d703640728cc8845f4ffc6cb41ef837e33020efc2fb03bb06e40dd8cbe813b077404e85c30bfa08ba04ec09d074218a431881df03de283c17982eb03ba2ee449986d3075a0d2c45e8a1d071a0d4c9fc8d03069235aa175c6290c62011c02582f283df02745dc82eb03ba07bc49983a316720d4c1cc8d9685d7077c04e83a111c207740f786310da60e142a2884f073d077e5dc83ab013907765dc809d0756077404e83a111c2283a0eec09d074218a431885b903ba429417582fd2d010776499809d074218a431881df05fa0bac2e184e303b9077e49986d30d7e0cec19b81ef013a0e84314863103be012c2fe82ef034a0e341cd41df92661b4c35f833b066e07bc04e83a10c5218c417582f3008e077a1a5c3ad074629020f7c1ef0f6e0d2c1ab839117cd0d5e3db8357177202741d5869886af07bc5dc809d12661b4c1ab84c716721514b0543578b7a1edc2db822903de179431886d3013a0e841c68bb912660eb43da835711a627e446896888f6b16dc494854514f917965dc89330b6e2f841ab8aaa86972ee404e83a1126618c436985b70b7a0e145f08aab07562bec1a5822906ae2ce21a5c6290c621b4c35f95a9066e5a0417541ef813a0e8c5dc41df834a21dc1cd41dd9b4a0f646c640c583be080a04ecbb90f6a07742f2809d03de031204ec34b018a17f40ee964d013a24cc6d496531afa00dc1a38b291a26151493b434b818a077417a85e5013a24cc1a58b2911c636641f183c70ff22214499964d1aae03242db82fd15be31643e58b7320e659723e5d64d12661b4c35f833b026e53ac3e58d3c91c716dc04e85e5018a0d2c59482f512661b4c1a984c70a8a1f2c1f387f9110a32543e8d19319191f2e54281fd13bd17f62dc85bd04ba08fa2a2c5fd009618a431883c7221e17f21a5c09d1652077406285e503df0bf41cd40c58bca077449986290da218c436985bd0b761ed48d880c5098e138c3e5834b07a2151417681e903be031c0f78d912cea00ac08f80c9073204d45e895f71379151649985c30a8a4ea21a5c1dd0f6a138c3e583770c6218a48d886d31266031426385fd0b6e16f435f8b73071e1f449d494dd0676277c5428adf03fa0d2a3e8c1dd018a2dcc1c787b509c61f2c1bb86310c5246c43698933098e17f40fc89330da616dc2de86bf13be2a1456f8c850696062c19d94dd1a6117f63698902898f485447b434b866649dc1a594192cee0e76076946e869718a431885b90b7a0bb411f806d00e2080cb3a82fb99f60714661422f926653b42718da4818b16e42de86310c521ed411782ed047e01c403681dd0bca0c642fe839d018a0c2417d82030dfe0d4c31886290f6a0bb411685e5126616dc6658d3d069606ec3ee8a872cfe29f2117c1dd0bca1ed418c85fd073a031417d822f06a6131c4ef89331b22032469e81a903fa4e9c6538a650ad650d2263c5f70a890bee2dc89db1502062c640422f863217940ee809d0f6a17f41cf82e5073a0c644998353051a18c43118d7f1b4a35ac9de822f057a50d498d847309a612a46ce80e9098e1f4417d45fd818a061c18c85e503ba18c4369838d0731031618c86310c521ed48d885e503ba24cc2dc80c5073a0bac1778d23214a0694674439d878e0e62062c3190c6218a43da91b1126616e42de80c527360e74176823f00e242e41a98d1c873b069469182e50bf9069601b85bd0b760234087802a818b0c643da85e503ba16dc2de81a5018a01c411388f2834b0c6449986290c6216e417782ed214a238a062c6310c521ed48d885e503ba24cc0d280c5073906962dc8151034a00e4852910d011a17f20d2cce927920ddc0d2439da6360c6431486310b6e16e42de8015003e0334036823f044e414417593c906ee0e72062c3190f6a17940ee86290c6216e406288f3214a0bac499839904060ddcb3a48f3863217940ee893319d2238e9e487f786ee0e623e6d5772a6a25523e5c6290c620bac2e18dbc8f6b02745944699951e16dc59189330b7a08a41ab8ae88bcb1d540ee85e507221edc4998be715be277c13a917b0fde1f1c34c87cb0b6e323431f862f0c460bd43499683052e549c22c80990942304234cc5b7191a18a431186990d2e5934479968a8bcb17943da47cb8c52188c35f8d9127ae1a723dac7b715bd17962db87b7126616f411485e51aae02745b987b51b3207741ab87cd11c60bd416e8ccb0f960f1c3fb8be091c724cc3148623279e1a623e6c5b70b7a1edc11489330c5218c42e187cd2cb259923e6c93323191f2e3db89330b6e0f4453e83772cbe34740fe81c51a7a324c68147b59646084c54745e586a62dca2e1c5b90b7a0796130823e83bb02744998d971b5607740f286bf0f6e24cc31486310da60f441e794ed066e)) (q (ReplayFast.packedGroup 6 0x24c406f802d1a361f2c0ad848d260218a42db86230b7216ec0d68167015217e621b841b0ade27644ea89dd0d2e1d4c04e83db103110de27f88b1228902a60548dc482cf16dc2dd8c808153096449881ad01be00b43e585b70b7a011499687690eee1e0c05484ff268604c40b3800b06323584a2f80a2815300b43b487830b6e16f42dd946d083601d423980a50152002c146812b044a596a0adc5f90da21afc3e5843708aa51b429684ff1262056c01680df035237546968db102da0694a148cd71b4200fc4558ddb089609648a248ab926217e436886bf0f9610dc22a946d0a5a06a46968db1285207e434993a682b7056c65a48a587be329a2fcc4370bf21a3c6ee45f9886e056c2dc85bd0bf201b407e823f114917e64988a8f02da16dc2dd87cb086e115420b84730da21afca36852d02b616e42de85f91aba22ac11f8245196a362445693c3218235649e28d17034a3552456c93102b610dc2db85bb0f96115420b8a8f0d7e22ac65a85b9214a341c2de823f048a01c412185f91aba05b423986d128da14b401d810d10fe054403c80c7014a2b6c46848ab8bf2056c452ccb5049224c40ad8d5d151e05b42db85bb0f9610dc22a841708e61b4435f946d0a5a00ec2dc85bd005a35dc9e190c11ab2348c3b480a922aa0a34052907500f201f4452910d026a043c114966e914b011c66b45f9951e056c2db85b90bfa35bc024804d11ee22b445588a50f86333c29b85f91b0232ba6b7c5fd0f9610dc22a946d0b6e16ec20b815b007635bc65a8d818bfa24c4547816d0b6e16ec3e5843708aa105c23986d10d7e51b429685b9005a037c6bb93c321823564691876922aa029483a807d19ae06946964d779262037c016816d0f9600ec43f8079014a45546ed8d790896170a468c8d122c935be36885b70b7a09146b295d9044d345e01685b701521db414682910eee4324a1f8d1695b716dc2dd8455082e16e4022803f15b633426aac02d0b6e1db40548777051a0a4483a90c9198923463e585b911a23562547c437151e1a4c6c389310f960f7cb3c8d9e951f1b4435f87cb086e1154a36852d0b6e16ec20b847302b632cc49880df19aa4554547802d1bae35546ac8d771ade170a66ac0a520ea01f466a81a51a5535be9ed8d1b065636ba6aac43702b632cc5478d591bae3714022893101be00b42db85bb0f96115420b84730da21afca36852d0076012c6c08cd501e206943da8d2b1b0e01f412b80a51aaa1ddc9cd8d6f2bb1360606f802d0b7216f483a8777047e35be122825f1a364cb2547c7cb0b72234625a90d2886f37544988dcf0f9616dc2dd862302b618bc2518417089a10dc20d84ff150205b4468855510722a3c0738cb5005a371c022915704b2094c6d093e31ac52a3e3e585b70b76188c31784a3082e11646ed48d19262373c3e585b70b76188c0ad862f0946105c2268459086e01d4039841b09fe2a046ed88d104b236842dc85bd27c608fc6b248e199424f8c65348d18a6a23842db85bd11a200b46838227066632a2470d431278923460b680e722891d6e29a85371a1607c4a61415b92621f2c248815b081f039c6e7415b9ade376c46885b70f961b4435f840f0a5a4e6449893f5092235bc98086c51baa33c46e3802f008a056c69687b90aa22a3c470415b8b6e1f2c36886bf081e14b49cc8dc70922373c4688a8108e624c49fa815b1ade4c046c0875b0a6a1ec466b81f102ad1ec60dd87b08eb724c43e584911ade4c0420793f511a216dc36886bf0a5a4e646e3804519e200bc6ea86290c4616f447085790aea4c6c66b869b25e21d6a470c5b70b72270c47089c09b03343c547915891a31f2c2078d6f092224c44688d739a5a069c67848e18bf25192468c6290c4636c4b08869a881f103c1ae840f065636c243fc04911a1103e2078d6f0f96124449886290da616dc31185bd0d7e1a6c978833701560ab400f94fd125211cc27f8dcf10fe3752207cd6f02b61f2c09f8139003e124401d86290c6216dc31185bd0d36238405592f12722103c9fe48e1803e007431486230d364e4407a830100ed056e3e584911ade4c0401d86d10b6e16f42dd86bf00e601c402f806b02b651b420b95d909fe14b49cd82271bb637546b188e11a1d35c622384c9224e15526b7c9310f9611640fc953104da09ac9d34d69837606526afc1b91999357607280df194935566aa876922aa029465a4d59ad2e37142258dc89aab05b40af8d0c9a8714dc3b74d23808a010c6b94d1f951e371a68dc16d1a2305ac6cf4d07806200b4650475b807e24c43e585b90376341c0ff82c50f521ebc8ad84cd0952434c3ad91570062357c0ca8d5c8eb709143ad8d649a0f06ec8ae94809a0b039c9fb4d018b7216f43b48d65045e21b46c047b189561ec2674c02f00623382667cdd727f637220f0c0ed03c2080a666c1072799332636886d3023e584469f4c9384da42d2647c333277932262db85bb08b25984a254c81889a59849cc4ae98c52188c5744b398c52188c34b4b238c4618a434b8ae9ad061a7256dc4d521a52b660ae95f4955710f4a454a8f9baa14dc6874a818da216dc2dd86bf0836105c22b852c93b703cc0c08202903318ec36d871a8ef7037405a85b921a6430425484c90a9a20640ef877a92ef09443b749338b3a374a248c5b70b76115424847458b6e) (ReplayFast.packedGroup 6 0x18bc2dc8177086201dc261826b04ba34646938d3109562d2a082c105037650220c9c93102ca1f2c000965509fe115c6658cc119a6331465f825108623344022843b086d059e3e580012caa13fc49881410325056e49881650f960004b2a84ff009201340b3815b0327040ca0481dd03dd056e3e580010a32598c54084731262342465f8cf908761ec201ec0f50b7a16dc97887cb092200140008457007602a40ad960d007a1cfa0b3c7cb02ce000201ec04d009600f402489311a0a1f2c00085191b8e36b43e580012caa13fc28c843b1ac6343c6bc824715b1059e28c8dce82b71f2c498849102b6039c6d6415b8f960004b2a84ff0152001449881650b7a16dc978966319ce04c43c18785092216e4117886d1b5a59ac4988db50f960004b318ce90a322a0423984490b8634049a48cc681531f2c00096630a3233c2002c7cb00021464b31893127560014b0887cb000214646d840058f96000428c96631ae624c2000c7cb02b632240008005049a02a4b4982492d263594b268d6c800b00040548005274a0ca46da409781de1792002d6931ac9000605487cb02b6123498089310b6e16ec0008dcd000a148c9f2817b19664c84695819327d63432002c00102ce371405482c312621f2c0ad848d1b9a039c6eb93010b6e16ec9fa8cef005e4cb43b487770f06025c27f841b08e6125c0028cb2812f0004677893127ea02a40b382c30f96056c2468dcd01ce4c0421b8d2b012e1d146594097800224c43e5815b091a4c049fa8cef1b9a039c0548167058600bc3b487831bae371499687ad035a4d1c9a181ff1a1a04040db8832800302a43e5815b091a4c040b382c3126205b41a885b70b760004239841b082e13fc291807304ae025c271876d0ede1eb429a871b1932336c956968503fe06dc9b9471b858605b427f835109c61da43c1876f00e610dc29a816d0efa1c6c0d68caf0a6e4ab464d471b89fe18a4311871a8efb13fc3148623193a5a1438dc1310d360c64874409782b61f2c24693010152059c2dd85b7000211cc20d84ff0a46095c04b841700e601bc161893102da1d14a1a80ad003e01e438d802f086e1db43b78d2719821df429a8537283e33e40db81528e3733ac66e8cbd095635a42fcc7810ab3208c2674097858624c40b687cb091a025c676802f0edd095e3e5848d12623414a1a93e680031f2c0ad848d1262095c0ad87cb091a4c04054816700020b0c498816d06a217e438d84e30ab21da402c9155104614f424687b90a4605ec26888aa8f731344676475b81de523a2acc2c3126205b41a884e300b2208c2ac471b8f9612342db85bb27ca125c6768ceb095650d465e45f982b61f2c24693010152059c161893102da16dc2dd802f0ed201648aa8783104600142ac8497083613fc3b784d1012d15663e5848d09a232c2002c0a912621f2c0d680a500164d0c09584ff06324f64a364001858624c40b683510f96123401d85b70b76001427f946d08360184039849727ce138c3b4805922aa208c2648dc3196214f44558d29035a029483a800119a614dc9fc8d0a8a7b06a4a1f44e3805e00c401688e119310b0eb498d22800b24c40b687cb091a001416180970992207441b8558812f14d4498816d0f96123401d862f0c6216dc2dd8dc3008a14dc6858175255a34a421b8ced27ca21fc3ad8096886f069c2fc42c38f961234498825781aa34149f38085288d00160b68555106a201400280e701ca34146e18d85084e1ed46ba40058aaa20e46b880051b85059e3e5816702b502a63e5815b091a4c0449885b70b76346c12b80a90586375c6e88cb901ce4f9424b8cf50836105c01784ff089a3724022876f0ed2333c3c187b9268234c2161c7cb02b6095c05489311a36123498085b70b760b0c27f8523086e367c6ce8ca719ca039c24b802f082e11346cd80450ede1da429b87831a064d043dc8d1c886f1f2c0ad848d0586148c2718257015224c468d93010a7a10da2fcc10527e510de0ad87cb0a4613fc2468931086e039c682856b286a32c2271c6290c4633a4271869a8a7b0b0c3e5815b091a24c431485b70c4616e4493892f0ad615b448689390d2e1d4c31e86db013a0f6c38d443782b624c43e5876900b21e0c41d840919de32cc9a087451a550b0e3e5815b04ae02a44988d1b091a4c042db85bb08364e642398497195e32c402280e705864fac64c802f22710b0e657804519661b143688551193614dc48d946484af18c42db86230b7216f412282c304ae0964129824d1afe355c6b582252c9a14f2161c2450b7216f46d2824b047e35ea054c93101be00b468d87cb02b6123498080a91bae37442fc84371b4a24c406f802d0f9616dc2dd841b273211cc6e4804515560b0a2fcc9310f9606b40d48cf5115a34c2054c15b12621f2c05485f9035a06a46728d1d115b148c08789288bf31f2c0ad848d015236746cf893101be00b468d930102ce366c996881d086e16dc2dd8903083502a649880df005a346c3e5815b091a4c042db85bb015217e4677852328da106c9cc807308e63714990932d1a561ddc0d48cd48bf324c406f802d0f9616dc2dd85f90352320445684ff0a4645140228cea915b12342db85bb28da106c0398473115644e402293c527d633aa455cced264234a22fcc7cb091a24c431485b70c4616e42dd85f88153))) (q (q (ReplayFast.packedGroup 6 0x642cb90cd07d214c436a857b0b2a164c066849b233211c41a4941b252e0e5a1f4c015036e00dc01d852b219a165c175806300260744374857b019a0d261cc94f885d700dc01d82eb0a560d242ca878a869300dc01d86bb0d8e14c2175c3c9006e00ec17586c306921b5429743498d9216843c542eb850a0054009819d07190b0e7a18e851e190a869ce856284af3b1c9678f4a849b46a47db41a3834624ea11acdf31d8206a475a41a3846a093400a80130345093611a8753049a241447e8065002a15dc2bf8155122222dc0a1936d1225093648489010aee15fc48e88b90e02093449b86dd10f22482126c193124a248437089348493213c4664235927608d4962874f049a08d614283c9049219dc00a8013002e019c0348741046a0bcc177823f27821a2c348958d0bde12ec2c2819c849b0f24142884f2ae906461c98190849319dc032806300ce01a42ee90a305e608d600a95ba845f16cc39187c1235d07be203906483bb00dc01d855b0a55064e3739136832309f432b93f082cf589c87d404b8096011c31a862b05e504b622683ee819f065c18b94d2816f0ed41d38afa815303743ca4085a5da0744a1740558e261c5c1cc40518a26147c36b404f8542489201ec005009e33ec01e800107fa18bc31181911a16037465f9435093a169c689404f809e041402840539b12036c66b4051807a014400083fd0c5e188c24e94351b9e037466b40518b22013e01e800500aa00140548d15020e02140028d15007a16dc2de80511986036c0408d3925e21a4c69a85fd009e12d4096404f800200146a383e91aa2013c02980331a6e5a5410280110eb2202c3dd8445016e08d2054c005007a033c0548d48819f00f400280dd01d2330c69c8051034a3322054d4831a990216002803d003e4fa46a640559a9203740748cc31a72131c69f4051806a16f42dd88e2807b00f4002805100aa16ac2cf8d4c80ab038c0028d490b5a374a028c03d01c6001436286d100a215442ba812d0151014601e8005010a033c02a816700a233ec0c8c5a51a1d059e6a585a51ba9015600083fd0c5e188c25285a50b46354a028c0e101ae00140288055000216dc2dc8105198634e46a386930f6a0fa429b9695084a2ff46318805080e20d42aa41058b5e16946ee40cf807a038c00280a992663522042c03d01ae038c2dc85bb089e10d425f8cd2807b001464f8cbb0b4e32d2002c0550002037c06c8005007a4f9c64b86930f6a32e46518085195e0fa42ef80a91936524464e81070372033c2128793278d033e0428caf0a6e164c65940a981be00f400293e70d2632e406c8c970f6a328c0428caf0bbe033c02393f90151033e00085b70b7200e449185c5194102a606f803d193a0014654964d007a037c00280d9192e1ed46518ca100024f9c3498cb90b8a021465785df0b6e16e40548cad037a07c453c40a985ba523201ec00501ce00f468284c71b5900f600280d9007a1a5466c4085896e04b201ed491008e00d4042910d000a1ed434985bd0b6e4bc402780d50da600f425c80cf058a21dc082812d2772040400085b919f233f467f8d090f8608141f4934b17c602a43dd412d8b7216eca384105800a1a4c34a8de08153000401985b70b7208142e28759032231d201ec005010a011c01a910d0b7a16dc978810127d200f202bc3e9084100f600287b500a2014c06a8d631af234b410281b90972033c16282dd1b720d243de8144800b039407382eb1aba361404293e91b11000649880a902ca00bc00287cb00021464b318a8108e6595427f803d092235749d58057020a04b43d587ad02ce329434c8cae825b24c43e580012cc6146401e8491275600146ae80a902ca2a04239965509fe07fc0db81dd0f06059c0969327032604044198c9a83bb24c405481650f96000401e8491000a357408280570bee00bc0ee969304920b0c3b4843f0b52372a0eec03d000224c40fc80050b5236420c9c005126222946524057926200f400281f903261f9402b4193807a590c02b4167a2aa1e0cb2380a480af1f2c00085191bb500f600286290c461a742ca8000800b00f43e580010a32598c54084732caa13fc49880a9196a037c0828dc7000a015c696410588a20002002c9310f96000428c803d196a037c3119663150218bc25186931bb602a40b2802f000a11cc21f810519ae41d43bb9155265a170c12c8d792d263682082c7cb000214643119663150218bc01e84a30d26376c65a80a92caa13fc498803b008e1ed49fc8d792746343a02bd3410ef214f201ec7cb0922000428c8931081e00f4b0887cb0922001400085192cc62a04239893103f204146768cdd02ce32f40dd81930f02456c41187a903fe015c264877b095633aa0c9c93103761f2c00096630b7235a4266969919d5059e2de85b725e21f2c0009663020a33842488ced007a584467480050a322a042398457126200ec36886d3008e02143da960d221a338c672811f0086091c0b5843119d610eca974105807a58443e580050002595427f9663126200ec36886d3020a011c042910d0202047ca04815b82ee06dc2a08156820b00f4b0880f50b7a16dc97887cb09220014000965509fe115c498803b02b61cfc0b38193020a33e42de85b725e21f2c000966301ea00ec22b873f007a58449e484911a521b4c35f833b0c52) (ReplayFast.packedGroup 6 0x131e79e81c51d5512de0dd8e6c896b06e479e44a58c42189426144978d761b042a84491a0aa4d6486f448d898212f431b447787360e7c1bd833b83a20cea0a8c17502a2055c2a78116889f180c8c1408580261f9a028c17d00a20212210c77f100e02f40068420887f05ec8ff4437805a038c3b54425888200cc073816b0ed10fbe37b8c7c87d31b7462743958bbe29521b2c02f005a37ba164c0fb28dd0ae616582c91fbd0a667498e8f058e3a9211ec4f7033908de1b38c55042608dc3e9908916f24d3a11bcc550dc64c445cf422f9dbe06b4720421d843a3e841ec8f90843b0f7c3c3419183a20c4c19e40c182c6051a034c7f121c208e444785670c1e1c82033d25b0fe6541201dc0dd0956030201cc6dd239e13f201bc03308f211043fa40158af610b2009c1910026005401c88dc802b019c0c8801311b2235c1868037046e18ec36d9209002a227a01bc0670322004c46c83a311ad004e00980671211004e01b803b002648f449282372962240201bc067002600dc1f74039807200eca8f801280cf113c00940658c6a128200bce9905923f5a009c8ef0026005c49d403589da159a00bc039007600d4a30806700ca0d9401a821d125a005c0c8823d11be249442f8900806b019c0328365046e17dc034892507d200d2034c19111be124449688a3120100d60c888df00ce01a42df822f0c1223348c98035115e07f421240358c9a064446f80350072220c44790890eca21d44848281057a0bd434883e10742177211bc037126d08be0c88039051a0bdc109966d1f7d08760c8801700ce08ec33841938e56195c1cb40638dc64a5201bc193124a1d54009893b124200dc178890b122a1b849af405b8e1e187a01bc56f232100660e89084802700dc2718019076609c400985132b42226444a889d0f8e41b43b289370326249447794bd072222bc484930910cd00de00c828d032259b427182f7076609c433280130e1a00e401b86f7126e1c4c0c98649124a24b431f87e9042616e4334822f12123f047e1845f06ea18da01bc4e30032004cad088990f8e52cc24689368033004c00c89370c9200dc46693f10502242201bc8cd00320ae4a5e88ef05ea138c00c94bd07d2528a00cc013126e23341c9890909c6199413b936b120100560c688da80270e5400984371229004e0098037087e064400a88d5117e23741098191117e1c6401a8039113e0e7c7124015806e005446491931106413487988c0802b004c1ca8015092e41cc441904d21e623fa00ac2710cca10fc386806500c6019c0349193046e222c8b78015014211dc83288a0802b464c441904d21e6222c3e3843f04e2190414c821311c9004e01b843f08e6064400984b7002a129445f4015806e10fc2398013096e190433280151192241c13884b4802b00dc21f8473002612dc32086db002a465c46140158db6454c8c98883209a43cc47d401380b600540098019086e087225bc4e3061e48541a8843f096e2324454888101421a8c57e44b787661994187921506a21c5c21f8641072a1b6c40c917d241e0bdc37c88c511964a944634037806e00e426381d1096e0e3c84244b7898e00ec91e843f0c82064425b88d9120e19941d986db241e1bec47d44b7807648f421f86410322460425b88dd20de235a263c3950a06138c33284c7087e190490785138df62402281c6db0dbe125a271c19111bd131e0c8904e887f0e5421f44b784ee589225ac3bb1121129646e88d911ae1b6c899443f806a00ec48a843f1215125e473843711d512463238490872b0e544804491807200ec2ec4457846245e21cac39508ae23a41a9830910f6229a22bc3af0df61b740c8914d0612564c46a43958df61b740c88395089e564c46c43958dba565a148c8452275092682687d283bb191443241a38db647420c8c1a30322077448a86dd109e23348f2888f0eca22243ea86430e1a0194033890106c61beca5783af12125644227861311de0fa4184831f07c621cc17a8503052106460ee81a3006a00e412484570922245448588cd04fa4e1c0c88921072a22bc48484eb11de06341d482a186160a82248c457109e233a22bc937091a124410981dd006e00e448a8457115e04a476744918b6607740d1891511de1b84a5e8391121209d449084eb12021bec3f6448d8326249222bc915006e00e422b8eca849324dc0c9892504921234203806700ca0d8c01c803b09220fa447782131f911246480848d080e1b8401b8035007200ec2278335121245ec13a88af0fde028424087271c8d0a4601a803900763f2471a82911fcd12360ee891488af04a445744458dde4152175c6632241077617581a303ba15b449089372232243c22285751239111637c84ed243a1b6c22241dd888a0774178893683bb0bac0ee891d0db6474449042eb85d6242a228c04123c1113e1879198888b10dc492443faa7e10fc49b80390ca22494487863b2262248221fc037006a00ec2b891c50a5616a424d42eb8ad646420d1c1a305d624ea21bc03900761bb420744358b66457a218c2131c490bae17584258afe22e2207c6470bb50fbe1cd94bc869319048f742eb86920fbc0db82eb297a213c1cd43498ada0d221f7c349036e0bac48488ef120215b449b86df20b209221f4c8ef06a624021a4c037007614ac0db82eb0cee018c01a80150026)) (q (ReplayFast.packedGroup 6 0x12d48494b7b9e223a240e28f46924f249c7ab44b5896a3de212bcb7b04ad12de7b88eeb034e3eba0a0cc53028212dc8cf42b99de23ee40d38f7885330ae414c8c811fe5329eaba839a994b3c540e58e8a99473e7478881c71e8d328604380ae80cb189c0324c9f861e581264ecf991c7e06a47b148c7a14a231c19d4c9b9f0e38c40d68ed29933188c317849c92030f647c24335866a0ce2456d38d1102240219ac8ad0669325e1bb839a9913401c1ec8fee85f718c417d4c81859a3f4a55fc71502362afca8a4c6387b6401a629c1411e052ff61ee900a97c70abc8c44b7ba3463ae40d48df696f3381c0d68eb29697337c64f96851932069c64e4ab180a20c9c5584afd88ce50d257dce01035a3ac256dcf151f3e071c7a542b985720a6256cc1ad1c952afe1e5819c856b519c05642a385460ad2558c17d23d52aae1a98b92951f396c0d68dea950302440694a798696287c1d48a30931319dc176493b8ef2130a49cc6252ac924c601584f507f524a60208928925f0e0436b48f7925e24c2161c8f7058524de3138fdc9267071c7a048ef9cf206fc77f42c3858623bc73881cb1de90dce1b986d692633f2c1299018925f094412c8fce925b3a640e08e62925300fc73649279f1206e478e49258e4e3a9c7d081bf1e61248607180e71c450d5e102835691ef23bc47b81c30382397a06bc92101ae248e07180dd1bcd035e70f80d71d11248606f80e701b237a248ecf4d1d1a071478b491b84c609a419d47e38fc6211a48acf731f6206e479b415d82ca0572489c28723820bb2488c1bf1e01243e38390a482630594867813088570104215415d82d20574789490d82be05b475744258f061092250c6230c5e1282485c90b1fd2093c7e5490b84a209547e249099c26092c70b49078a921b02211c03f095610ec211490585b6240e12e823a9203499401548ff8e0e154247ec895031644ac2b148fb9d063d040e28f0a846b45fc11a48f79dfa3d0c0df8e7691df23bc0e481bd038e3982477c2c3037606e473348eb8352069c6fc48e985c648b2473ce9509563fe2472cded09563932471ce5d09563ba2470c25104aa3f1a003c441000d09fe187899283ef08c420f827e82ab05540fb436984ea190cab08368828b477c0a248df8dca4ada46ec7772201236e1c99104810b05fc07d80848fc313b42b1434fa5264374961427f8172199c1a7827f0fc21874b0a48d98c5e18a426142ef811a024c17748d7822a531a41dcc57110620ea46ac6ef2a892346634880f18051f1610991af0f8a4afa1b8c18d06e1233e274870124f1233675b8f43035a382a465c12904263b32464cf9f1dc2069c7b448c7841608fa0a0c141233e06e40df8e7c918b1f3452048c3835606a476148c189da13ac55f46e18dc21b945b5485180c6214483248bf8082040c1a291e09173107c8e3423796b22b1411b8bd0916f00cc018802d1c4d016e13a864500b522c62b084630ac626240c58a32915f0b8c25986368e67074418783910e6522b61888224914b0c3492f818f114922ae2bf83cc9153034c068802100da08ea453c4ed2c5922969df87dc8a531b5c29488a187fa0002198c33103a201c4132942f0671227e3aa937c91230ed4a49818b28ea1e5a438c3ad06121c3c276814310e21f741a64881862e065c1c3487f875e1bec186812b262e220c3904879a19221cc852487584ce09b419d48738bfe513a432d30d16d21b94629485f8c9219ac3a78696909f0cdc188823a9093105420b86ed0a590a9607b82a5284e4fba060c1630aae459c0604845875e3ef440f483d87164ce436987c9862e1ef2355c27108c60f9432287c90d551d06aea81292ab11a8e35186af0e8120ee390871f0c161a8c8a7481984c60cda40bc6b706d5202e3898669222520162f590a48feb1c3caf947ed875243ec44a906d110a1c7c35490788fd30ebc98c47e7875e57c23f2c03100661b8c2e547cb8e424374afd45458ca60a041c79511044247a4a7f4013802615123e1c0132bf91ef600992888f77004c8b047b9802651ea3d8c01321191eb600992288f2b004c913479380264a1227cc01309f11d0e00987428f0f004c8de4785802646fa3c0c01323751df6009911a8ef7004c41e4779802643623bbc013224913d600984f48edb004c857402b802600aa03bc01300ed1bce38b819e8857058c6a143c18cca1bca08cc66b02310eee21583c107762dea3acc7152b491d1600986cf062e0c5414092888e83474c2b146cd8b661b8c18488708d831b4436386cd0d8256d239fd4010e591c9e8b481cb03863c5a391c16102890dc637c83708e3700c48a5428f8c220a3a379c6f92c451b5636f95bc8d331b74ad5451f8db6147a289c6330a2502a601f80a886970ebc1a546938c56548a287c6e10a1d10e632f88168013057400440578872015a30fc24728b5184e06b96128bcb191c55845df83a2490a2ecc1d124690cde0e88336867b074419e433983a20ce22e7c1d10de5170e0e885ce89031b8424045af83a24c4a2d1c70b28e5150612794128a7b51fc84a45318c964cca28fc70b24c1146632590988a27189c8fc4503a8da42ea27ec1d124e513de37c908089c7062c4244149aaba5542095c3af298102960b18148806f0e8c92d400d86664e4a004c1030255001e23c80090eee0294003800d006d) (ReplayFast.packedGroup 6 0x2df6363852e80cf0e8c03340698afa01a25bbc3a3031a35e241dc6f909da20ea034c57f00d22ddc5f48c7296ef320c5bb8bd5179613b43f48b7c978b107c2da84ed2292471c6c68843016a09bc42d8d7b05e52dde641818d11aa309c33187ed88ca1bbca4c8d6a80d301a45f38bd9178a586c6798b7680d31fb46cf8c7109da0634034954d1771367e64287ed8fda221e0c69299075201a444390dd102d1fb661687ed18bd1ad68c98c7686df1acc35686b506de159a5e2ccf51789367687191468e231c4418586e5260d1fb637c87ec9b3701a401b4be998822fa46438d81108e4384aa94d99874641f23f6c6630fd936161d586611b09365e0c68817902e551a30cc4ed0c3245226c8d5d32a21186611c95ac8b471b7c38e85a311061864a9c4d8d88ca4394afd4d878dbe0d22025c013019e0f1cb14938d00961dda3e1c1870f85133606e905f099936161f2963b24e1345e2748d169b0713b4435836f8e220dba6c0c18d2a1935fe27695ca8a531b142944d7b845a1d7a0d9c121036535a684d803696f32de46b44d7989da019a68ec0b3214e125424584990c962b66045849c91432b647d445718c921c4c62980ab055a15c48e2808b0d2a3474450849c9aef19a43844d75850a5712475c8eb2315345e3728d169ae73ebc7b881a91c9d35c66b98d4c9adf19bc6b6c2fd299532e676f8cb91f3502b600f80ad19a91aae355905a8e830c2c3a092bc9ad70ea49d6913a919b0ea498c48c3919a230c70d81a71be935a675f8e1703563cfa6b2c3df1b4535861df8f88818743540614d5d8c4a18ac34b44b1896257826adc64922d935660b2815d1d89355e0e895b49a131afc3688d5b0001128600083fd09410e961d28d089a8f0d4c5164d0993fe0e8c4fe4ca39f1e3b1c18d8f7c8a531afc36986d10a51181e6a38ca28c0b18147528f2f038a3da2302cd091cfa071c73644558c0e181403b43f388aa0fca6aac45529ed047e99c837f0516047c01541c9838607247a54d518896111c8204d499e9a3a340e48fa092033e4c4808f8a9a8f351c0de81b91e59351e7b381c11e01350e0dd81b91cc91c8e1a287229a7f043c0154ca59a0e3294aad45db8ca6176a20dc41d083601d4a084d3982c634e224ac0f7092a514269cc16f1e11125691284949a6f411479e8537207934d623292529a6314dc4374d2b825a55c48604d2982da057c79c497f8df21bec4bf4aa1abba2a82650c0f71941349e0df8e9a9a3b58049c84af99a3a28fc1e28af89a3b0ef47504d1b8c4e0bb268ccf151f5214dc7d94d17861655ca270ca371476101c5194369a0da22141b444dd89c2137403b419b821e066a68ad51103da48aa685c67f1a15344e32690ea89ab1894315869c898719b426a84c3233532de6a781a9196d2bee57d8f1497fb32bc8e6869c951f2a3c745414982922ff47c74d0d8cd6532a242c4851a171a2431b4d098392072c7814bfd82922ff49364adb9df239cc0df8f3e8bdf19a430185ee81cb039456d4d079a0e07040df8ea49a0f3cbc0e18e6c81cb03940e081b91ed1039678181bd1e5d03860728f8701c23882072c0e501be38c2261d477098534161ea838c86070c0418180769a07067cac24d018c761a62507c3b1141d33f640f8a2899f719bc1e947e98df61fa267cd0fd0ec133d6896912f0e3d21161a9884499e7438c40f4cefa55e43c490f4ceda5c2395a674c33b073d23966748ed885af46cc16b437380aa0dcc1cc48e391c606b447242cb85aa0b7c31b42c79fc20b1c1658e9099d733ac67681c7039239ba676ce7f03963c12675cea71e6207147b54ce9835a38e21dfc3bf1da9339e23391b287af0dd41eb486f90de10843c74cd39dd206b47264923a4ee56223a2c11525b50c468188f3d03963aaa028c31100a11b3e3698744800f038c00343118d861b3a120c241062110fe088843e921b03cc66942fb8c520bea0b2c1651219175e32485d69017039c49144698b72202a205c46908151d0e1c087428007058c00143f18b6e0fc2670c6df25a909ce1d58272943f33cc6708d4e874b0eac1d28a1e99671fcc43340b7876202da32cd4270cb1087610e8cb31fe9339638b928c95630f6481846598cb2429a367c6cf0da62ac21ddc3bb266e0eec5944ad995b23b9a671c2b3215201b41124ce1834e34ba66fcedd1f32069c7b14311a64a090c188833699bb5224a904cdb9f5e3bac0d68e4e99b303c48fa4cd59f72395c0d48f7899a74f2c40041d783ae46e22edc21b0bb503a606e80e91d29333e0118418999722bc831422f845e3e6a42ed2f72371060e42e81830671217619c885d06792dee8c388eb16f63aea0c9c1930dd20e620c9c19307312de65bc81a9034e37c2664cf791de206ac72b4cc78bb2067a662cea31f35330e72c8fbb035a3bca660cf1d03823fd2497c749125d0efe0d68e3283ef0efc0fb4cbf9f6239440d68eec8a3b1474af74cbd893619548fd84a308d2106265cc1a71ec9196632c82a70c6d32ce7c483db1fd5077e0ef967096f706b4708491196f632cc0dd8910996739ec0dc8e6a99631d2c31b44c7898e3de2657c2dd21b532b66568f4d1e2e071c7d04cad995a3dac0e08f04995b06f49024ca9897a58ca640c1bb1d4d23be74388ef037606e47344c53855a53f248ec91d18a639fc0df8f0498a706ec0dc8e6e896b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5734884869680b71914138805a859f095c1bb91a4852f032462840c781423022025c3b3075e2bb201ac23107560c241a982ce802715f42bf80c7192a00dc14b80c70d6a004c18794d3030e00d428f8c26806b0a5c01b86b5018e004c18794d3030e13b469a830f07cd004e06386b5006e0a5c1e38013006a1c5c1838c2708ca0cfc565839f00964dbc5d2835f18010cfe33183412bae4e7c17e90ef295a12b411685f7286a24e4409833f10b254cc2f18c6c860f1be427683c7050a004c387834f08ca198cafd884310822054256839f2aea47c40258199060e0fc425384350fd22cca1f8c64707e211c48a144a78fd22eca1a7c3c700261c5c1a7839f1576012c9b78b9517de0d7e1d78e3a869f0d04aeb939f05fa43bca568bef045a17dca1a8939235a0cfc42196372bbd0a5e06386b5006a00dc1a78c950c020a5c6138b150766129c565835f0c8a18fc2d18c0118ce139c26f956326ba1c22253c4652a22061c2d185650d5e08e444d95a0852f1804a6886011b220a5a1a7c0c7192a031c35a834f094d168e3f48ba4894f309c5f48b5e86bf09c4232870f094e1abc359835f2b91129e232870f22924c6442186ad21ad0d3e35a80c7006a1804a6886f909da1c3c5a78b052b42225c44a87df225646b45ca8bef22f208c436684df18764d7461a4297852e2aea063c6b5006e18640638c2118e20c3ca698199030e0f1c91581d1002630fcafd8239111a464c3378adf0c860d3c2538c8d19223164323887323aa1942063c0370c320f1c06782850d6a1a940639575073e061c0cc91f1271a0c1c2d18b61123e2b345d3802b06a61b541f88c688b4747c4183870f09da168cafd8239111a2abc446886920e61c0455145a389da2d4455e8b970c861c042d140c7806e00d435a86190d4a31c41e380130e2e30fc23295fb108608e440a888d0cde0d0425695d7273e0bf487794ad0c16197c063943508e249f45b78939005217fc2f5938e955f218c54c46a5806e186435a80350d4a0e7c67a83c710762e3c1d7901e8d4b33d401b83c710762d1c93188890fbe2e3c8bc822d2bad186635a80370c322abc5598c71187e57ec11c888d15be1a945944ab39a2a00da557c83b19ea2aba352c4650e1e190c8f286a50d4e210c8a44aaf95fe2acc5d08ab4913b2c849c546198d6a22746388b730c3230fa44ec6b5107633d45a38aff0dbe2cd4ac94869911a1b7c93e860d10d11a968f286a521ad1d7e26f864b09451946a8b9142895f107c40a885b095e56dc3af434185fa19bc30d4035806e2abc35a803506823252253c70f0cbe2f12034c06923590d061a084a72c3631ba28fd58f103e2e92253c30f184e2aec14b83e7a9a6061c61384ed0ac608e444d881f17290a5e2768601160a442c1d9827105ee226444a889d0f8e44ac3b283e70ac2183c14b81a928890d06915951107420f1c0c3860122762254895938b0c0254440c39445184d00d635a8037155e308c68a803518e21f2c3218ade806b02741878abd1852218c2768883227a0d04a698187006a541422f962917e10d0655e8863111e1d94441913d11161f3c3e384ed119a2c1c13882f717aa49ec1068651186e1b6c5cb87010756129c28f9595068200d430a917098471ad4610ccf5107630925d0d2e7166b1bec5c74ab399ea48ac2a283a1078e367457f8c23171e199459a46b59906321435a8c2d18be472444a888510c62b4239cc863255e2aca35acaaf006e48ac2a283a1078e1ce433186b51742317459ac6fb18c91ad68e48895110a1ad239ccc21160230ac332863b0db61ce2557cb35155d31ce27687e8955f32545578c7316be586c5a74c73955e30f4b0d8be9974a0c7e23283530612207c4228897112a1f5489585610d4e0c7c0d3938a966b2abc59a8be916a22d84afd8239111a103c38f4be9a4c6220c89e8c3f2bf631c259acaaf19ea2d345578cf50dbe4de46124aaf990630b46428aaf112a22149318b64955f472462f48cd8192307a39cc6f9241d055605880b32832007c0358154881f2dcc36f8c9486e3028472b4069a9c20f9201bc57d0afe00dc5f3803700d22f4a0d0c6e7254e103a034c03717b2586c5e440378afe00da02dd35b07c900de0348c7306e2016c3aa929b2bda068462c8c85031a559c42188470f8e1e7c8708037249a30420d0cc2918622af45f8818d29ce35fa02dc3710342311c61286630eaa4a6caf6805b166a2b1c39c8bfa83430dc437c81a117d213a446687552536198c1d495f1113222548369579155e546c5684aaf875257c444a906d0eaa57b418c8aae97d3198c18c87552bda0ea4af88899112a44ac8368d812af22fa4a8d8bf483430ea40d08c2c955f2abca428b84966b13ac46647ed8c921d54395437186e2316461f8c85031a559c42088470faa1e7c870874116690dc61b88c250fda317c0c6956716ba33ce42390e10f3e21043ea87408fdb198c68b43718df20dc43f684e916ca23346b547ed968a2d5433187ec86e30c2c1b886e51af230b437c83a919e657c26bcc6f9031a360a1b8c30b06e2313a6b5c8d516912cd601b8b349a2f1fb46214cf39a2e2252639c2f100d11fb60c687ec80b71ab462f8bff00b62b225f4cb5525362b021b7c18d08c60dbca534bd5957a0f945f8436f8d4a0dba033c18d00cd2f2e7cd8e4103523d921b8c3a906e1) (ReplayFast.packedGroup 6 0xe340fa830690ef1b4c5e2833a860f03bc3db86310da60e3443b8307195d12862b787b70c52188ca7e80b300de01b4a98869a83b7076c93b40458b22163c0228db686c34f8419b42478d2e2ba4039826b06c101162c7804482e311e42684045984e22f425089731856593460f8c21048e2e3408781a501ae15cc27f8b4702e24ab429a854d008a00040198dd91ace25dc6d44b478d8a18a43a6964d0da2188c2de85fd0d2e2c8c2298551127616240098006848f22f44b98c2b183e12842b984ff0bfa59346108b47000f00046e98cbb048e001a212c0010066354c5a38424983f09a49814973894225ca45ecc1f186a15ac61582ad01ea22f40398b22986b18a43118c530d39307e4b9862918560ab49bb8ae900e64f8460f4c2b8c52188c34e49739a1215ca3dac0010b6e25cc4b7840712d510961239456853700046a98dd31ace33dc6998da904a2109414d4045808a1ed46914775800235346e78d2d196a343c23c8774985307cc9b9462fa5ea4e52123cd67048e35f215ac00107fa18bc36585292a820ad2610cc211a22352a022c045007e3342613c0010882110c6e64c23a7ea4bf2469c6230d7e15b44694c2182de05b469e40438086010467f4c1f8da616dc2de94dd19d130662bc8036982b012c101401d803a017c09d4be981ea013c9104bd5833e4c747d64bc5a5f62c8a5dccd5319ee069c0d68d332c2232ea5d9c1e7033d2e9e3358aaa974b4d745554ba19ed63e840d48e44950319ac3258b99245a2a025cec4d52bc12e6625e866d097251dc34e4b978a9e15242ec46b58736329ca6d86b4972b0744b0c4b8f9f063b440d68e2e971b07b4920467d8cfa58aa5bec915088e3cea5b7c02316bd2d8632390c896bf191c3259329276a1a7a3b3c7671f69066e31686330c4e066a599c1a91c5905ae0b58b3296a713d429643e79ca60f9c7ba41bd9a92070c0de8e7e969f1c5c1c18cb0968f32ec6a981a91a650d0e5a38345068637f477b81a91e0d2d1e59083471c563dfc0d48f50950318dc2468a80968b205459acd4714352cce0b0816f1e252c867868dff03523bf256dc72921e9071648a81b922d63dda0ddcadb03763a040e28f08837706ec0dc8e62962b12e48e6484b90964d4255ed3ab1a992acea4395bb062e47c2499d3b72b110a0e5598abd12663c2a00dc0210036007c14187bc961b1934335950301ee431257fc18d147921be8fb886e95e7012c0cf4acd9f423b8c0d38f6a95973bec0df8e74957b07040de8efa95673e4c79381b91eb92abe069960301a12aae34f933f0d392a8e74f8f27038a3d7249cc69d0d3e24c63348608923f227451e48e59cb23eec0d48f7a91a354fc23390c1098522b635d8b7c913b063453942e385c61232015c8ad033200aa437cfa51d923a3478b920310de3eaa434ccf32a1d21665cf83ab1619124e249821c902b3e447ad81a91c71204e1e38285212d1fa6579838489270fd4249961120111f9e1409224892723947c843f5a3563e42166c49305710ade15b9427054e0fd40154243858e3fd47ea82cd1d2908ee121823a889f189c8bb4243889e090a3bdcf050352380a3b3cf7703523952397c3f1238a1c3e09f813d00d65132244c4892a2d1c36644901c849b58f41268ad68dff4804aa5824289474d14251877b07191b561ef8fec8d9b53b435686af8df61aba35ac28b1261012e2bc804a82cb1c5cabf415d82ca0572153c2a7056e18da0d5ce3f03563d8a359c447018112b62568b568d5f1bdc5da40038082000a356d3b129da227430c46a59f3e06a472146a19eea198672981a91f65194677781a71ee918fe223843b207518665558b4c8c033b9c0d38f6e805f00bc0188ebc82bb05746ac81631d5917ae0b68d3885bf03d416f95028bc73e4c7ae81a71db5168e6908d41035232aa2adce3d1ec206a47cb4557888e1dba28fc55b227d122e2238556809715fc025404f81ea013c24541ab83563b72256c353173910d61a98ba2806b1bfc01a43e783563bba01ac6610069064e0c9872e867f3bbc7d981ad1ca50c8e351906082ab533c9708154818f031c56a431fa7aa3322124c1a71cb5012e00982f1002610d428f91fb006e15f419f83e70096092418f87ed0db2186461284eb0e1a1be46198b4d0b661a845c9431f849247ec3f686d90646586c18f4323a9ae1c345a28c15183213b42d986a1171909263008ab8809747ec5688c4f185a139c8ee86c30db2137c29884ad29a64ec40258c5f2be2225c3ea8b650252092419182131751139e5688c4f16ca31dc4078c0487cf00dc009857d086a147c8fd833f036e321427384730caa137c298941907ce12b41ae94ed20263d6480a8e9b087612ac26644e78bc62b7c62c85a309cd178e61b8b5117e22af44078c1e8a3f004c2be856f0ada147c2f185eb0c33586c30c431f96a60c7c5cc4619988e13ac3f48ba28c03586c56445eb989e317c5b282491755178e28f8c8518b231c42d1d5fb10821f545b992d11771147e6168c1b17da415442087d5169a4b445c94249a5a209243f344e791a22d82256d46928163c3a253c0b10166514462995a700460084037806d0d3e19a41118608886b1d5400943f18162580c05943e7a416127423590c700de429a1afcf871eaa06a4718434f9dae3e3c0d68e36867f1d543b381ed24b10c1e26b86490cda)) (q (ReplayFast.packedGroup 6 0x162425484ff25d22dec3b394c306660cac2f5891d122a2df445b8815173212fc49084cf103a20dc204855511ca47dc343877b11c201040e24137878a1624218835b026e0b7c058828b194e1ce41d09286826f0d6c0e892e90e722dec4418517026e1284826873b0e6e1d841d0866529c655d43bc8627050a1ad47ed85e9141110c621281d10e722dec2a888830a2e04dc25083a1209a1bd439d442b8c062a1a212d435016601ac0a9891c878b2a14114cc11190a1aa456f415183fa4ad207fc7170b1252a488f94cf0d8a03fca548229073e10c41cf822f2986043cadd8cc481ff162438b94a9223e1b140c3866d261656ec49d815101fe0f145438a75149a29b44fb835b08c651ac95a842524661f041ee8616878b4c2c21543c1964e0f141e08c6e8857445421546038d7e304a07fc18701fe2a141ad8739110644f482690e70de21cea0a8c001223e52a492081510d3e5374a2480190bd2145c6634151a952592c36840ffab760c3ca67911f2952054434f80ff29ba5124301876d026e006419d924111ae10aa0a8c0012b760c3c0e894a90e2e592c36889250aa2054419d46d1861e490400c8337026e4f82367c56510d6118c60046cba22a2492218c9f5149629ec2188a1a8d8b0004336864726ba0b84376938917325124985893a85870f4c05b82c32986230a35fcc8715c21aa60fe818b256918c631681192ae918a6000864d2a2214f4915442b8aa210aa311c28529c60e340ce95bb05de0bfe17982ff047d181e63a923d159d17f68e191d104721b7c36d888d12ea2754431923d12c116f60c587e1271615942318bea8b77062c3f0938b0aca118c5f88575180516e611c889b25462eda2dbcf451e8e11e470245ad83a20ad40ac85170b411546a6185508b5756e445845a180021c54656891d0e9250d436b8327179515464928cad0a73043cadd452983162312282c18f20e21aa41a444a180021c5c2ec91ea89131e2c4b342d7a1b6000407782d689070eb483d442b8856067c96d95bb045e0ddc4924435875228e2215cb7b286a2472212ca7514da5874526442399162a6a1fbc911195e181a061c0b329fa01b406142b180020ac2174ccb918a62dea130c261118d030ea1a80b101660ba401080c2877328f41dc8a2c86b71be453542dfaa22327a158d4fd05620b7a183cb7b159a50d40de42b596f650d415a42fb8192299215ac91d02ae555c0ac424780020a9c19641bd874206f211dc43516b907ce481823a83bf240c37f41a58c9a1b3a0a6c08b091104162418d54813b037421140618e0221c2029c717107900f637e8538806710f4215400799ba337a002d1c519790006003800107fa00cc6ed803d000a137c64c4005800200140038053196a027403080070d9614a400293d500020ff42db8db106665924605409d800e37543658529000a0004678850717ee018623c892b1b9d00ce003800107fa018404e8c990065018600285ad0b5611745914033800e00046ea844300a632d404e8dcf08f2038c268881d000e00046ea84430d9614a4002803300c220049ea810d1a1e525c6d8968d066636841288d6280c3001c6ea800119e2141c030409d820a0012030c6cb000e14a45fb4053800e50d466b803f1baa00143658529121a33c40b480010a0e4b8422180331b62314c1598d8900a6358c1279144808b267c20389d4800b001c35f87ed000a00f600385951bb9001601e8599007a1d4c04e8005008a01bc039800700020ff464c8d4d1baa05b4365852900c24fac99082b50ee90186003800119e2141c0a640458d8a1b4c36585b90b761afc1fb8575085d00160d280071b8e373c00083fd193235346ea816d088600f43a986cb0a521b1431486d10b6e188c9f58d0f1a3e15440ef850503e61a6c03080071a9a00140008033002601142c4968d2c9a12a447b908a83e7001c9f58d0f1a9a001434881f322b226644e38349137d07ce0038d4d000a00040198013008a1624b468c8f0952242c84541df9abe2fcc6228c492492310a0d2c001000e375401e8753013a1b2c29486290c4633c428381a50d36001c6e38dcf00020ff464c814d01de03d466b88d9157a12ac4d241a5800e37540008cf10a0e0ff464c86cb0a5259a40a6c5b9029a265c4d989bb19f226da0a6c0071ae24c7c55e40619382101c4cc4045800e36c2021c4d70b1100f66ee8007800e01842c7858d1645001e2c680070b4218a4311803d2d0e1a5a01ec6290c464cf2003c591008a1d5402284a10f6e15b431186bf0e5a001c4698c2b007a06949908b8d05f6549201ed3eb185617f402186230d7e1cb4b26803d18421edc6138b3904d610940ef92ef1959001e02286230d7e1cb42b6856f0942001c615964d029a2ecc9bd835b1772595c3da414d808a188c35f872d0ada15bc25080071856593401e81f3029a0c641c8819f036e00041fe8d5319ee4eec098414d8f6a0534b2b41f38c461afc5dc872c829b18a43118246800f1e1431186bf0e5a30acb2687b70c621b4c00381f303e20e343c08397029a0a6e9f0833a800f2d2c31186bf0e5a30acb268c230f6e1b4c14d839706765a4c00083fd2776001a14dcb4b0c461afc3968c2b2c9a18c436985b90b7a4b4c1c6830710da4f7c1ad829a8f0b1afc61586c50da21b4c36587850c461afc396964d0f6e18c43698877072e) (ReplayFast.packedGroup 6 0x1c5c323935d1732430438495e10dae18d418a87c88037163c0db81fd003615d407f83b5058606cc7d040ff83fa06dc1148d6f07aa48aca76835d141e3e3200dc00103fa00f429187170b1e06dc2c4866d01fe08a432684d900360a047ed8b990c6e4884236942505820ad4475928b033a045439340ff83fa06dc1da82b51f422e347cd409d80e6105201ec03d13ba00f407f857f12a200f44cf803d01fe1d4c2b9857b0afe15dc4d5809d139e05ac2ee83a100b635bc4e28993114e259a0b5c9ab0cd605ac6b783f113b225844c995eb108505ae1e6874d0aa222b204ec9cf13561184335809d0e064d743c5848903be1c2c1f88961135e275204ec16b12ce199c05c89c51172276202dc96120ce264a01ec0ff0af615fc2bb809d007a301c5268c010b7a062c42387a703fa120c5c4403d813a03fc2bf8a83000203fc04e87530ae615ec2bf85770e2a07f401e819f00b616dc586807587363d0202dc18b294a2f6a01ec03d0f1635bc11e403d83fa19ac01e870326ba077c03a81c3185e2c7463c8ad308c2199c05c85b300b60bdc2978d3a838707f40c592b506920dbc546403d95e219ac38a855b038631846178c7f175a2c7432f841f046207dcaed86b70079070e00081fd0b7a062c95a88470f4e0734550864d217e46dc31494cd2a163cfa0a9c1c31e41027607f87530af615fc2bb809d149619ac0a9819f26c60e6c6868d6f21b61154a61891c82a7000433581530c9a34346b790bf21b646dca6681591239054e2b981530f1608f638184f682a707f42b982731f36061c88a91ed0e4e4a2a04ec0010ea615ec2bf85770e2a02740cf8153047a2c346b783cd074a2e8211ec001033e19ac38a839b17962fa442e922082a707f40a985dd26c60e6c0e2cd6f0799054e0cf85730cd6158470c839907364c2c91e864d1a1a35bc11e869721b60c042fb8609086201cc0a98452813b1d4c2bd857f0cd615dc04e870326ba1e2c0ef82a90389077e000864d217e1a4c0ef8029004211c2154c1fd0e0615cc03a82739f360ad41cf85250a2e530c2d0409d80021d4c2b9857b0afe19ac2bb87150ab615840b5809d04e6193485f91b70c5253345a242738c821c2c2bd857f055211845058a2d13ea09cc53f42a994aa288c5008d8513d505ae6b784f6813b00042b081fd1c3215cc2ad866b0b46193468690bf071e0aa434b90db214246dc82394cd116e17dc0ac83f711de06ec23c823b0c3205ac9d88de71c3a242421c84530139168e2b081fd1c3215cc1cf930b02b216b48f68b8d12491586000866b0e2a2fa4910806f00da2e9a2adc35d0e2a19ac985862925ee4bec27b95190d3e09b45d3445387ee23bc05c84528a5f436ca7e952502ae23bc488845388f237946f181b91bcd01d6a54911f211e10b4037807508a60c1434f44f78cd61e2c88e83c90d920e7c98586228943000438a892e88ab067c65c82e929960e6a1b7c36f0b7910c62189193162e2c7c21c8b108863222c441885b227a16f458785e1163110ae4a8921f135510964c9887f130503fe07f84250aea277420789de884b03fc21289e1134227444e384ed08c6158411c889b103e2612212c0ff133e273c2fe89c4881f267c4e79119135510264ce8721110644f41f8c99f139e470c4e241a39346274c4eb81a313910fbe94e92af17ed03fe07f829d8af2004a015d38d005506ce6b783d481ff06cc54180ff03660a745258a7322320f162ba8a56853b2a140d9c0ff0b1e15d42b981b3053a05460a88d6f1906062c61e8b2707834e2c1b7d25509c50546641818b15ba0544607434983162aec0a88bee853b0b0c14e8c2d19de301214eccf5053a2fb2161c2c30e72220c826921f18590b0e67a818b157205445f641b38aea06cc1618c41190e16ec42387a709c635bc59542c3990a30442dd818b04720d24446840f247a1f42155ca4b14e6282c51e864106dd0a76616823d0316361c91e8b4c847b30b4619818b249106ce6428adf192a30442dd818b0692028442386d90f3e06cc8d340ff8ae6163c07f41378e72220c89e904d21ce0fbc39b40ff8b1219b407f864d09b2532c6b68fdb026e067c11e8589053a2a1420481c5838a29ca14ec00107a602dc14e8c5311860b0ca618b99164234940dc8d44853b178ca618282847b000432686ed247a48ec2ed845507320aac14e82350b4604cc3de41378002162433694cb060235b43268717034a0a0485f8b99003604dc68281872952533411e810f2616045429782270db253fc92083c1078a249453a8a6d297e28321e2c71f124a220c1ad913d209a56848738a068783249454241378002193438b801b0cda42fc14086ed2476176c154877909ea014c087852e81ff162427f80ff033e0e6c1e2813707e20f04204ca7514da235451f43c187822f6c63084f715a50fc639c8f6519722f2c7cd90232056409c44194c329fa11048268f2b1fe2357c1ee9146826f0e6c2158a850fa204dc441888d013244f43ce85bb2b062f721e2c66d0c8e569c5e543c183161b3c42390e1107e2f920e2ca7b1496068c5354137826e2f7406387cd1c1104de2dd8529047222342ad8f5f1c12464c23c8c0c81ff03fc09b839f19720fc45e5413781fe4c2c1e28137038a29d45268a6d08c613b42b082391136207c51741c5a61610940e242df83160f020e2c0010e2e))) (q (q (ReplayFast.packedGroup 6 0x298452b918f1086216c0cb81510cee0f24962828529c605520cbc0190ad602d4530918f047222349ae919314f505468a885f702a2178453f4151940a289c8ca8a68816b016c00c80b50ad6062c0fe85770af631bc0a888470f4e120c5db41558c964544a3f81e529c902d602d80190aee065c0c5858f02aa4e2c42387a721c2138c9b1839b068202d457741978aee1d4c0c5856b02aa4e2c42387a7032e138c6238b1318f635bc564419783164e2c42387a71086216c8a885f70bc207f4271848315de561c5da41558af630940c587e1108e1e9c0fe8483172504de0c583c0816b55ec57b405b826e320c09b80b500b600640aa856b031615d42dc815082ab0a745414151a7164a4c60e4137803202d40a8856b07d204dc35e41518032016c05a81370ad6054467a8887179105460968155009607441878cf518364a74441904d00022e4c38b864b02a21c1c33487870c6e117c2438873186643cc31d8b030f8600e20aaccf514ad054635795b1187219749b48b92826f15d402d41318472206a07fc18b0ac502d602d80190ad603fc6438c5b2cce0a742ba8a871882062c0fe918f108e1e7c3d3949316ea4aa400081d1053a2a1c64385751882062c38b830f21662a1c0fe8bbb075a073c05a920281ff00642b5967b0032016c642829d150a15ac2ba818b18b24a4c63d88470f4e30fc56f84e306822ca203ad2d1175d016e00c856b0026016cb3d80ff19062a0c0c58c6f0df2486a02dc0130ad6016c07f8c8301fe2a0c07f858908ce00040c58c6f03fa52fc59396291ade067c03a40ff81fe29cc1f492e318bd03fe07f812d83160ed406bc6a324cd016e00985890ad632546428013150a035c02d88470472438444691e5000219b456f834111da2ca41b68be681ff0d6c9098a6081af1b7462c405b8316016a04bd2550905016e94987e1189500f61db907c8037062c50e40198ae600642bb803d0032006c06b875313ba15fc290851500b626fc4cc898f0a0a252a02dc57b241619ac2bf80970e06177485585f50742082c8688d0d139e016c4a840d780321d4c01e85210a2a006400d857b241607dc4e280978af626ac2bf8951139e0fc44ec898309da210437e882e803300642b940298766259200cc01b0032277c21289dc8033006c00c89dd0b1e00a44ef8575081d00a64ef897f0052225439d8737074219944b382851ade55d201dc6fb130500a689583f08033000401e85210a2a148c00d858f003206642be857903da545c905803b005233941cf8adb1aee42fa014c197005610340148409012d00ee0f3815d03d607b40db84ff063234540aa80d713be21bc0ff81310f523bb47718ee91cba456c1d9803a812f27444e389ad18e62612014c1a313c100662c78187007a006c00c809701fe15d41ae89df104e04b46b780290d9a4032096c39f203d03fe01e858f0a42145429185890cda447c0a880ff0c9a4d5434b4097800200f400d8019223e163c0c387170a421454291838107061b5c37a812d0aea153ca3e835d023218dc5af80970d5a3c944a8412d87aa35bc0a840198002447ca54858f030e0d9c01e85210a2a148c00d827f0bb20064915813706760694a31812c834b00041b3827f030e52a488f85d9245604dc19d835126524d549ae87090aea277ca3e81c325ee1d8c41391430cb647d44b382c7052104de0008717284a1a7c6ae964b0ba60b849ae86972286583c2c4865b0a9e277c492813712a505363ad821c8033447c2918b8d0032177ca1292fb082e174c08c8696803715cc00d857f003615dc01e801b034a067c2bd858f0a460ad4000871516f632e40a6839b054e1d2c33b83a51599069601e801b0af6482c2c785210a2a148c33581f70ac207340d285fb03be1b2434b9581036608ba0e6c0010cd61764187874929c648ac0e69575258a189c22786972a4a4c3c14d41f78cd61c0c85585ef0bea1e2c93441df8cd6189c56d887c834b00043a481a4839b0c3c88f81c30d3e1a5c48d8647044a105c97d833a83874c3c00c81b38002447ca3e932902c906962508373046905ae5d5887f17b104b697d84168037006c01e816b025a06942b9858f1ade0a7429183d3150a2b341558af8834b04b40b5801b007a0a742c785732a22148c1ae8b3507e904b60b5858f007a04b42b9839b0a4632e2096c16b007a15cc38b829d0b1e148c09685750c622dec65c82e9016205345b78246825b16240968b7a82d70a742c7801b007a15cc291819f02d635bc1ea922b06ba2cd4249416b80020a7488f94a9033e1bcc01e85730a421454291858f0036533c0b5857528fa32fc117892106f60e7c92090b3254a2e5c0d2869f1986476c48d886f047e334c4718395171d0696000822f06fa4ca40f2867d228635848f682c7141505ae14e81518b1203fc0b5401b8ae606dc00d819f0b1e00f429181511ade0f4c1834151836e0e6c11a80b1016653f4011806f00da1a7c9aa8ba50cde0f4c05b85e2825b000433694352b4e2fa469584a48037006c2b9409d827a04fc013809c8037163c01e801b034a15d40a8402988524d743838417025a00a484741a58002148428a85230e2e163c0db85890cda32540d98d6f034a532c16f86d705ea2c7437a86650ff506ce0db858901fe0ad40b5c12d2952447c9aa84170d3e12c497d964b012e11dc55940ff8002) (ReplayFast.packedGroup 6 0x7de3a8856f223a4b14394911f0af651f40fb40c782520afc1c8880f25ca1e6c3cc87c70faa0f949688aed1752031c96242238faa4b4451041a1908621043e387d507ca4b444fe40ff857e0e444f480ff1082415207fc9e30faa4b444f240c78c9e1b9c0634075806e01d407f89cf006e01d407f87550ade15b40d0828d12a2264c0c782232c5e063c4cb846324ba20fa111c9a3137a5554af341a1834225544a48945088a250a0d0c993031e068441f83bd0fe2526c0eec99712b6118c92e88668343268c4de905312c503fe07f8a7301fe067c3aa856f0ada06840ee8bd903120ef43aa81fd1e860f4c2c68d6e83bb15b42b7875501fe06846818649177a2a9c1da81fd0142388c7d08cfb2b4d06865ee8c510f9a068414681dd2bc906866048ad503fa103207fc7550ade15b407f822303424a6c1498a3d031a0dac50a8cf325250dae0c687552536550c420884704721f543cf90e111360ea42ae874106d627ec35895cf2b92285a0d0c19f0526068451989e9031a4a4c1d48cb283430a4c0d086ef2a8506863aa829309d6068420488430b55102632481d10e5a279c38988110f8e19cc1f283fd09c227fc948866f06660b0c5bd4293946e29140c684630dde15920d0c9e71426203c51d86e50252028427591ad1086210442388110f8e1f543cf867325ca0ff40d04223948214a45328a4f2a12105c5328529149e542442390e10f3e210c3e38a412a9e27e20eec30b025207f41d393d081ff067c3aa958a80eb00dc2b7856d00ea03fc4e789511372267c275889f20aa25d43728983061249ba07fc0370ade088c07f8c0514e615bc3aa82bf03ba04a456881fd25ca1e643ea92d11755077644f8b6481ff00dc03a82230ade03fc525889f11222d0207fc0750ade1d5415f889f0ada03fc4fa8a1b014204a4372880f20aa210c420884710221f1c3ea879f0ce64b941fe81a125a228aa0d0d291034208341ef829281ff118c2758755057e227c0c580ff1086204420480a103ba19cc20f889116d1107e32490910dce031c25394411c1910264488a96844700dc2b7856d17ee00dc2b68c4f006e15bc3aa82bf0ada2984231818b0aca211c3cf8c8b158501d62b7856d00ea277a063d11f2952088a03ac755057e227c54281fd081231445b380c7025206d43cc87d500e91026204840f1686524c3cb913d0b75103e0c581fd2a12211c3cf9049081d10262048bf8882f33cc94d8a1c882b0c2c09493d0881b0e9c16942bf87260afa1c8c391296a103215fd4b50cae0a0492c94ff0e7e01b413182be881b4244206440fa9262a62206c5af25a5102653286a915890fde0c58afe87eb062c0c68a3687e32b4494d8b6485c74734154c2e70551000600082e287d300045cb43c180022d3a1dbc0010cf90e5600088d086f70004586419b8002066a15bc001056d0596000816486e7000468e436d8002356a1adc0011aad0d460008494869b000468543498002344a028c00100a10cc6000837285970004165432d80021212183c0010cb10c06000943885d30004a8142e18002332a16fc00117c50b1e0008ca88587000419642c180022afa151c00105450ad600088dc8557000448942a9800222ba153c00106610a9600082a48537000424c42918002123213fc0012c5109ce0008758848f0004910423d80025362118c00128ed08be000960e845300048a1420b800251fa0fbc0012b1907ae00094ac83cf0004a3c41e5800217620efc001286d046e000811a839f00049bf41178002045a0e6c0012661070e0008510836700043a141a58002432a0d1c0012165065e000853a82ab000485f40b5800214f2032c0010c6d013e00086d6806f163400cc037139e00dc4ee804f0afe00642b58037009e05542bd8577016a065c0324155809e00dc00c857b0afe15ac0aa89ab032f463c11c888d253905562bb8949134a26c4afd884104721f7c446919310c625f44da895b256215144b740658dba019205ac949134a26c44c683a708ca13b40c785330c22427a032c98b134e251c49a897a809f00dc4ee8019006e013c032956b0ad2271444a85750af210aa01ec58f0ad615f42ba803c80cb15ac4dc405b8df213b49bc8c570dbe1b6c441896f136a218c2a2895a809f00dc4ef403d8002192c2c4803d08ce51e4336919b09864d74027939900c900f6000864b0b122344336804f233500de02d8753006e320c00c805b006e02d42bf819f0aee15ac0aa8a731756317c01e8bd882ab297c0a8d585179902d602d857f006e320c02d8753006e29cc00c805b006e15dc2bd856b02a230b45d580b507921e2c2ee86f518be000414283c90cee1b7438584e902aa20c4416888525861c748c986390c161834307958d2c2e12bc243860716c505564678c7c816b00042bd8c2d0ad615dc0a8871522a22a042fb8c5f00021c540a180b5163602e463e870326ba07f42e795b51cc105466218c17173607f40a183ad02a22c241e492c9258905461d68701028641fc3d287a30f421f3c3ef888525560d348c98ac116aa151462640b5919e43b42f0403780b602d45ef805b02a205542bb803682ab054405a805b003215ac2bb857b02aa065c8c78699108e18448708a2d20ba28f20cbca51146a36645114155946e28940c68d6882a3016c2bf805b0ea6000405a805b0e2a00642b5857b0aee)) (q (ReplayFast.packedGroup 6 0x1c420fbc1d10f72013a04bc3271436025c5b881f7166e10ac237897503120bdc39586e916ae2d94ab78975064e286c0fb8271166d0bde0fb8b37064e286c4ba8189012e2dc4215846f16ca16042b78b571682542442390e104e355ec59841f781062dc404bc975012e07dc5b9409796ca25d40258a1b03fa062c2bb8b31012e2d720fbc3bf16c9020e4ba804b085611bc0418b73057e2a5c1388ae70f1607dc35d872a84e3012c50d8b65031611bc9a68b57076209c417b951d0af62d320d0c591034110ae8a0875516ca2dc44ba83bf809604b450d4327809625d218dc66905571d541b541ff8b3a406a0efc6e90fd9074e1da8b7e82e33e846408f6a82df031c15580cc82b7111c2e640e984960d1c228407b888e05bc3b5404d864e013a00ec04b12cd002680181df00123c7402485530b2200d2007c11503a648fa004d003001216347fe400981d24004223807b1d2a002418d8f8902b6400c01a804d003a3fe427f8537001e4f32074c58b200501ee18d9003008e0682004c31b1f12039c801815f02b6364c6c78ed5020603a471983bf03fe50243d487ab0f5e456c3c491550f0620249e39175001213a438083090dca1dc43b9882500f63a5402380350aa6142c220817080f741d4309943b00f611d423d90d7014503a680180e903bf162c80040e99daa0c6c7c480e702b6400c6ca8553088e03a47ab81df006a3a540268ff911ce34c2074c5531daa040c073815b28a6069c3d491592812456c29a85371fee03a47fc431b8b22400a074d40724163a5407484a92841056e0fc815b124e33045c68ff082b707e40ad8049006a400a097c1030a360c6c09744299a4e3c8a211cf710b323de2114c6490451108627290c4883f05041bb94f8882f0f5408c82ec881b40845c59024803300642d8405b937a26c402d89b288131064011939087cb19dc3a643e38416067200ac57700290d8612e8360857f236c15f43c387261d5488282be80af10ec23c87fd00ad00de2c8858b006d045e08b815880c752cc3eb8062877b0f541c443b98dbe1c7c441904d25450e461a986df282a0f8c30592310ff10dee22f8348818f48b406380d286df0bc49a9856f09be186c373853129f61a7c334944b08b2008c304806d214d0dae17886490e264d4c882856f0c361b9c11e853086c34c9442742eb8096306444f829c85a707ac1e74295831a3de2149c0dd09561082111c7cd132a14a45ee41a18b1600d20c7c25f0cf105460e894ba828719340aa4121aa4a592c1b040ff8b661b8c030407587720ef41e18a3c80d335bc0f584b321dd00d601a8069139d00d601a857f00e9031e048806480eb00dc2b7803500d215b44ef89b90afa00ec4cf82eb135501a601a8c19006a012c44f8036806b01a44e78069006e15bc602806914e601a401b80750ea200d40cf80c701fe06241d381fd05a610541f840ff806a01a45ec40c78ea215b40a84069806e15bc034899f00d2254401b8075006a01a42b7856d018e063c07f40c780d200d44c94069806e1c4c2b780750ea200d432481dd033e01a452587510ade2efc5b687972abe04845bd4069806e1c4c2b780750ea200d432481dd033e15b4111818d00d213acaa180671086211c67987c70f3e4384aa781a12a86211c870879f108620440c684630c9219ac38981fd2abe1fac7a4850704de18447a2847d00ca1314a7b845910bd01a62b681430aee2db43cb955f024207f40c692b50ada031c0348422818f1d4494d80c68447088c51e8751031607f4a8492b5108e1e7ca498b3725362aa2111c5770ea215bc2b68a37031607f495a8aa50b1a15ec6b78bc306de2bd20eec66b06f6569a0c7d5552a6e414c42390e1031e1d440ee929b2a9a25a20eec18f2a9a256207fc98d074e063c3a8857701fe4a6c0ee41a193ca4a6c50841438aee28945bb8a5c818f15b41ae84ad16f101a64608066806b00dc03a87510ade15b415f839103ee15dc03480c712ce266c4d9895f12e2260413882f70f8a00d44e585d51399031e15f8391018e297c52489f1143228a450383e50fae4b42063c2bf0c9219acad383910342031c59f8b8504462fea063c2bf072206840fe8143018e2a745638223a5a24b64958414383fa2a545978ae516b60bdc05081431bf61bac70a41a195822fd45aa8b9b1612310c1f292b10fb61f02034c03700ea07dc3a8856d0ade0afc1c8806912ce06844a48945127a24fc4a0827105ee00d43e2894f0baa25320d0c03700ea01a42bb87510ada15bc15f839101fe13ac0d0896b12f2266437292b100c24a043ee41a1806e15b42b780750ea20afc1c8857700d207dc4b380ff09d60684111827105ee1f144c1864505ee09c401a91ad108621043e387df052a4ac410689c10bae270a111c95912ba4ac43f190548343255c82a88430af61f3c955896c81ff265c4b7897d136213b495887e3235901a601b80750ea215bc15f857703ee15b41c8829306d603fc0348a150446291c42095fb0af6290a034c4eb00d206848d6406980d227ea1b5ca03148a27b452e84ed00d10a4e2bb8751057e0e440c581fd05260dac95a840929261e643cb87d5227a4b443f08b8288132cb459e8097812e1f821b5c18b06d6211ca8487e115590dae0fe818b0f3e1e9ca498a9109062a4a149c1fd03162b0c95a8b3b17e62e043f087e32561) (ReplayFast.packedGroup 6 0x644ef804b033e14a400d839903423d8a00dc01913be012c0cf8529002215bc3aa836b0cda19bc22983d3016e3da200cc9df002216fc00c84df003615bc3aa836b0a620dbca4a840929f5006e2df80110e2e006400d84df073e026c03f8edf18b204a4b208d0116a1006e26f803d0a31006638b80110502079c1468c59009616fc37084730786137c04d807f192a18ec38e8883227a006400d950f16a1006631d871d111a1e74444880309d604a4906850d080a154c00c81f9036a06bc03e80a71dd9026e62c96671a02233203fd2ed27aa0062008c07f17ee00445e881ef042a081c5cf83090452316c31e84630dc60d4c670922f1116222444788110faa1d9418e93a1041a11fc04c82812b660bd417e8859137a06b41f0407f8136101c2758011040e01fc4ca804b11be088caa4882480ff026c203846303de081c140809f1086210411c8803111a01fc91780a313c1027e0f7809b08c613ac1039509013e048c02589de82470a04203863d12a2237c9068829150e028e1c986572395027e0c589de813713ac00881ef040e2f0438b82811346012c527818b0136463c2b3837b17e1026e423879f2925004610a820702461714092882500222fe44d1807f89d6237a008c125104a203410a81230b8a081c108820f0b8200c418581ef051a1b8c231801109d64ae446f81690a1611f4071844b116a1da48aa93ed014601fca4e401188c6245c4de804b031a4ae404f8a6508fa026c22492450fe208e4ae5938b09de13c42ac8010824b049410381b1227a550c4ef41b1a11244f45fc89a324721874abe412384261874091913d03622fe4abe89a28363048cb108125a11244f44de804b2992365a091c21304f209ec308820706160854371884d0f2e1f4c11b85cb0fca4afc20183ff137a245c025818d14ca0c8418e8125024609643ab81b10eb9084e10984eb18b1084e1098207109a08dc95f89bd2b961fcc91c42378fa60c2c5fc928f1345084e10390892472268c1039089247258844de41ef982216fc0f78237040e094c109962084a707bc10385bf046e094c4b141ef840e1b8c14789bd1346258c10981ef10aa1f64a80428f8096081c6088253158a08a453280a118b6062c0fe922284a7012c407840f13f108ce11987bf086d085662c8c11040e437c429882b080e13ac46f89de840f081c5a1401b8096006a0b4c4eb080e143c0b4850a840f18f45ac840708c623d447c85b320aa12447ca96211086210411c85f704a6112c4088803111a11f495c850f098a038c0b487690f66081c3fa865b042a464c5ba42158eaa192434b4207840e0a3c10a444585ee260a114c89f01ff03fc02589b881ff03fc11483c3088a2fdc6278ac3137211c40fe8a6088e34ad40c58a60888b1d548ee856f0dce14642c44229937211c432480ff189e1d541e1835d095a1114337822906d6569c2ba91b7027a0684a6694ee888b1d541ea848317ee0dac1b794950889120e5858ac30cca1aaa238cc5901ff313c238874f01fe11ee0d091fa81ff0e4c389866b0c9215dc1b5835d095a2fdc0ee857f01fe06844258e3706ee02847ac818b13d911d6a9294ea81ff25444b789b512fa03fc4d844718e9e06849b2446fa5a6163c399446d88aa4f5401a436d8c920db4078869c82b3530c92b815902ae1b04296852b004e01cc927446191fa224a22ac2f125d9114e52d8a7714ca28744348a4085c3068499542c1a52615942318bf681e303c41704085889e0214b1f42bb8cd60b020f9c66f298a0c3c0e882850e2e19340a182fd210e0aec10c81f3047a03ac027890f05d9114636f8641241d0f6681883d9203511162b784df0eaa4d4c1b5836f000a1b0c3169489071910e61f18aaa858348aca8881d10e2a19340fbc20b0581011e02381f68343011c0d04019808e006201bc047006d00d602380348057011c0154085808e0212218c04716a50ade02382b6823f011c08f4411808e1372181c04706050ad602382b480a7011c029440b808e324a1f1c0470f750e560239416864f011c3d84273808e1eb2135c0470f29098e02384f88367011c0d94261808e1e1a11ec0470ef907ce02387788387011c3bb4197808e13d203bc04700ed04868178fb281271d4c26f8093071e19ac32587150d3a1a5c135812101f20c146ba83c9258a079c2ee81d503b251bc923826105e5048618781d10e2a04840cb812101260e3c9be830f008e19ac325869708ba1a741358715047a4cbc0e185dd0b161824251849b0ba24c8c23b41c38cd6192c34b845d0d3a1c541e495250abe15ac24d874903850486023937d0031024e023830f03a2192c33587150242024c2c2870504e61e4c27d83e2824319ac30d4093808e0c3ca4f866b0c96024c99c9511071607cca9281210c6a4f84193833704c60c1426e9383261e1a5a049c0930e2a19ac325820b03a21d2416040938cd621f496080931fb21b1c9c685dd24560c3ca4f8715072a161c2054395812648ac9c8938d061e192c1ca840b808e0484a92841127c210cc19c840b1a7d017e269858880bb095ca9083771949012624b8588808f011c02f805d0862080a023c04708624672023c4311176011c0248141086222ec02480470b1e2472218c2eb116510ae335806481d3058407443bf89561e32193c5ff0ce10bde1a98096815f03dc057427189d6)))) (q (q (q (ReplayFast.packedGroup 6 0x67cacc40e188e62e5407081f901de03840fc958901c207e466a8b95276e1ba4b0c40efa99e03a639782b881cb2e5422a85b081c3038404c8fb901ca2e540ef831e81cb3ee407080e5172a012c050847305e247eca79841d15ae478c07f40e5972a2bca071c1d5062103862398ced1f7102cea2894fd0166569c34f806f00da24c206fc19f052903369ab953d0d3d031634582ca814f058409740a58e2a0772051c2cf2a4101ce1ba8072813b19fc19640578982015a028c3cb00a102461d78390811f167c03e407b896a0392039c383023d016618382e880af03bc1634055854a0d42028c1d92581010691283728067247c1fb818917b100b619a813b004a592c05140218c8e08c4ab8400d9a5e00b465b8db3143e353c38b871300aa43fc0104001800200cc0e6800d005b16746ef400d8002506401682ad006607346c5800d1b760f746a74033801a0004a0c804b24563062016c001005a36cc0e6402d80020034a0c92eb1831003600081f5001900861958d651b15003685681cc800300340fa800103c23d2c0ab800d009632741958f5907b63da2006c157073a00b40008157193a00341958f591e960f7c7aa80ef05b6032c0108904805b00040ab8c9d001a0cac7ac83331e9e0c647078f4b1a5e49dc781815f00823d4c0198f7500a2015c254802d09723dc2016c02d087611047b78f6d0a8606d2016c25101be00b402c871b104602842644057840a3c0c1a382511e96037c0af804100e63dc402b843b08823dbc7b68543241501ce2d48f7880673c0c7a9834704a2383c7a580df02be010401980731ee2473416283590c3d01ce1028251088e015e1198541058a436c7aa40339c1e3d2c06f8f030952029403d400d8002383c7a580df193a055c93b8f03005a015c011801f0122023c8f98139027a3d64039817d09fe3dd400680a7013a49dc781815f00822abc0628f710aae00cc29a842d1edd03160208d2f00663dbca2c842f0a6a19d42f3876f00ca110c2478f6c814f055c0008057003e47cc7ac80211e9624141ef835e801b092c12882551ea63d3c0068f5480af00047078f4b01be055c93b8f03005a015c8f98139027a3d64035817d09fe03340658f75013a092c12a8f5305b63d5204ec03300f712fc7b740578002015c7b694551ee23d2c0e38f75088e055c08080271c1e037c69792771e06057c016807b095212fc2608f6f0a6e029c122809d09fe04cc9e68363028a3d6412a835e813b04fc04e8073268a140a053c4470082132c019847309fe027203dc00100ae3db47a581c71eea055c08880271c1e037c69792771e0600b406680a700de01ac09f84ff0a4e00cc0dc8f6e80af0004a2a8f711e96071c7ba844702ae383c06f92771e0600b423c805700f6029ca4b881c80af12a425f8f6f0a6e015a053c0010e7a03341af92f904aa3d6203dcf711eea111c268400182ae031464e968f018a541c65b8c9d02b6055c00086250c4e07bc0718caf06be03a46b9816f00f6014429f858880f732dc0b78255195e038493b81ad008219842d88725036206bc018807b0f7e029c1ea41b9834650320d8c6250c420ccc151839e81d3031465b81f081c715d425f80c52a0e07bc0ab9277035a135c6b9857b095207ec0718537038e1982071c43b018a055c93b81ad02c2041c64e815b0742081c0dc818b1c42246407180e90362083c8454207887629bc53381470f1e201ca1e842707d60fb48fe88f083f73ea40d48e4a800307bc00041f1869a3352053c2c505ca0d5c0d840018002031465b8c9d02b6055c17180a702df1d1c3a480510b61029e0628cb702b6029c1548b14814f0314a83800102b632bc1af815724ee35cc0f88661088e09540d68107195e03844748cb707aa0b9417381b102de01941a3806f03f603a40538535097507ee01683df1c41029e0b0810701d2029c68c41f1818a071a000c0c5196e32740ad81ef0af600020f7c1f502b5000600083d70521071e2ca8cd4836b05f428e40c582b6055c07681790189056e0ab815b03e249da0adc1ef036a055c0f086a5038e19840fd950702b60f6c71041fb84be4c0a0e3c1b503de055c0e3832b04be46820e3c1b503de07840ab8cb7029205f412e82db03f64dd41578139040e08ba0adc157036a07bc0e381e12a0e083c0d6810701ca1a94391878902c201040ad8d730d2a07840a4420f84a209540d7800d06bd07860f0815683df055c64e80ed02f230540f781b50e1a0b6c1b041ef82ae327407681b504be10fc858940500960cbc97f41b582ae06d40f0c17903c106d60f781b5040f3064237829c83df055c0da8c9d0656541c19981af04a20c6493b80e5035a0d0c0838790836b055c0da939b06ba039402581db966a541a0dac1b502ad071e818815719aa02dc0da831906660cac7e8901b03b63cf41a2901b04a2041c0e38790836b05e40768c1483632ccc7c041af9efa06a471441ad9c0206a478a41698b3a095a0abc2570b3a33220a2c1f901de06dc0728caf281e0b7497784bf0a260d22092d2f90405048e21d8292816f068481640a7820e01040dc80e70289028e189833680ef05e403b409f83ca0f4204dc157123901fe6298655015611ac01180f5055a48940e783b70ae2127487c8418807b00f44eb402b910200aa03ec5a5006900f600c89d2803732348fd8c948033) (ReplayFast.packedGroup 6 0xc241a9806312be236c1c9828124b2266ca7f835d080e106c808406385e2313c031885112ce101c33782ab133502863aa80b301fa028413a875501662e542b68c4f2bda053c6028c77019a1fbca428baa819b12044e740b38096273a050c0a100962642050c14f0eaa2e5417095ed0ada26445538bbd0142313c5eb84070eaa19240598e492b3e1074a4a80cc82a713ac230415193b2264c4dc85b50dee09c20a7c75508f5020e041813b912201d208fd443199e047a089c3b50869011602289b882170e3c05b4105a3da000207ec31907e10126024852c81f7012c22240f7920240141ee8fe281e324b40df8152812b0c3c78f40858ada11b2026c1d1009901dea5494dc80e7062444e405b97c231545b583a703121052028c05117ae062453840518316063451d40438cf61a14032402d8e2e02340cc809502320f5406282ec80570144016802b008501462cc830f00ee01ccb1f845b00b603ec0428f1f00a20cda02dc07700e61664b1f845b05120a04145937d005a00ac0e3830f03a21c5c8dc92f7081609b419e82252a661744384804f032e00d4175959b00b501de18787e880a3099c03b402d8ea615fc01680f100a2043c3a48bd480a300b4028874924550146016830f06724bdca4f80f119b20144381824101263284a8c874903420a64a90896681e300b41878749070d0146187805105923c7a016c717061e0744027802d04d609cc7d680b703a219ac34481f6805b1c5c0e8830f009e19ac04983f3005a0f2c9158fad24d64e343a682a709fa189c3479282805b1c5c0e8830f009e00ac016862725660e2a057c22502a100b601581d10e2e00b40578175060102be0e8809303421c5c187804f005619ac38b84d70bf60b8c8da859b0782049c0a1828b015e32740a08950805b1c5c0e8830f009e00ac2ef811307f2049c03987530b3646e2015c577005a0c3c07e838b00561c5c07881cf296e56bc10f80f708224c7a078c0f1005a0c3c07e838b1f5a00ac31581050bbe043c0f981d6820b4ecc1b1402d80560c3c078810b027600b419b815127c209b4ae3402d81e2042c09d830f01fa0e2c01594911f5a0f5408c8717005a4a9485282ed036a0f8a016cfad07aa046418781d1020a21e41768327036a4f84016413b8e2e03f40e7830f07163eb408c83d500ca524409d81bd03b60542085c30f01fa1fa2078c30f01fa1fa438b80fd0d121a5433f830f1f5a00ac07883e3037a440a07ec579050a0f542bc802b061e49ac1f18bd5021e0644132833880e70c3c07e81b51ae901c62e3896680570c3c0e8807100d61664085863505160a2413082630e0e05f40a7802b02a235d4b1f930f035e05ec0bf8072835f0a040d8402b861e0744130870705160a241318285050218d401581dd066e06bc0dc41dd8e0e18d4035807103a24bfca8c81b9ac7e4c3c0bfc54b07f505f608582850502166403581c703ba06e40bd817f2a321f9c01a952102f906e60858285061e0a042cc85df066e05e40dc41dda22e042e18787e92bfe0c3c1c5859900e21c5ca7a815103b619bca4882ed0d1a073c105911f0215076e187838b1f5a074438b82d904124294a998707044a046c0f941d78fd20f520e3c59f0b5240b20dec25f04b60cda0dcc1af237106d6134881883630c3c19b83c7035e075c1c5830f066e06bc2ef963f04ce0f8c0bc91b8835f03f49b341ad839a24720c7c39b016d00a64b380290756261a0bed38d298a0c3c4b395692a26090a0b8c1bd02e105be93b82b880eb012c03a8a83014f20ec5358cf5078901d60d0809700960bc453084eb014e00cc51e80750541029e02583c302de0bc40be8755009627d4530809723f6029c53d945d0456232a0bec04b276e4ebc9ea870f03b505be0258a4b0eaa00ba0b0cb352a7504960bf812482bf19ac155415b81da1674025820301f653cca2e94eb09aa1a7c227846908f61822076c0ed0b3a012ca79945d072a0494a758145027e00240d0902d0fee2ac209fc1a1199103b62ce812501da04fc0a2c1a1203503b6025859d2c12080c076814482af06847bc414583424e6c263413f80962cd209dc6211a3504960258124827301b40c741339f9a401a088d0b723e604441c3412f8afe067a016d44f0059049e38a842a823f4b84a21865515b100460088c0c80b7016c4dd40ff806a16c2077c1ab2886337a074d5bb011a52a4087843081c30e6c049839e81b713b445240ad8bea52ac2f840a7814e02b466a407f8556458ca4a807e815b029c5ca88db01d1029e32a873111b62e541bb80a72c2251a497c821c814f2e54499403f972a012c07f8c4f07ea587a017cb95009647ec389847301c2195c398872b07261ba4056811f039a0ab4159802f007e486407994f32a52276c101841d02e6313c1fa8e7d1eaa3d3c7b68eb91eb23dd478180db0886029a01fc0ef1f7100be07086570e62047c15982ad0e262e5402581cd015a03bc39586e9051a11cc8fd812f1d8e3a2c7c3802f1efa049c094803f01b6093c0998fa32a7a4cec2d84133880e100410b412f81c2195c08f80ad0e561ba42398b95009647eca7989db2b39047e07086570e620e4c5ca804b033e3324056c0e10cae1cac3748473172a4f5405640ef81c2195c39586e908e62e540fc80ef015b4edc09f813d00d602b2077c0e10cae1cc41c98b950096)) (q (ReplayFast.packedGroup 6 0x5740518cdb15f60cfc97c81c1088e0d3c763836504aa22fa078c0050af200dc01e859d0b32033437980e50b2a15dc2ba810503a2010c087811b24961bd462782970cc60ed40b380f08087067c18786f303a2068c337828529520674a6695bb01c60bbc02182ed24824d840de823e820b0d749d881051f1e3c8c08781bf2b7603da082c35d2762401c7c7834f24824c6c68340f1800a320a066c54d0e8a045493b88a119b656ec25580cc81cb0014072803d0b3216742bb8575006e15e408280f701e205040e4854d24ee12dc08984ab0c023ea2089c00516022c1458380d78316035a078c0050af200dc01e859d0aea041407b80e50b3215dc0c3819f01e2153493b874507d2228466d84ab16022c14583832315c503c60028579007a167401b8575020a03c2072c005007a16742ba80370af2041407280f781ee067c06680fd883e3292066d277019903de74581411cfa49dc12440e5800a15d401b8579020a00f42ce8577017203940c38189031605046188c2f178e4a841f488952b862d22072c0050af200dc2ba8105007a16742bb80e524ee03da072c005006e00f42ce95a3000a00dc2bc803d0b3a15d4082857701ca03de1ea8ca481cb067c3a280e481e303c465240f58de60032078c5770af20f52076c0f5055a1a0402040e58762028a071c6810d16082a06fc001028103363a28a8e814b037425585f90329023e0028579150500f60028575006e15e401e808f016e033400780a481b30014a8540cd816e490406689232b1214e449240cda6361d1449240a5a482038a047c57914e600142bc803d033e1bcc0c38a83010315dc2ba8579224602048738761047222344319193014a01d40e8830f0346023a052c57914f5023e2a295bf13e5020652d84650aca08e4446926310c6464c50e89f90a8a29f201ec005014a023c01b8f3d019a001429a8579014a00dc0478f3d1ef2041c0008eab010215dc7dc80d9278e1e3c3bf80bb058a0f5481883b3007903367bc81070a6a166c2cb90430d664112052c005011e00dc050c001098d023e0028579006e05bc2bb800502e603b41f4803f07a240c2042c753016d020e3a9807c80ff0bdc577407d800a063a031c005073202da02dc90101ee0f6c36a404587a2232201fc34b14f20e9c0e9403d8762537a017c3a11f7258e41ed93e12035006e0e8922b03665442008c0f11e123a040e58f8c800b0684008875523f600bc00d8655220a47142bf859b29e65174002811f055a24e200dc02f0b2e00bc3aa8b9505e24f548fd801b007a54a4a79841d007e0284114403f805e004401e945d29e61d545ca801b12a2025c8fd87130aee15ec2cd89c50c9219acaf1884b1272264c1cb83a105ea0b7c17e830b08be259caf482770fde1fc43e7823905a242744d4403d8afe0042017c02f007a00443aa8649014900f60af8010805f1d548fd8011005e00f432a91dd220a471435d857f223e490426d862b0e9900f6008857f0af604bc88f947d0c9219ac0b295e2805f0bc401e802f0eaa006c00891fb0e2600fca9e85930afe15dc2bd89510c92212c171804526e60502022c05b008a53a202dc01b1371011600d8755172a111201fc7550036004438985b10afe15dc4a8866b109600fc1b68177028100fe008855f08ba217a01ec75523f64714298402f85e2006c0088755172a15fc4a880e5273604f400f94551239006e00887550cd60aac0d0802f180a00440d08085009619ac3aa884b2bc64904155802f0c920bc48fd959f007e029466a804b27aa165c77283e70a0e292c0c58eb880331a7499e807c80230bc4008801b010a018c3aa8019008a00f44ba805b11b6264c1d4831b1ade05444b3405b810a00640a7807e808b00642b782f10eaa04a200cc0190eaa02da00cc2f1002202140318019008a26e402583f500ea03345e74045810a00640a782f110ca004403184eb008a25d44c983a90616044c4c9404580c60214008803d8276025a00cc019133e018c178822900220214041401980c60bc41148011010a020c0a789d5010a0bc404b82290726101c00c884322de41944b0401985e2018c82a822880230214031814f0eaa004400c856d0325006600c803d009629f40fe805a80230214031814f0eaa0bc400c8c59007a2dac02582bf14fa062ca49879700fe44f4a8480108037021403187550e32023c07e86e90036037c07e86e9011e053c3aa84df2a7a011481b40df80c603f437480df0452021409d8085012d037e07e86e9011e021403187550e32006c06f89930096067cae0808500ea018a06fc755011e03f437480df025300fc4dc40df8eaa018c042808f01fa1c64374801b0db2037c4ba830b09d60ea4089c03b0d71006e00c801a81bf012c06f40fd811e1fb2042c7550109033641f87f30581018e3aa8063010b06845ca407f85e21d54389807e80c7018c0a787550e26273c17884e700ff44142b7836f00fe14c2031c7550cae160403182bf01fa053c04291050ade14c41a082ab06360ab41e994fb0d3e116449c942d28ba0872042c0cd01fa1d546b787552536021432b8581189e018c15f89cf022604a404b411387a6067c75d822302263b8a066c755019a273a07ec755011e273c26f80cd805e3012059d52b201d028622294e880c732140a787550142227c0258971139619241788c4f1302) (ReplayFast.packedGroup 6 0x11c67a8c5e814b2c4c0548c7114d6011c05292a0815329ac0548b130af6309409b8c5e815300241d0804701262f4c5d1830d1042317a052d0e318bd01a6034809318e229ac02380a517fe317c0989106814b0a1438b81e681270f24004406994d62f4c034857b18e101a683580468013024c3a9857f0e2a01a41f2800900f9024e2bf87530aee15ec2fd80a5012621848f692dd195902963a981a10bf600241d2903081271d4c2bb81b7014a00240cf408586ee02da017c749001315ec3a986c900124aec2bf802f0126538c042409383aa0532042c2850cee1c0c17f90f6805f00242bf86c925760a1433b857b0e064bdca4794e3272e0bca004c009005e0d7497b922b2a3100be0d087050ea615fc364857b01260214054800920362cd49159525005d02a63658170810b15fc2bd80850e061c140d0859725be53cc21980a880131d4c055800903420f62055c57f25ee068485887532c7102960b892df19d5021638280850ea602941e4857f15922e8c535922b075a02aa052c7490ea6021438286c90af615fc052809301762a244f79211156902ee3a98705245602ae1ae823b2019029605283b1075a2baa052ca050756289a049c0a523da0e32042c7030e0a02ac042809317fe2e8c58989c51b0a31aa042c28d00f20212055c0ab0ea60a341e480c30e0a2ffc0d08371138902ae364949f051a0012054c59d1a6d0296142922c811f06dc93b8ca4805f00bc818408987a209fc1ea4005800a0382009c0050025021e0028ca68103001464b404f800a11da026c0050735012600289dc808f00146374043800a2a0a01ec005135900de0028b26806300144fb4027800a0e62006c00501560ab40448ca6801704cc76e40038af215dc01e800d0016000c01382fb011e33d494e8883209a33f2013c00514ca313c67a8a62801700142bc800b033e1bcc0c3800d0aea294c0408a58800700142bc800b007a16742ca803709e6000c0188027033e4cd40f2835c804f001427985790016067c01e8595006e1674018933503ca14ac92085770aea009c08a8049030a1134002814906060e7a013d2410de6009a018d2410de6043ca148027833a038c0a44003800a13fc2bc800b223e52a40cf86f3001a00f42cc859d0b2a15dc01b853520523e64812816d088e039c2aa883510721e24404802709a2133c23980cd24a23ca4087800302964c740ce824506aa0e140169007047e0c9485b40278702147c187901d0222318a005c005004e003401e85990b3a165401b80011d163ebc7d98f4b088e002c78a854d014a3ea2005c005004e00f42ce80370b323ebc2ca8fb3088e000474580dd1e9615e4006853502c6002c6664027800a15e401b8001001a00f42cc859d0b2a15dc2ba80310086011c2a69277004e180431f8651009a39f475c84ab0a1214045298a5914b61a8c90e404d800a069c72d84ab14a629648eb84cc808f001429a8579006e00f42ca859d0b320034018804301ea000402780471eea1a8481481a7010e3bbc2a585472d1a013480b870f055a42f2027c0f51e063ca40d481a71c023ac4b468f2307be03b478d40479a52039c000804f1cfa011c005c005019202a48ad8789028e052c00581090df60ebc05e80bb26324b3453a40a9906a122a027c447020e0302021c0f51ae612dc812968d202a0f7c0768ffa806300142bc803701ea003401e85990b3a16542ba853509fe13cc013803108463cd481f8d73096e40946668d51088610f481990390a4e434c2a5804f034a179c0268399073e0c5415b40319a5213cc27f80010a6a010c2a5800509fe011c0d381a901ce00040188ea90d423ce4777902911e601343c7877f28060e7c15681211ffe0cc417c8527015240d2018c00501ce24a42238555199a20d47008e6d1e523ac48ad804d28060e7c15982ad1e323c6c01882f90aad011e0738f751ec63c0c223816d0aaa4f3400188350202040c3c48eb9029650ac1aa8f588087011c0218f6e808f18fc043816d008d021e7548f39077e40ea023c555199a20e473681231e65009e00085350a9a49dc30084b70876010c0d38eef004e396a021c43b1eea39f4013c16d0aaa048c41c400d83fa00142bc80370aea00f42ce8599008602fc98d800d010e13ec00f80270aee050407b8faf1e96153c2a6818b008e3ea42558b491722211461840bf800a021c021803d0b3a00dc0b4810d01bd021e0028043006e00040028043007a16642ce85770aea00dc2bc8087028203dc2a4854f0a9a49dc0e484b719be2324419809f073e0acc0fe8f4b1f52328c0c584ab1691021e0028043007a167401b857902d249dc0a04079800a0e7a021c00501e215e407282c5007a16642ce8595006e010c2a68745022a49dc66d819d2b76202c31f807901ee17e405f4043800a010c2bc819f007a16642ce85950aea00dc06a4043800a03c42bc819f0de6039401e859d0b2a15dc2ba803703a20fa418781a301d20414021808709f623fc6168005025a30ec60e865d02a5021e0cf819d2b76021c02e4043821e010a082c1d1249604d402140e9800a067c2ce8595006e233407480fc81e300142bc86f3030e039401e85990b3a16542bb8575006e03c423285650472226c08281d10086043c08d924b0dea56c4b3d4105819a067c06ac0fd033e14d498d948f2b761d6c06a810f1936))) (q (q (ReplayFast.packedGroup 6 0xa42cd83cd1ade01f2014c19f00d200c42c9802703a2045c0348005005232740e68074806316c427284df048e3352011c57b012615dc3a9866b01a2436c45480d300de01b40358023006210e201cc91d000900c638180ac803b1894018801c8057339c3af4029838a013200ec4b309a9006e0098026802f0a6c00b40138022006c1ae8037034207fa008c01b06ba00dc009804b0e2e0684001801d005200447c74029800a06ec0e695068023012c0d08011000a043cadd84288023001438b834f29e2073400883771d2d0076025939b222a53c200bd04b0b11002e4ba8071264a002a009c01b006e0d740a2802b003a006c4ba80130cde0bf41e380168027029401d8013005200f494f8895110a225c3ef8049130600e445186910d1e27648c9957113a900f6052803b0052004c94f88970fbe17dc01cc6650092260c22b809108a2276417a807f133d00ae00d8975000a00ac05280490772260a015c01b06ba00dc0a2401d80361c5c335857f012615ec3a985770c9a031c002896706ba00dc4ba8da71d3a02e44bd803d134e26a40318060802f006c0d0803706ba007400b802529b600acadd88128057012c014900a803b19342cc869a802f006c1ae8037009600ac0a181a105021a3c01c95b3002e204c06782b52869005e900801d00523f9400b8afd27b900e61ae8037056650cc24d80b3133d00ae14095af005600e41c480d72432016a01cc2812b5e52dc38b864d00aa1ffc2fb820d034200e410d820900a6073420b40538742006c02583c70026277c01d952d113245bc02485c913a900e614095af296e1c5c32680550ffe099c00d82272ae200e41c5805320ae03acae884170b8e004a01cc7170c9a52dc14095af00aa1ffc133801b044e55c42e18039078e07a400987630b8d00e614095af0c9a1c5c0e68763082d00ae1ae801b85021c5ca88838f1f5a042c326802b00ce56bca5b8219003634540e6807302861ffc11e8039013e2014ae8407385020e3c08c8fac80cf0a041c78fad2a220bf40f6803985020e3c7d680cd07a9009e054819f004e02dc01c8069015200140338283273601ca033c0a900cd01ce2c78cde80cf1d1c1e840518b4e06aa021c18102b500e601380c28067000c2c44005800a025c0198735018100ce51683091a8e00cc0218a850af600e44a8887b017a298201cc0430af602fc52b4005800a00ce0198a3c800b010c06087530af602dc52b838f017e190c0024033818200cc1b380388067019c021805100661c7c441913d145201cc51395fb0af6295a039c577006700cc0288043014e28c2028c04300ce0e8c186920700e62542019c06701b200140198653247a088483b895107fa014418683a300861c7c9038099031a2922028c0d9000a00cc4a89077008628849578883227a4224514888701b628c2019c0670176010c18683a306ce2544028863b00664822028c3670086014490340bb8176010c5d89193110644f484480db945225440c688170742002205dc06701b6010c8c9888321120d9c05d8a310446553205dc043025602ec51440db80862ec4acb8a7c80cf010c36e8a6100861b6c353836700ce2ec4538895100a2366a033c0db0d4e0364002907712a228b453980671495036e03180428133220c844905d0c22223c3b288832112222c40883a320ba5534137861d08fe02640d49111057903660608753051a0d9c03e407f8cd2581a01bd3b101f603643a980b7006e036c03f802681b30364a7680fb166a111409693b081b70bdc5c3407f966a19ac00480930af61d4c32581a117fa01fc8b98618806f15ec01b861880c71b7c04b40398ea6018a01bc0d90c82446439094ed110615dc89e95fb0475004e2bf8b2901b6259c025830f006e06dc38b8a8b0c862bbc0098039254a1c84b1a8b2481b7259c68a804a803b48ac00e40d7a71a48dc18b82b48033163c00c40d584d204e2066c02f05750036b08800c81930684ac440c18182010a05ac6f3270a043c07f868d0d0602d202bc1c304fd00c602b82d6800b001401840c38b3a02da060c951150a000c023883b14e502fe53985770f96011a05ec64313ea02fc3a980b7034202f205fc63b0c82293c53e84130b1102f61c781608177221c4a840a78072254203ac8fb1a862b2a01cc03902d602ec67a88870afa2f2201cc0bd107633d403a8047014e00e444a888523264a7443192af07de179460d80ab0cda119c0aa4039817e061c2be8c1b17264da43058615007102feab6857523ce2c0a05ecc4f14e64a74441904d00262eac9b486630b0630b205dc069033e1cd40d083d1007e00cc7b440ab800a0bac4b0400592c227d40028ad103161d4c00480b700fa0ddc0ab400593ea001405583b501ae313c94e8883209a535489a8ac70aea2ada055cc8513ea062c00290691589001600289f5153e2b7c37d8ad121c6485a041c04d03ca01e2002c577010606842bd800500121d4c4fa809302b202dc1bb807b898e4b7403d40058ea6001405b40a9809601a60348048814b1d4c4ef406980d210944ef406980d2029413e89930e2a00243a985770afe19dc1d089c512a2260c21082fd03d615ec8d98989045a036c4e740a5814a22ac00440a593be259c4c982770cca4dac4c14069810625844c989df07520da444a803b0e75011e4e28013015231c40528069184a) (ReplayFast.packedGroup 5 0x5c04e82cc802f0684a0c801900f201341878717001a021c00082eb000604641ea8041002e0ac4ae892f705862d8419d401985d6000401a800d00324b8432594430116049c00f923f283200140139275011200fc551401980020062013c00d0002012c0138389005e00e465c803d8e2e03cc08c80408073000401ac1a1035500be000802f00a208d2017c027001a0e2c18b933900960e243a383bd00ae046438b800528324b84020937100e9003631a8633006a00bc01c800d0c5a189c01e80f91f4d00f6000803d00f201341bc8285008a003431686271f4d011648d8304807b003401e800103561644006403d81e64892006c001001a00660d08cde801b00f401a862d0c660004026807906f20a241458019067601140588351001a338cb0385d1034224da022c0010087068412b4019807a013414286350c5a18cc313800125ee546402c801904ad00f601a802f0c6a18cc01cc01303d6002c1dd40358002002c01c803d00860a141bf83d50096025466f81830069010e00580390c5a189c00083cf050e0b5400c80ee807b18d4319801305a500e61ba83cf04fa0132017c001005e163c2ce88c8805f18b431380010342232480e802f28ba3e9c07c829f1aea0132017c0010342407446486350c5a18cc313820100b23322000c1a10001005e005864b002d00061759277005e000c005800501be00e4000859b0b3a1a7c2278033173a17b420b402f85d649dc002802f01bd005617581a1000a005400192df014100ee01f80448073000430240159bbe0052018d1152595004602489cf002200c441d8046806301a40088013007602aca5095b10aea26aa008c00b13bd0026175800924820042011c383033500462cc80b680130bac00285992922166c00492771249002600482eb0006004402f94b8802316642cd80c8800f012c0058033004e1c5c1c181e70cda135c0d083770096447c0038013299e0044b0480430b3a3e9c5af852b2c6210345fb4011804e1c5c1c181e70096004ca6781a107420014051939b021e008a003c02706ee030c008804b004e1c5ca4481a12a42001c0879525299a031405a4007800e42e464e402f82f253aa014c91b10ea1a7a011d5bb01f900560db816f035a3352005c57f000a15dc3a980290126004c01180150062002ca92809a801700c400a8029005e068401180130012024c2bb8715007218bc614890706b6020c66f800a80731d4c01880150052008c01c40318ea6002492080b6802b00a400987530126166ca79945d08ea2e9c01894a9223e0054a1140318ea600a4049857725be06842bd807b000900a62bb8753001219ac38a81a10e92)) (q (ReplayFast.packedGroup 4 0x30a001c00103b2003400080050012004c00585df06fa166c2ce830f00520cec00180f9008a0744337800d00261c5ca7182250c8e4d743b18065003a0bca005c0790185000e004800d0026000c03c80370342401a001c00d00260bac2cd859d0d3e00240028001061e0cec03b800305d6002c2ce8647230a1622004c59b0b3a00140068125061e00a49234005800205e40ec849f034216740028001001e0c42003c00b03420bac002800700020024087801b011d001e1e880090002008c379810f06ee0e040098015023252a40ce802d0416001c0de8647015d005604280008013003438b80010026005400492f725f651a4a9080a301020df419482eb000a215c00c91d90056023406584d70522006c06a911f0c8e0474997884901fe1a2c3428afb03820932004c2eb001a005c0008013002a177c1be8081009e074438b80190012000c00d8025023600cc384866d097a12fc01094dd219217ca00dd2d700010066002805d07d200c200bc00d002600542ef800101025064a34806b05d600148948ca4802b0d7401b8079200d003600082eb033d000617580150b1e006400680172a22002c000803a8033006c00640178b3a0052006c019001a005c0268087003e078c01e401f802e00042ce813e802f00040218019009a002c38b800d0002) (ReplayFast.packedGroup 0 0x11000e0034000800306ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28616 : (runProg 6 (evenMask 217) (s28616,get4 s28616 0) p28616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7681 u64 64),(R u1 Z4 1)⟩,⟨(R u112 Z793 112),Z4926,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1723,Z5678,Z1723,Z1723⟩,⟨(R u120 Z2698 120),(R Z6760 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),Z5050,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),(R Z5831 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2894 120),Z6935,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z387,(R (R (R Z4358 u60 60) u91 91) u124 124),Z387,Z387⟩,⟨(R u120 Z1221 120),(R Z5260 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2140,Z6186,Z2140,Z2140⟩,⟨(R u57 Z3015 57),Z7182,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,(R Z5444 u91 91),Z1485,Z1485⟩,⟨(R u111 Z2444 111),(R Z6454 u30 30),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3390,(R Z7419 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R (R Z7744 u30 30) u46 46),(R u65 Z29 65)⟩,⟨Z908,(R Z4954 u91 91),Z908,Z908⟩,⟨Z1787,(R Z5717 u109 109),Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z6789 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,(R Z3986 u78 78),Z248,Z248⟩,⟨Z1105,(R Z5100 u91 91),Z1105,Z1105⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u120 Z2911 120),(R (R Z6997 u30 30) u46 46),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z440,(R (R (R Z4638 u60 60) u109 109) u124 124),Z440,Z440⟩,⟨(R Z1313 u30 30),(R (R Z5300 u60 60) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2179,(R Z6256 u30 30),Z2179,Z2179⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7239,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4847 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1553,(R (R Z5473 u91 91) u109 109),Z1553,Z1553⟩,⟨(R u112 Z2492 112),(R Z6518 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3462,(R Z7460 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R Z7838 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),Z4978,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),Z5752,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z306,(R Z4130 u91 91),Z306,Z306⟩,⟨Z1127,(R Z5149 u109 109),Z1127,Z1127⟩,⟨(R u111 Z2023 111),Z6038,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2933 121),(R Z7072 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R (R Z4736 u78 78) u91 91),Z493,Z493⟩,⟨Z1343,(R (R Z5360 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u111 Z2222 111),(R Z6312 u30 30),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3243 111),(R Z7297 u30 30),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z711,(R Z4870 u78 78),Z711,Z711⟩,⟨Z1571,Z5531,Z1571,Z1571⟩,⟨Z2573,(R Z6626 u64 64),Z2573,Z2573⟩,⟨Z3527,(R Z7502 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z5018 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5794 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨(R u120 Z2072 120),Z6114,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2954 57),(R Z7141 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5389,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6382,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3333,(R Z7356 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R u111 Z740 111),(R Z4903 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5576,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2634,(R Z6710 u64 64),Z2634,Z2634⟩,⟨Z3577,(R Z7604 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R Z7696 u30 30) u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5686 u109 109),Z1734,Z1734⟩,⟨(R Z2716 u124 124),(R Z6769 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z5064,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,⟨(R u120 Z2899 120),Z6940,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4410 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5269 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2152,Z6206,Z2152,Z2152⟩,⟨(R (R Z3050 u91 91) u124 124),Z7191,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z602,(R Z4814 u78 78),Z602,Z602⟩,⟨Z1497,(R Z5452 u91 91),Z1497,Z1497⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z6478 u46 46),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3422,(R Z7433 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R (R Z7759 u30 30) u46 46),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4958 u91 91) u109 109),Z915,Z915⟩,⟨Z1799,Z5724,Z1799,Z1799⟩,⟨(R u117 Z2742 117),(R Z6802 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z254,(R Z4026 u78 78),Z254,Z254⟩,⟨Z1113,(R (R Z5112 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1977,(R Z5990 u30 30),Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R Z7027 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨Z1325,(R (R Z5311 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2183,Z6270,Z2183,Z2183⟩,⟨Z3204,(R (R Z7253 u30 30) u46 46),Z3204,Z3204⟩⟩,⟨⟨Z654,(R (R Z4851 u78 78) u109 109),Z654,Z654⟩,⟨(R u32 Z1557 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2497 112),(R Z6530 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3469,(R Z7470 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4994 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5759,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6862 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z327,Z4166,Z327,Z327⟩,⟨Z1135,(R (R Z5162 u60 60) u124 124),Z1135,Z1135⟩,⟨(R Z2052 u48 48),Z6054,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2938 121),(R Z7081 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R Z4741 u78 78),Z517,Z517⟩,⟨Z1358,(R Z5365 u109 109),Z1358,Z1358⟩,⟨(R u111 Z2228 111),Z6326,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u111 Z3256 111),Z7302,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z719,(R Z4875 u78 78),Z719,Z719⟩,⟨Z1594,(R (R Z5539 u60 60) u124 124),Z1594,Z1594⟩,⟨Z2582,Z6646,Z2582,Z2582⟩,⟨Z3534,Z7514,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z5024,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5806,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6909,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4282 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,Z5207,Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6134,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2978 121),(R Z7157 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4784 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),(R (R Z5405 u60 60) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2321 u47 47),Z6402,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3351,(R Z7366 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z745,Z4909,Z745,Z745⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6725,Z2647,Z2647⟩,⟨Z3589,(R Z7639 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7711 u64 64),(R u1 Z18 1)⟩,⟨Z879,(R Z4937 u91 91),Z879,Z879⟩,⟨Z1750,(R (R Z5706 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u53 Z2725 53),(R Z6778 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1088,(R Z5073 u91 91),Z1088,Z1088⟩,⟨Z1963,(R (R Z5867 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2903 120),(R Z6970 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z6226,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7196,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z619,(R (R Z4818 u78 78) u109 109),Z619,Z619⟩,⟨Z1533,(R (R Z5456 u91 91) u109 109),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6490 u64 64),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3428,(R Z7443 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R (R Z7793 u46 46) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,(R Z4965 u91 91),Z935,Z935⟩,⟨Z1815,(R Z5731 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z6825 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1118,Z5132,Z1118,Z1118⟩,⟨(R u111 Z2005 111),Z6006,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2922 57),(R Z7049 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z466,Z4706,Z466,Z466⟩,⟨Z1330,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1330,Z1330⟩,⟨Z2187,Z6286,Z2187,Z2187⟩,⟨Z3208,(R Z7264 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4859 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1561 32),(R (R (R Z5496 u60 60) u91 91) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2506 112),(R (R Z6554 u30 30) u46 46),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3475,(R Z7478 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),Z5003,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5767 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R Z6873 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,Z4186,Z332,Z332⟩,⟨Z1153,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1153,Z1153⟩,⟨(R (R Z2056 u48 48) u56 56),Z6074,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2942 121),(R Z7106 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨Z2239,Z6342,Z2239,Z2239⟩,⟨(R u112 Z3293 112),Z7323,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4881 u78 78) u109 109),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5550,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2602,Z6666,Z2602,Z2602⟩,⟨Z3550,(R (R Z7563 u46 46) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R Z5030 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u109 109),(R (R Z5815 u60 60) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2843 117),Z6917,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4303 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R Z5220 u91 91),Z1180,Z1180⟩,⟨(R u57 Z2102 57),(R Z6154 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2982 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4791 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R (R Z5415 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2391,Z6418,Z2391,Z2391⟩,⟨Z3357,(R Z7384 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u111 Z749 111),(R Z4913 u109 109),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1692 65),Z5662,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6737,Z2661,Z2661⟩,⟨Z3595,(R (R Z7651 u30 30) u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7728 u46 46),(R u65 Z23 65)⟩,⟨Z895,(R Z4944 u109 109),Z895,Z895⟩,⟨Z1762,Z5711,Z1762,Z1762⟩,⟨(R u53 Z2731 53),(R Z6783 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3884,Z228,Z228⟩,⟨(R Z1101 u30 30),Z5087,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u120 Z2907 120),Z6983,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4589 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5287 u109 109),Z1288,Z1288⟩,⟨Z2173,Z6242,Z2173,Z2173⟩,⟨Z3158,(R Z7211 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z639,(R Z4840 u78 78),Z639,Z639⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5464 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z6498,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3454,(R (R Z7449 u30 30) u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R Z7819 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,(R Z4971 u109 109),Z947,Z947⟩,⟨(R u4 Z1822 4),(R (R Z5744 u60 60) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z6838 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z301,(R (R Z4110 u60 60) u124 124),Z301,Z301⟩,⟨Z1123,(R (R Z5145 u60 60) u124 124),Z1123,Z1123⟩,⟨(R u111 Z2012 111),Z6022,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2929 57),(R Z7064 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4723 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,Z5339,Z1337,Z1337⟩,⟨(R Z2215 u47 47),Z6302,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7283 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z706,(R (R (R Z4865 u60 60) u78 78) u124 124),Z706,Z706⟩,⟨Z1566,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6586 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7485 u46 46) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),Z5010,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5787 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R Z6883 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1160,Z5182,Z1160,Z1160⟩,⟨(R u120 Z2066 120),(R Z6098 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4753 u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1418 u60 60),Z5381,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6362 u30 30),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3319,(R Z7349 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u111 Z735 111),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1611 32),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,(R Z6686 u64 64),Z2609,Z2609⟩,⟨Z3570,Z7580,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z175,Z3841,Z175,Z175⟩,⟨(R u53 Z1041 53),Z5042,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5826 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2848 117),Z6924,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4311,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1187 32),Z5233,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z7177,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4801 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1478,(R Z5421 u91 91),Z1478,Z1478⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z6434 u46 46),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3376,(R (R Z7394 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4920,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5671,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z6747 u64 64),Z2670,Z2670⟩,⟨Z3615,(R Z7672 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R Z7684 u46 46) u64 64),(R u1 Z5 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4927,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1724,Z5679,Z1724,Z1724⟩,⟨(R u120 Z2699 120),(R Z6763 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z192 1),Z3873,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),(R (R Z5054 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1951,(R (R (R Z5835 u60 60) u109 109) u124 124),Z1951,Z1951⟩,⟨(R u120 Z2895 120),(R Z6936 u30 30),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R Z5265 u60 60) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R Z7184 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,(R Z5445 u91 91),Z1487,Z1487⟩,⟨(R u111 Z2445 111),Z6458,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3413,(R Z7422 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R (R Z7747 u30 30) u64 64),(R u65 Z30 65)⟩,⟨Z911,(R Z4955 u91 91),Z911,Z911⟩,⟨Z1788,Z5719,Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z6792 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,(R Z3988 u78 78),Z249,Z249⟩,⟨Z1107,(R Z5101 u91 91),Z1107,Z1107⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z446,Z4674,Z446,Z446⟩,⟨(R Z1314 u30 30),Z5302,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7244 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4848 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2494 112),(R Z6520 u46 46),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3463,(R Z7464 u46 46),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R (R Z7839 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),Z4991,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5753 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R Z6852 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,Z4134,Z310,Z310⟩,⟨Z1128,(R (R Z5154 u60 60) u124 124),Z1128,Z1128⟩,⟨Z2026,Z6042,Z2026,Z2026⟩,⟨(R u121 Z2934 121),Z7073,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,(R Z4737 u78 78),Z512,Z512⟩,⟨Z1346,Z5362,Z1346,Z1346⟩,⟨Z2223,Z6314,Z2223,Z2223⟩,⟨Z3244,Z7298,Z3244,Z3244⟩⟩,⟨⟨Z713,(R Z4871 u78 78),Z713,Z713⟩,⟨Z1572,Z5532,Z1572,Z1572⟩,⟨Z2575,Z6630,Z2575,Z2575⟩,⟨Z3528,Z7503,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),Z5019,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5802,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),Z6906,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1169,Z5197,Z1169,Z1169⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6118,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z2955 57),(R Z7144 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4767 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5392 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6386 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3337,(R (R Z7358 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u111 Z741 111),Z4905,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5578 u60 60) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2635,Z6714,Z2635,Z2635⟩,⟨Z3579,(R Z7633 u30 30),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7701 u46 46),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4934 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R Z5695 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6770,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z5070 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R (R Z5860 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u120 Z2900 120),(R Z6942 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4502 u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R (R Z5274 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6210,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7192 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z603,(R Z4815 u78 78),Z603,Z603⟩,⟨Z1498,(R Z5453 u91 91),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6480 u46 46),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3424,(R Z7434 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R Z7762 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z916,(R Z4960 u91 91),Z916,Z916⟩,⟨Z1808,(R Z5726 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2744 117),Z6809,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4028 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨Z1984,(R Z5992 u30 30),Z1984,Z1984⟩,⟨(R u57 Z2919 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z461,Z4691,Z461,Z461⟩,⟨Z1326,Z5312,Z1326,Z1326⟩,⟨Z2184,Z6274,Z2184,Z2184⟩,⟨Z3205,(R (R Z7256 u30 30) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z657,(R (R (R Z4856 u60 60) u78 78) u124 124),Z657,Z657⟩,⟨(R u32 Z1558 32),(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2498 112),(R Z6534 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3470,(R Z7473 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4999 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5760,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6865 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z328,Z4170,Z328,Z328⟩,⟨Z1137,Z5163,Z1137,Z1137⟩,⟨(R Z2053 u56 56),Z6058,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2939 121),(R Z7085 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z518,(R Z4742 u78 78),Z518,Z518⟩,⟨Z1363,Z5368,Z1363,Z1363⟩,⟨(R u111 Z2232 111),Z6330,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u111 Z3257 111),(R Z7303 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z722,(R (R Z4877 u78 78) u109 109),Z722,Z722⟩,⟨Z1595,Z5540,Z1595,Z1595⟩,⟨Z2585,(R Z6650 u64 64),Z2585,Z2585⟩,⟨Z3538,(R Z7518 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R (R Z5026 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R (R Z5808 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6911,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,(R Z5213 u91 91),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6142,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),(R Z7159 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4787 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5407,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2385 112),Z6406,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3352,(R Z7369 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u111 Z746 111),Z4910,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u1 Z1672 1),Z5654,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,(R Z6727 u46 46),Z2648,Z2648⟩,⟨Z3591,(R Z7642 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7714 u46 46),(R u65 Z20 65)⟩,⟨Z882,Z4938,Z882,Z882⟩,⟨Z1755,Z5707,Z1755,Z1755⟩,⟨(R u53 Z2726 53),Z6780,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1097 u30 30),Z5079,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,Z5868,Z1965,Z1965⟩,⟨(R u120 Z2904 120),(R Z6978 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4558 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5282 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,(R Z6230 u64 64),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7197,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z620,(R (R (R Z4823 u60 60) u78 78) u124 124),Z620,Z620⟩,⟨Z1535,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1535,Z1535⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6491 u64 64),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3430,(R Z7444 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R Z7804 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4967,Z938,Z938⟩,⟨Z1816,(R (R Z5740 u60 60) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2750 117),(R Z6828 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1119,(R (R Z5135 u60 60) u124 124),Z1119,Z1119⟩,⟨Z2007,Z6010,Z2007,Z2007⟩,⟨(R u57 Z2926 57),Z7057,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z470,Z4708,Z470,Z470⟩,⟨Z1331,(R Z5325 u91 91),Z1331,Z1331⟩,⟨Z2188,(R Z6290 u64 64),Z2188,Z2188⟩,⟨Z3209,(R Z7274 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4860 u78 78) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1562 32),(R Z5497 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6556 u30 30) u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7479 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z5004 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R Z5776 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R Z6874 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z333,Z4188,Z333,Z333⟩,⟨Z1155,(R Z5170 u109 109),Z1155,Z1155⟩,⟨(R u112 Z2058 112),Z6078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2943 121),(R Z7114 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z541,(R Z4749 u78 78),Z541,Z541⟩,⟨(R u32 Z1395 32),Z5373,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2242,(R Z6346 u64 64),Z2242,Z2242⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7328 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z732,(R (R Z4882 u78 78) u109 109),Z732,Z732⟩,⟨(R Z1603 u96 96),(R (R Z5556 u60 60) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2605,(R Z6670 u64 64),Z2605,Z2605⟩,⟨Z3563,(R Z7574 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z5033 u60 60) u109 109) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z6921,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4304 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R Z5221 u91 91),Z1181,Z1181⟩,⟨(R u121 Z2112 121),(R Z6156 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2998 u124 124),(R Z7172 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4793 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,(R (R Z5416 u60 60) u124 124),Z1474,Z1474⟩,⟨(R (R Z2399 u78 78) u109 109),Z6422,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3359,(R Z7387 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u111 Z750 111),Z4916,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1694 65),Z5663,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R Z6738 u30 30),Z2662,Z2662⟩,⟨Z3596,(R Z7656 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7729 u46 46) u64 64),(R u65 Z24 65)⟩,⟨Z897,(R (R Z4949 u60 60) u124 124),Z897,Z897⟩,⟨Z1763,(R (R Z5714 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u53 Z2732 53),Z6784,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z237,Z3885,Z237,Z237⟩,⟨(R Z1102 u30 30),(R Z5092 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1970,Z5962,Z1970,Z1970⟩,⟨(R u120 Z2908 120),(R Z6988 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4609 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,(R (R (R Z5289 u60 60) u109 109) u124 124),Z1302,Z1302⟩,⟨Z2176,Z6246,Z2176,Z2176⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7234 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4841 u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5465 u91 91) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6506,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3455,(R (R Z7452 u30 30) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7823 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),Z4973,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),Z5745,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z6839 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,(R (R Z4112 u60 60) u124 124),Z302,Z302⟩,⟨Z1124,Z5146,Z1124,Z1124⟩,⟨(R u111 Z2014 111),(R Z6026 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2930 121),(R Z7067 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4726 u60 60) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1338,Z5353,Z1338,Z1338⟩,⟨(R u111 Z2216 111),Z6303,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7286 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z707,(R Z4866 u78 78),Z707,Z707⟩,⟨Z1568,(R Z5508 u91 91),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6588 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z7488 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),Z5011,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5788,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R Z6897 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R Z4222 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1161,Z5186,Z1161,Z1161⟩,⟨(R u112 Z2067 112),Z6102,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2951 57),(R Z7128 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,(R Z4758 u78 78),Z546,Z546⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5382 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2269 112),Z6366,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z7352 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z736,(R Z4897 u78 78),Z736,Z736⟩,⟨(R u32 Z1612 32),(R Z5564 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2611,(R Z6694 u46 46),Z2611,Z2611⟩,⟨Z3572,Z7586,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R (R Z5044 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1940,(R Z5827 u109 109),Z1940,Z1940⟩,⟨(R u120 Z2890 120),Z6926,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4314 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1205 u56 56),Z5234,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),(R Z7178 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4802 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1479,Z1479⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6442,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3382,(R Z7397 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z760,Z4921,Z760,Z760⟩,⟨Z1706,(R Z5672 u109 109),Z1706,Z1706⟩,⟨(R (R Z2691 u56 56) u60 60),Z6749,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3619,(R Z7674 u46 46),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7688 u30 30),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4928,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1726,Z1726⟩,⟨(R u120 Z2704 120),Z6764,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z5055 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2896 120),Z6937,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4382,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z5266,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2150,(R Z6194 u30 30),Z2150,Z2150⟩,⟨(R u121 Z3037 121),(R Z7187 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z595,(R (R Z4811 u78 78) u91 91),Z595,Z595⟩,⟨Z1495,(R (R Z5446 u91 91) u109 109),Z1495,Z1495⟩,⟨(R u111 Z2446 111),Z6470,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3415,(R Z7424 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R (R Z7755 u30 30) u46 46),(R u65 Z31 65)⟩,⟨Z913,(R Z4956 u91 91),Z913,Z913⟩,⟨Z1789,(R (R Z5722 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z6796 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,(R Z4016 u78 78),Z250,Z250⟩,⟨Z1108,Z5105,Z1108,Z1108⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R Z7005 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z452,(R (R Z4682 u60 60) u124 124),Z452,Z452⟩,⟨Z1317,(R (R Z5304 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2181,Z6260,Z2181,Z2181⟩,⟨Z3199,(R Z7247 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z651 u109 109),(R Z4849 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1555 32),(R Z5479 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2495 112),Z6526,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3464,Z7468,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R (R Z7845 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4992,Z970,Z970⟩,⟨(R u4 Z1834 4),Z5755,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R Z6855 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,Z4150,Z317,Z317⟩,⟨Z1129,Z5156,Z1129,Z1129⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z514,(R Z4739 u78 78),Z514,Z514⟩,⟨Z1347,Z5363,Z1347,Z1347⟩,⟨Z2224,Z6316,Z2224,Z2224⟩,⟨Z3246,Z7299,Z3246,Z3246⟩⟩,⟨⟨Z716,(R (R (R Z4873 u60 60) u78 78) u124 124),Z716,Z716⟩,⟨Z1573,Z5533,Z1573,Z1573⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3530,(R Z7508 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),Z5020,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R (R Z5804 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R Z6907 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4254 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1172,(R Z5200 u109 109),Z1172,Z1172⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6126,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 Z2956 57),(R Z7148 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4769 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5394 u60 60) u109 109) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6394,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3339,(R (R Z7361 u30 30) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z743,(R Z4906 u91 91),Z743,Z743⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5584 u60 60) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2639,Z6715,Z2639,Z2639⟩,⟨Z3581,Z7634,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7704 u64 64),(R u1 Z14 1)⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨Z1746,Z5697,Z1746,Z1746⟩,⟨(R u53 Z2722 53),Z6774,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1076,Z5071,Z1076,Z1076⟩,⟨Z1961,(R (R Z5861 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u120 Z2901 120),(R Z6945 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4503 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5276,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6214,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7193,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z609,(R Z4816 u78 78),Z609,Z609⟩,⟨Z1499,(R Z5454 u91 91),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6486,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3425,Z7435,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R (R Z4963 u60 60) u91 91) u124 124),Z917,Z917⟩,⟨Z1813,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R Z6814 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4032 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1116,Z5129,Z1116,Z1116⟩,⟨(R Z2001 u47 47),Z5994,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z462,(R (R Z4698 u60 60) u124 124),Z462,Z462⟩,⟨Z1327,(R Z5315 u91 91),Z1327,Z1327⟩,⟨Z2185,(R Z6278 u46 46),Z2185,Z2185⟩,⟨Z3206,Z7259,Z3206,Z3206⟩⟩,⟨⟨Z663,(R Z4857 u78 78),Z663,Z663⟩,⟨(R u32 Z1559 32),(R (R Z5486 u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 Z2499 112),(R Z6546 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3471,Z7474,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z5000,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5762 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6868 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z329,(R (R Z4178 u60 60) u124 124),Z329,Z329⟩,⟨Z1146,Z5164,Z1146,Z1146⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6062 u30 30),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2940 121),(R Z7091 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z520,(R Z4745 u78 78),Z520,Z520⟩,⟨Z1364,(R (R Z5370 u60 60) u124 124),Z1364,Z1364⟩,⟨(R u111 Z2233 111),(R Z6334 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3259,(R Z7306 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4878 u78 78) u109 109),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5543 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2598,Z6654,Z2598,Z2598⟩,⟨Z3539,(R (R Z7527 u30 30) u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),Z5027,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6913 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4301 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,(R (R Z5214 u91 91) u109 109),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6146,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2980 121),(R Z7162 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4788 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),(R (R Z5409 u60 60) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2386 112),(R Z6410 u30 30),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3353,(R Z7373 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u111 Z747 111),Z4911,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u1 Z1674 1),(R (R Z5660 u60 60) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2649,(R Z6730 u64 64),Z2649,Z2649⟩,⟨Z3593,(R Z7643 u30 30),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7719 u46 46),(R u65 Z21 65)⟩,⟨Z885,Z4940,Z885,Z885⟩,⟨Z1760,Z5708,Z1760,Z1760⟩,⟨(R u53 Z2728 53),Z6781,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1098 u30 30),(R Z5080 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R (R Z5872 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u120 Z2905 120),(R Z6981 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4578 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,Z6234,Z2167,Z2167⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7198 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z621,(R Z4825 u78 78),Z621,Z621⟩,⟨Z1544,(R Z5462 u91 91),Z1544,Z1544⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6492 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3441,(R Z7445 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R Z7808 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,Z4968,Z940,Z940⟩,⟨Z1817,Z5741,Z1817,Z1817⟩,⟨(R u117 Z2751 117),Z6831,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R Z4047 u78 78),Z281,Z281⟩,⟨Z1120,Z5139,Z1120,Z1120⟩,⟨(R u111 Z2008 111),(R Z6014 u46 46),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2927 57),(R Z7058 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z476,(R (R Z4721 u60 60) u124 124),Z476,Z476⟩,⟨Z1335,(R Z5326 u91 91),Z1335,Z1335⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,⟨Z3211,(R Z7279 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4862 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1563 32),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6562 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7482 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),Z5007,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z5778,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),(R Z6877 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4190,Z334,Z334⟩,⟨Z1157,(R Z5171 u109 109),Z1157,Z1157⟩,⟨(R u120 Z2059 120),Z6082,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2944 121),(R Z7117 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4750 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1399 32),(R Z5374 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2264 u48 48),Z6350,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7339 u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z733,(R (R (R Z4891 u60 60) u78 78) u124 124),Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),Z5557,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,(R Z6674 u46 46),Z2607,Z2607⟩,⟨Z3566,(R Z7577 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z5034 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,(R Z5823 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2845 117),(R Z6922 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4309,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,Z5225,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6162,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,Z5417,Z1475,Z1475⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6426,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3373,(R Z7388 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4918 u60 60) u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u65 Z1698 65),(R Z5664 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6739,Z2665,Z2665⟩,⟨Z3613,(R Z7659 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7737 u30 30) u46 46),(R u65 Z25 65)⟩,⟨Z899,Z4951,Z899,Z899⟩,⟨Z1764,Z5715,Z1764,Z1764⟩,⟨(R u53 Z2735 53),Z6786,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z242,Z3886,Z242,Z242⟩,⟨Z1103,(R (R Z5094 u91 91) u109 109),Z1103,Z1103⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨(R u120 Z2909 120),(R Z6991 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4610 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),(R Z5290 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2177,Z6250,Z2177,Z2177⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7237 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4843 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1551 u78 78),(R (R (R Z5470 u60 60) u91 91) u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6510,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3456,Z7455,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7829 u46 46) u64 64),Z88⟩,⟨Z966,(R (R Z4976 u60 60) u124 124),Z966,Z966⟩,⟨(R u4 Z1827 4),(R (R Z5750 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z6842 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z303,Z4118,Z303,Z303⟩,⟨Z1125,Z5147,Z1125,Z1125⟩,⟨(R u111 Z2018 111),Z6030,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2931 121),Z7068,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4733 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1339,Z5354,Z1339,Z1339⟩,⟨(R u111 Z2220 111),Z6306,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z708,(R Z4867 u78 78),Z708,Z708⟩,⟨Z1569,(R Z5524 u109 109),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7490,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),Z5012,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5790 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z6900 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4230,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1163,(R (R Z5190 u60 60) u124 124),Z1163,Z1163⟩,⟨(R u120 Z2068 120),Z6106,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2952 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4759 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5387 u60 60) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2275 112),Z6374,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3327,(R Z7353 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z737,(R (R (R Z4901 u60 60) u78 78) u124 124),Z737,Z737⟩,⟨(R u32 Z1614 32),(R Z5565 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,(R (R Z6698 u46 46) u64 64),Z2613,Z2613⟩,⟨Z3574,(R (R Z7593 u30 30) u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3861,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),Z5046,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),(R (R (R Z5829 u60 60) u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2892 120),(R Z6928 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4330 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1212 120),Z5257,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2131 u109 109),Z6178,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3013 57),Z7179,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4803 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z5429 u91 91),Z1481,Z1481⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6446 u64 64),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3385,(R Z7407 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z761 32),(R Z4922 u91 91),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨(R (R Z2692 u56 56) u60 60),Z6751,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3620,(R Z7677 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R (R Z7693 u30 30) u46 46),(R u1 Z8 1)⟩,⟨(R u1 Z817 1),(R Z4929 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5685 u109 109),Z1729,Z1729⟩,⟨(R u120 Z2705 120),Z6768,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),Z5056,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1955,(R Z5837 u109 109),Z1955,Z1955⟩,⟨(R u120 Z2898 120),Z6938,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4398,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨Z2151,Z6198,Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z7189,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,(R (R Z4812 u78 78) u91 91),Z599,Z599⟩,⟨Z1496,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1496,Z1496⟩,⟨(R u111 Z2447 111),Z6474,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3417,(R Z7430 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R Z7758 u30 30) u64 64),(R u65 Z32 65)⟩,⟨Z914,(R Z4957 u91 91),Z914,Z914⟩,⟨Z1790,Z5723,Z1790,Z1790⟩,⟨(R u117 Z2741 117),Z6798,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R (R Z4018 u78 78) u109 109),Z251,Z251⟩,⟨Z1110,(R Z5107 u109 109),Z1110,Z1110⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z453,(R (R Z4683 u60 60) u124 124),Z453,Z453⟩,⟨Z1320,(R (R Z5310 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2182,Z6266,Z2182,Z2182⟩,⟨Z3200,(R Z7248 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z653,(R Z4850 u78 78),Z653,Z653⟩,⟨(R u32 Z1556 32),(R Z5480 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 Z2496 112),(R Z6529 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3467,Z7469,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z4993,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z5758 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6859 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z321,Z4154,Z321,Z321⟩,⟨Z1134,(R Z5157 u109 109),Z1134,Z1134⟩,⟨(R (R Z2051 u48 48) u56 56),Z6050,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2937 121),(R Z7078 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z515,(R Z4740 u78 78),Z515,Z515⟩,⟨Z1349,Z5364,Z1349,Z1349⟩,⟨(R u111 Z2226 111),Z6322,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u111 Z3247 111),Z7301,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z717,(R Z4874 u78 78),Z717,Z717⟩,⟨Z1593,(R Z5534 u109 109),Z1593,Z1593⟩,⟨Z2581,(R Z6638 u46 46),Z2581,Z2581⟩,⟨Z3531,(R Z7511 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z5021 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z5805,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),Z6908,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4274,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1175,(R (R Z5205 u60 60) u124 124),Z1175,Z1175⟩,⟨Z2083,(R Z6130 u30 30),Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R Z7154 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5396 u109 109),Z1447,Z1447⟩,⟨(R Z2320 u46 46),(R Z6398 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩,⟨⟨(R u111 Z744 111),Z4907,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5585 u60 60) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3586,Z7635,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R Z7708 u46 46),(R u1 Z16 1)⟩,⟨Z873,Z4936,Z873,Z873⟩,⟨Z1749,(R (R Z5705 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u53 Z2724 53),(R Z6775 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1082,Z5072,Z1082,Z1082⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨(R u120 Z2902 120),(R Z6967 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4542 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5277 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z6218 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7194,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,(R Z4817 u78 78),Z615,Z615⟩,⟨Z1531,(R Z5455 u91 91),Z1531,Z1531⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z6489 u64 64),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3427,(R Z7440 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R Z7787 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,(R Z4964 u91 91),Z926,Z926⟩,⟨Z1814,(R Z5730 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R Z6817 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,(R (R (R Z4038 u60 60) u78 78) u124 124),Z277,Z277⟩,⟨Z1117,(R Z5130 u109 109),Z1117,Z1117⟩,⟨(R Z2003 u47 47),Z6002,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),Z7048,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,(R (R Z4699 u60 60) u124 124),Z464,Z464⟩,⟨Z1328,(R (R Z5319 u91 91) u109 109),Z1328,Z1328⟩,⟨Z2186,(R Z6280 u46 46),Z2186,Z2186⟩,⟨Z3207,(R Z7261 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4858 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1560 32),(R (R Z5487 u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2500 112),(R Z6550 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3472,(R Z7475 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3778,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z5001,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),(R Z6870 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,Z4182,Z330,Z330⟩,⟨Z1151,(R Z5167 u109 109),Z1151,Z1151⟩,⟨(R (R Z2055 u48 48) u56 56),Z6066,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7094 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z526,(R Z4746 u78 78),Z526,Z526⟩,⟨Z1367,Z5371,Z1367,Z1367⟩,⟨(R u111 Z2234 111),(R Z6336 u46 46),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u120 Z3292 120),(R Z7316 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5548 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2601,(R Z6658 u46 46),Z2601,Z2601⟩,⟨Z3540,(R Z7562 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1023,Z5028,Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R (R Z5814 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6916 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4302 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1179,Z1179⟩,⟨(R u57 Z2100 57),Z6150,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2981 121),(R Z7163 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4789 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5411,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2388 112),Z6414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3355,(R Z7379 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z748,Z4912,Z748,Z748⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6733,Z2660,Z2660⟩,⟨Z3594,(R (R Z7648 u30 30) u46 46),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R Z7723 u46 46),(R u65 Z22 65)⟩,⟨Z890,Z4941,Z890,Z890⟩,⟨Z1761,(R Z5709 u109 109),Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z6782,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3883,Z225,Z225⟩,⟨(R Z1100 u30 30),(R (R Z5085 u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u120 Z2906 120),(R Z6982 u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4587,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5286 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,Z6238,Z2169,Z2169⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z637,(R Z4839 u78 78),Z637,Z637⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5463 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6494 u30 30),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3451,(R Z7447 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R (R Z7814 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z944,Z4969,Z944,Z944⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z6835 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,⟨Z1122,(R Z5140 u109 109),Z1122,Z1122⟩,⟨Z2010,(R Z6016 u46 46),Z2010,Z2010⟩,⟨(R u57 Z2928 57),Z7059,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z482,(R (R Z4722 u60 60) u124 124),Z482,Z482⟩,⟨Z1336,(R (R Z5337 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7282 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z705,(R Z4863 u78 78),Z705,Z705⟩,⟨Z1565,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6566 u30 30) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7484 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z5009 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z5786 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4194 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1158,(R (R Z5180 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6086 u46 46),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2945 121),(R Z7124 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4752 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1400 32),(R (R Z5379 u60 60) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6358,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3317,(R Z7342 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z734,(R Z4893 u78 78),Z734,Z734⟩,⟨(R Z1605 u91 91),(R Z5560 u109 109),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2608,Z6682,Z2608,Z2608⟩,⟨Z3568,Z7579,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3840,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),(R Z5035 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2847 117),Z6923,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1184 32),(R (R Z5232 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2119 121),(R Z6166 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),Z7175,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4798 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z5420 u91 91),Z1476,Z1476⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6430,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3375,(R Z7391 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z752,Z4919,Z752,Z752⟩,⟨(R u65 Z1700 65),(R (R Z5669 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z6744 u46 46),Z2666,Z2666⟩,⟨Z3614,(R Z7666 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,(R (R Z7740 u30 30) u64 64),(R u65 Z28 65)⟩,⟨Z901,(R Z4952 u91 91),Z901,Z901⟩,⟨Z1782,Z5716,Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6787,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z243,(R Z3982 u78 78),Z243,Z243⟩,⟨Z1104,(R (R (R Z5099 u60 60) u91 91) u124 124),Z1104,Z1104⟩,⟨Z1972,Z5970,Z1972,Z1972⟩,⟨(R u120 Z2910 120),(R Z6992 u30 30),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z436,Z4620,Z436,Z436⟩,⟨(R Z1311 u30 30),Z5298,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2178,(R Z6254 u30 30),Z2178,Z2178⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7238 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4846 u60 60) u78 78) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5472 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2491 112),Z6514,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3458,(R Z7457 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R Z7833 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),Z4977,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5751 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,Z4122,Z304,Z304⟩,⟨Z1126,Z5148,Z1126,Z1126⟩,⟨(R u111 Z2021 111),Z6034,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2932 121),Z7071,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4735 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1340,(R Z5355 u109 109),Z1340,Z1340⟩,⟨(R u111 Z2221 111),(R Z6310 u30 30),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3237 u47 47),Z7296,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z710,(R (R Z4868 u78 78) u109 109),Z710,Z710⟩,⟨Z1570,(R (R Z5529 u60 60) u124 124),Z1570,Z1570⟩,⟨Z2560,(R Z6614 u46 46),Z2560,Z2560⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z5013 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2818 53),Z6901,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4242 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1164,(R (R Z5191 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6110,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z2953 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4760 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5388,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),Z6378,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3331,(R Z7354 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z739,(R (R (R Z4902 u60 60) u78 78) u124 124),Z739,Z739⟩,⟨(R u32 Z1623 32),(R (R Z5574 u60 60) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R (R Z6700 u46 46) u64 64),Z2623,Z2623⟩,⟨Z3575,(R Z7601 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3866,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1056 117),(R (R Z5048 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R Z5830 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2893 120),(R Z6931 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z384,(R Z4346 u91 91),Z384,Z384⟩,⟨(R u120 Z1215 120),Z5259,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨(R u57 Z3014 57),Z7180,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4804 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,(R Z5430 u91 91),Z1484,Z1484⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6450,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3386,Z7414,Z3386,Z3386⟩⟩,⟨⟨(R Z780 u48 48),Z4923,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1718,(R (R Z5677 u60 60) u124 124),Z1718,Z1718⟩,⟨(R u120 Z2693 120),Z6755,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3635,(R Z7678 u46 46),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28616 ok28616)
