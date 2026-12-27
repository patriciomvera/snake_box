import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 9372062977818008420398) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 1022435873675477028) (lf 14027415695) (lf 14027415695)) (lf 17114718383)) (node (node (lf 7379454317793767374980) (lf 963872583899070522) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 1135009369000984634) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 81373255860236) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 14161240211) (lf 1135039056419192944) (lf 14161240211) (lf 14161240211)) (node (lf 1515701) (lf 1135030259721961562) (lf 1515701) (lf 1515701)) (node (lf 1585320401054597152) (lf 122060555845652) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3383707)) (node (node (lf 10805797015) (lf 1117015860944044060) (lf 10805797015) (lf 10805797015)) (node (lf 12027736542807803314182) (lf 1022405085873045518) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803241) (lf 127555160834096) (lf 136905372803241) (lf 136905372803241)) (lf 3227975))) (node (node (node (lf 1204363) (lf 117653515763719) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 8265105214304626065460) (lf 1400971) (lf 1400971)) (node (lf 1071978770662473870) (lf 124809469362224) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1085497268139327664)) (node (node (lf 9887797105876965343236) (lf 1135009369605242938) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1532083) (lf 9150666026733141884986) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 114358605185036) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466164312)) (node (node (lf 1253527) (lf 1035923578652311580) (lf 1253527) (lf 1253527)) (node (lf 103916399648923) (lf 8855464099248444571744) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 990879889286758426) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 1297054836503805968) (lf 1144050653250650140) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416069) (lf 1022420479438716948) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 999917877149237308) (lf 614443) (lf 614443)) (lf 3473755))) (node (node (node (lf 122887) (lf 810743599364210734) (lf 122887) (lf 122887)) (node (lf 15906250893) (lf 9150611980239078457396) (lf 15906250893) (lf 15906250893)) (node (lf 16174948497) (lf 127558583386174) (lf 16174948497) (lf 16174948497)) (lf 2007219)) (node (node (lf 2214731791) (lf 1008923973335646294) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 9371954907919625748556) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711885015) (lf 999895883829346318) (lf 16711885015) (lf 16711885015)) (lf 1007707)) (node (node (lf 5973155865) (lf 918836583665713180) (lf 5973155865) (lf 5973155865)) (node (lf 16980091061) (lf 9371981942711529554020) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 122056528609312) (lf 128108608413863) (lf 128108608413863)) (lf 3244321)) (node (node (lf 55528894308389) (lf 8264979110216524578862) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 16845553686) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 14899789894) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615))) (node (node (node (lf 598057) (lf 1144009971790233646) (lf 598057) (lf 598057)) (node (lf 97318524510375) (lf 9150503897146556252218) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 1044959922616074328) (lf 16443482329) (lf 16443482329)) (lf 8389566565)) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 9150593984532266614870) (lf 16577405095) (lf 16577405095)) (node (lf 138553499295948) (lf 6125039689778361270292) (lf 138553499295948) (lf 138553499295948)) (lf 9335178535360133824700)) (node (node (lf 10404224881745549475850) (lf 117653784674332) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624713411) (lf 1022398488668962828) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 96768163708966) (lf 66528037642313) (lf 66528037642313)) (lf 3309881)) (node (node (lf 15503515811) (lf 1008901980485795886) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 1022420480244023328) (lf 121509793849485) (lf 121509793849485)) (lf 2072813) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 125353386082309) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 837768492777685044) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 1022413883576811558) (lf 16040845521) (lf 16040845521)) (lf 13577312605488510992464)) (node (node (lf 1812062219) (lf 1026922978548154426) (lf 1812062219) (lf 1812062219)) (node (lf 1450153) (lf 8855446063959214129210) (lf 1450153) (lf 1450153)) (node (lf 103367511405016791359471638) (lf 6493974566855176880140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114800375)) (node (node (lf 83417800140907063963435012) (lf 1144046255808168048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2039993) (lf 1144039658134208602) (lf 2039993) (lf 2039993)) (node (lf 123709890961617) (lf 6125039690877872898070) (lf 123709890961617) (lf 123709890961617)) (lf 3260681)) (node (node (lf 14966595735) (lf 1080989262411497500) (lf 14966595735) (lf 14966595735)) (node (lf 15503794375) (lf 1022431474152505358) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 14899675192) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369))) (node (node (node (lf 1597587) (lf 123154362794012) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 1022420481854636088) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 958515)) (node (node (lf 1171471) (lf 1144016568389681159) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9372062984415078187066) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 127552744914956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456473)) (node (node (lf 14429642899) (lf 1144009971319816220) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 9150621011627589025888) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 990895282449776666) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 10625756950164750401552) (lf 7896017207143898185774) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047094345) (lf 1022435872601735188) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 14899707964) (lf 2056429) (lf 2056429)) (lf 3375457))) (node (node (node (lf 1171591) (lf 918829990421299246) (lf 1171591) (lf 1171591)) (node (lf 1062952877965000868) (lf 9150666023434607001652) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107586627) (lf 1022431477910601798) (lf 6107586627) (lf 6107586627)) (lf 2023603)) (node (node (lf 3288473613) (lf 1135024762768031830) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 9150666036628746534988) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950553) (lf 103363622961166) (lf 16711950553) (lf 16711950553)) (lf 2056379)) (node (node (lf 14563877015) (lf 1026922976333217820) (lf 14563877015) (lf 14563877015)) (node (lf 12685090977) (lf 9372063007504822370404) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 114359947362336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260709)) (node (node (lf 15369281699) (lf 9150422825756193669166) (lf 15369281699) (lf 15369281699)) (node (lf 13758980235) (lf 1022425977399590938) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 127557308317776) (lf 7584194637) (lf 7584194637)) (lf 3457387))) (node (node (node (lf 1253511) (lf 963869285229969460) (lf 1253511) (lf 1253511)) (node (lf 1071953480082866342) (lf 8265105217603160948794) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443449493) (lf 1859804) (lf 16443449493) (lf 16443449493)) (lf 16712114405)) (node (node (lf 1204243) (lf 1080989263820882020) (lf 1204243) (lf 1204243)) (node (lf 101167016493206) (lf 9298194958719975735382) (lf 101167016493206) (lf 101167016493206)) (node (lf 1843423) (lf 90169885884436) (lf 1843423) (lf 1843423)) (lf 1720444884832141374)) (node (node (lf 18143888236565) (lf 1080981565829988380) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953832472922519257092) (lf 1022407284762116108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835916005) (lf 14899527718) (lf 136904835916005) (lf 136904835916005)) (lf 3473723)) (node (node (lf 2751782949) (lf 1135002771931217966) (lf 2751782949) (lf 2751782949)) (node (lf 130306960662733) (lf 1022435873407041568) (lf 130306960662733) (lf 130306960662733)) (lf 8523751535) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 95666571690012) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 8855274923874838855732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966939791) (lf 1022435873809694758) (lf 14966939791) (lf 14966939791)) (lf 13577312604388730732592)) (node (node (lf 13624254603) (lf 1035930175722176519) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 8486529196882861523002) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 7674638245168773726220) (lf 135804653084887) (lf 135804653084887)) (lf 17114783975)) (node (node (lf 12147925139) (lf 1144052852743716988) (lf 12147925139) (lf 12147925139)) (node (lf 16711622809) (lf 1144040757645852762) (lf 16711622809) (lf 16711622809)) (node (lf 8302034753247350751392) (lf 101165136543766) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244301)) (node (node (lf 14966546575) (lf 1080990361923141660) (lf 14966546575) (lf 14966546575)) (node (lf 127008023044291) (lf 15234875406) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 7674728343549600366652) (lf 893003) (lf 893003)) (lf 3178841))) (node (node (node (lf 172037) (lf 131950321729564) (lf 172037) (lf 172037)) (node (lf 11879669901) (lf 1135006070466101300) (lf 11879669901) (lf 11879669901)) (node (lf 14027432137) (lf 1044959920468590648) (lf 14027432137) (lf 14027432137)) (lf 811091)) (node (node (lf 1215997189164187654) (lf 1026932871938015237) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 33538930286613) (lf 9150548943038434689100) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 6493974567954688507918) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 2214797335) (lf 98962086723612) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 9298240000213807661152) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 14765211674) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227927)) (node (node (lf 1335331) (lf 8486313017503677579310) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1022405086409916438) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1818686) (lf 2056431) (lf 2056431)) (lf 3490145))) (node (node (node (lf 139271) (lf 963865986829303854) (lf 139271) (lf 139271)) (node (lf 1062952877964951692) (lf 9372062981116543303732) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728659) (lf 15235334214) (lf 1728659) (lf 1728659)) (lf 1859795)) (node (node (lf 5436219409) (lf 136348368306266) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 9372081008709192351820) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9150593986187843141784) (lf 108861181181966) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1711436586065690684)) (node (node (lf 12416458905) (lf 1135009369000722460) (lf 12416458905) (lf 12416458905)) (node (lf 12617973936) (lf 9298276032309361573990) (lf 12617973936) (lf 12617973936)) (node (lf 62129454243941) (lf 96768029491236) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 8412526037914533249156) (lf 918829987535618094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 138003474497562) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 15571058792) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 1384581) (lf 1080962875541815348) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 9150548933142830039098) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691524) (lf 1859806) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2072821)) (node (node (lf 10134659219) (lf 1117018059967332359) (lf 10134659219) (lf 10134659219)) (node (lf 135252279607446) (lf 9372026971011221946454) (lf 135252279607446) (lf 135252279607446)) (node (lf 17114587351) (lf 7969840197942238478356) (lf 17114587351) (lf 17114587351)) (lf 140204511772910)) (node (node (lf 33537051025429) (lf 123151745499164) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758931139) (lf 1022420478901846028) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915977) (lf 120958090723376) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 3288670245) (lf 9298167915131978907694) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 15235022880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194343) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 112159112134684) (lf 1597573) (lf 1597573)) (node (lf 3959775243) (lf 7896125296833490157620) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 1022418282294476848) (lf 999913480043151502) (lf 999913480043151502)) (lf 1085498367919587504)) (node (node (lf 7453250302387237781643) (lf 1116994971095728186) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 8855473085556978401338) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 990895281510252556) (lf 135804250415255) (lf 135804250415255)) (lf 2023655)) (node (node (lf 1252013892092182534) (lf 963865983540641820) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178124558541550665754) (lf 1135043453861691482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 114359276273686) (lf 843875) (lf 843875)) (lf 3244303)) (node (node (lf 122056529363086) (lf 1117024657037197340) (lf 122056529363086) (lf 122056529363086)) (node (lf 4899528773) (lf 1022405086275698708) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 7969930291925018607676) (lf 909387) (lf 909387)) (lf 3342681))) (node (node (node (lf 1220741) (lf 136348502523932) (lf 1220741) (lf 1220741)) (node (lf 11879620749) (lf 9298167918430513791028) (lf 11879620749) (lf 11879620749)) (node (lf 15101206729) (lf 124809469460540) (lf 15101206729) (lf 15101206729)) (lf 2023669)) (node (node (lf 1171595) (lf 1117004866700378188) (lf 1171595) (lf 1171595)) (node (lf 93091568025198314593337380) (lf 1135019264605634636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 999890386271125518) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1121531562716496056)) (node (node (lf 3825410069) (lf 1080962874132037660) (lf 3825410069) (lf 3825410069)) (node (lf 1548475) (lf 9372081019704308629600) (lf 1548475) (lf 1548475)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 12013838499) (lf 9371756733043346669614) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 14765555780) (lf 1859755) (lf 1859755)) (lf 3457381))) (node (node (node (lf 139269) (lf 1080959577006932014) (lf 139269) (lf 139269)) (node (lf 26941189316623) (lf 8265060181606887161914) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 13959454800) (lf 14564352197) (lf 14564352197)) (lf 2007157)) (node (node (lf 14026940559) (lf 1026943869403299936) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 1135024762163773526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 127552879132686) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1139548161054703836)) (node (node (lf 1269787) (lf 1008918473160097820) (lf 1269787) (lf 1269787)) (node (lf 103366442483872) (lf 9372063014101892137072) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500754985) (lf 14765293604) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 11342766243) (lf 8855401021365870575662) (lf 11342766243) (lf 11342766243)) (node (lf 12248998395249496195084) (lf 1022407286104293408) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16980484325) (lf 3359091))) (node (node (node (lf 1646737) (lf 1144013270325116980) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 1026922976333479994) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269451923604) (lf 5903597691702104670220) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2007221)) (node (node (lf 10403111059) (lf 1117019159478976517) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423310975000) (lf 1026943867054456922) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 193520556769360) (lf 9932619796) (lf 193520556769360) (lf 193520556769360)) (lf 3162371)) (node (node (lf 33537319477261) (lf 139646433181724) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369609413) (lf 124809334849548) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 114361021104176) (lf 132506789388457) (lf 132506789388457)) (lf 3293509)) (node (node (lf 7046832169) (lf 9150666020136072118318) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1022418281489170468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 9372080992216517935150) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 124809469263908) (lf 14966988999) (lf 14966988999)) (lf 1958063)) (node (node (lf 1138699) (lf 102263507599418) (lf 1138699) (lf 1138699)) (node (lf 132503030849705) (lf 1144016568389943354) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834326425623) (lf 82472767504396) (lf 47834326425623) (lf 47834326425623)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 1144046255204073477) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1144037459110920282) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212121) (lf 14765162516) (lf 123710025212121) (lf 123710025212121)) (lf 3178761)) (node (node (lf 10805797007) (lf 1135030259721961500) (lf 10805797007) (lf 10805797007)) (node (lf 98531217821732469624815622) (lf 1022407284896333838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 103366441533496) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743))) (node (node (node (lf 1335435) (lf 117656804573212) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 8855401024664405458996) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 13758472331) (lf 1135009369739460666) (lf 13758472331) (lf 13758472331)) (node (lf 1466531) (lf 9298239979323086733370) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 122060555780108) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164280)) (node (node (lf 14429659287) (lf 1080959575597105180) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 9150612004428334268512) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 87971265249306) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 10625756950164750401552) (lf 1144052852273938460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286981) (lf 1130511268542185492) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 118759872987196) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139))) (node (node (node (lf 188423) (lf 810743599498428462) (lf 188423) (lf 188423)) (node (lf 12684927117) (lf 8855473082258443518004) (lf 12684927117) (lf 12684927117)) (node (lf 132505178579145) (lf 1859646) (lf 132505178579145) (lf 132505178579145)) (lf 2056439)) (node (node (lf 3288473615) (lf 1035945571099918422) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 9298185946023162839116) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 96766553096206) (lf 14564384921) (lf 14564384921)) (lf 1007675)) (node (node (lf 10268893333) (lf 963872580610506780) (lf 10268893333) (lf 10268893333)) (node (lf 2072765) (lf 9150666049822886068324) (lf 2072765) (lf 2072765)) (node (lf 131407143297191) (lf 107762877497376) (lf 131407143297191) (lf 131407143297191)) (lf 3277089)) (node (node (lf 10773132748219717271556) (lf 8412553062806469427246) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107521091) (lf 1022405086678351898) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 127556637229126) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 837768495663366196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 9298077849736501100602) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836757) (lf 15235481688) (lf 14832836757) (lf 14832836757)) (lf 8389566517)) (node (node (lf 14027071633) (lf 1135030260460388448) (lf 14027071633) (lf 14027071633)) (node (lf 16577405079) (lf 9298167937122211463254) (lf 16577405079) (lf 16577405079)) (node (lf 15101321431) (lf 720657308400746516) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 12550627475) (lf 1008923970718318620) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1022399588180606988) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 103365233573926) (lf 66528037642281) (lf 66528037642281)) (lf 3326265)) (node (node (lf 15503581351) (lf 1026916379263713326) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 1022424878290599968) (lf 121510062301381) (lf 121510062301381)) (lf 1941709) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 126452897726469) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 8264979113515059462196) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 1022418281623388198) (lf 14966988943) (lf 14966988943)) (lf 13577312605488510992432)) (node (node (lf 9597722763) (lf 1026922978682372154) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 9150593969139103825978) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 7674566187574735667212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712130791)) (node (node (lf 10182728842672787832836) (lf 1135043454465704056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 1080990361923141722) (lf 16711622825) (lf 16711622825)) (node (lf 123709890961569) (lf 720658407912374294) (lf 123709890961569) (lf 123709890961569)) (lf 3293449)) (node (node (lf 14966595727) (lf 1117018059967332380) (lf 14966595727) (lf 14966595727)) (node (lf 127008023060679) (lf 1022435872199081998) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 127555697705016) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673))) (node (node (node (lf 1597603) (lf 125353251864604) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1008905279020679220) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226405969936) (lf 1022425979412856888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 974947)) (node (node (lf 1215980696489771014) (lf 1144016568994218042) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1482805) (lf 9372080998813587701818) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 81373390077966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775325369)) (node (node (lf 1761431) (lf 837768490630152220) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 9298194964217533874272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076773038304280612) (lf 103364428267546) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 1319065) (lf 810743596478529582) (lf 1319065) (lf 1319065)) (node (lf 7047159881) (lf 124809469132820) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 127555966140476) (lf 1941707) (lf 1941707)) (lf 3408225))) (node (node (node (lf 1237127) (lf 963865983540641797) (lf 1237127) (lf 1237127)) (node (lf 1062946280492531852) (lf 9298239976024551850036) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107586579) (lf 1022435875957178438) (lf 6107586579) (lf 6107586579)) (lf 2056419)) (node (node (lf 5435957261) (lf 123154228576346) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 9298239989218691383372) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 120955809021966) (lf 15101272217) (lf 15101272217)) (lf 1711436586065756268)) (node (node (lf 10805780629) (lf 1035930175722176540) (lf 10805780629) (lf 10805780629)) (node (lf 12685025441) (lf 9150666050922397696102) (lf 12685025441) (lf 12685025441)) (node (lf 8781695141208057757862) (lf 122060555943968) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309861)) (node (node (lf 12148088997) (lf 9297996778346138517550) (lf 12148088997) (lf 12148088997)) (node (lf 1663171) (lf 1022431474957811738) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 14765719640) (lf 8389501029) (lf 8389501029)) (lf 3539307))) (node (node (node (lf 1384583) (lf 98964972716084) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 8412679170193105797178) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832672917) (lf 2056412) (lf 14832672917) (lf 14832672917)) (lf 2040053)) (node (node (lf 1543675923) (lf 1080989263955099748) (lf 1543675923) (lf 1543675923)) (node (lf 135252279705766) (lf 9371981935014948159574) (lf 135252279705766) (lf 135252279705766)) (node (lf 17114603743) (lf 96766955749396) (lf 17114603743) (lf 17114603743)) (lf 1720444884832075838)) (node (node (lf 18143888236557) (lf 1117010363385823260) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 1022408384273760268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 127554489745446) (lf 128108608659657) (lf 128108608659657)) (lf 3506491)) (node (node (lf 3288670247) (lf 1144009971320176686) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 124809335013408) (lf 121510062301325) (lf 121510062301325)) (lf 7584210991) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9150422829054728552500) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 124809469280294) (lf 14966907023) (lf 14966907023)) (lf 132507057660081)) (node (node (lf 10403045515) (lf 1035930177937129530) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 9150611983537613340730) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 96766418878476) (lf 122610110881943) (lf 122610110881943)) (lf 17114783959)) (node (node (lf 12147957909) (lf 810743593928343580) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 1117024657037197402) (lf 1531963) (lf 1531963)) (node (lf 1013431976714698912) (lf 990895282181341206) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260685)) (node (node (lf 14966513807) (lf 1117019159478976540) (lf 14966513807) (lf 14966513807)) (node (lf 15503909063) (lf 16845488142) (lf 15503909063) (lf 15503909063)) (node (lf 892971) (lf 107764756545596) (lf 892971) (lf 892971)) (lf 3211609))) (node (node (node (lf 303109) (lf 131950455947292) (lf 303109) (lf 303109)) (node (lf 11476967565) (lf 1144013269855060020) (lf 11476967565) (lf 11476967565)) (node (lf 15101206733) (lf 15235219512) (lf 15101206733) (lf 15101206733)) (lf 811059)) (node (node (lf 9731956875) (lf 1026932874152804428) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 9298122895628379537484) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 7674566188674247294990) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521933496)) (node (node (lf 3825410071) (lf 1008905279020367900) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 9372026976508780085344) (lf 68723570860061) (lf 68723570860061)) (node (lf 8707908163813707907236) (lf 14899429402) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277079)) (node (node (lf 2617548835) (lf 8855247898978539700270) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022407285433204758) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 15570108478) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 204807) (lf 95666437832750) (lf 204807) (lf 204807)) (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1022435876628267088) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 9731956877) (lf 139646903238746) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1008923970718351446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547387064394) (lf 118756785979406) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 14020088513050675347516)) (node (node (lf 14563942553) (lf 1144016568389681180) (lf 14563942553) (lf 14563942553)) (node (lf 12617973920) (lf 9372063008604333998182) (lf 12617973920) (lf 12617973920)) (node (lf 66527500755045) (lf 101166076067876) (lf 66527500755045) (lf 66527500755045)) (lf 3457327)) (node (node (lf 1368103) (lf 963865983809404974) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 124809469181978) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 15571075176) (lf 16980517101) (lf 16980517101)) (lf 3441009))) (node (node (node (lf 1646725) (lf 1116991672560844852) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 9298122885732774887482) (lf 1450033) (lf 1450033)) (node (lf 990910679371776148) (lf 2056414) (lf 990910679371776148) (lf 990910679371776148)) (lf 16980549813)) (node (node (lf 10403094675) (lf 1135032459349426276) (lf 10403094675) (lf 10403094675)) (node (lf 135251876954262) (lf 9298276023513268551766) (lf 135251876954262) (lf 135251876954262)) (node (lf 2089183) (lf 990895282047123476) (lf 2089183) (lf 2089183)) (lf 140204511772894)) (node (node (lf 33537051025421) (lf 131948912263196) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369543875) (lf 1022425976460066828) (lf 15369543875) (lf 15369543875)) (node (lf 136904835915945) (lf 11811668016) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)) (node (node (lf 3825541157) (lf 9371954891426951331886) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 16845635616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114734831) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 112159246352412) (lf 1138823) (lf 1138823)) (node (lf 1433771) (lf 918833286070501428) (lf 1433771) (lf 1433771)) (node (lf 1071971074081079438) (lf 1022431476434206768) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8892402629997261095088)) (node (node (lf 1155085) (lf 1116994970222804999) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 9150620990736868098106) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 103363488743436) (lf 122609976631495) (lf 122609976631495)) (lf 2023639)) (node (node (lf 10256777027746147745798) (lf 95663551791132) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 1144050653250650202) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 14765178902) (lf 1876195) (lf 1876195)) (lf 3260687)) (node (node (lf 122056529330318) (lf 1135039055815114780) (lf 122056529330318) (lf 122056529330318)) (node (lf 5436416071) (lf 1022407285298987028) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 990906279847919676) (lf 909355) (lf 909355)) (lf 3359067))) (node (node (node (lf 1351813) (lf 138547525812252) (lf 1351813) (lf 1351813)) (node (lf 15906250917) (lf 9371954894725486215220) (lf 15906250917) (lf 15906250917)) (node (lf 16174948553) (lf 1044959920737026108) (lf 16174948553) (lf 16174948553)) (lf 2056437)) (node (node (lf 1433743) (lf 1135019265209892940) (lf 1433743) (lf 1433743)) (node (lf 93091568025198314593337364) (lf 1144026463994593356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987383320) (lf 91268994875406) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1121530463204868280)) (node (node (lf 5972893717) (lf 1116991671687872540) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 8855473108646722584676) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 96767761055776) (lf 57731273252903) (lf 57731273252903)) (lf 3375389)) (node (node (lf 11476983971) (lf 7527109347266800336942) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 127556503011396) (lf 2056395) (lf 2056395)) (lf 3506533))) (node (node (node (lf 204817) (lf 1116988374025961518) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 8412634134196832010298) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352149) (lf 15235416144) (lf 14564352149) (lf 14564352149)) (lf 8389599349)) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 1144031961552732246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305037) (lf 82473304375316) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703804)) (node (node (lf 50029725442067) (lf 1117004865827602460) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 9372081028500401651824) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 14899511332) (lf 66528037642341) (lf 66528037642341)) (lf 3178809)) (node (node (lf 11745435815) (lf 9150548926545760272430) (lf 11745435815) (lf 11745435815)) (node (lf 12249124497688531386380) (lf 1022408385615937568) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906676941) (lf 3424627))) (node (node (node (lf 1384601) (lf 918836587491065914) (lf 1384601) (lf 1384601)) (node (lf 1369155862660448272) (lf 1035930175722438714) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1098999269854576788) (lf 6493893502061884063756) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2023543)) (node (node (lf 12013723795) (lf 1117019160351539302) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289616048152) (lf 1035951066443415642) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 193520556769312) (lf 107762072190996) (lf 193520556769312) (lf 193520556769312)) (lf 3195139)) (node (node (lf 33537050976269) (lf 1026943867054456860) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 124809469067276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 118759067680816) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 7046897705) (lf 9298239972726016966702) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 1022420480512458788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958119) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 7527109350565335220276) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 1044959919126413348) (lf 16040730823) (lf 16040730823)) (lf 1974385)) (node (node (lf 1006739467) (lf 102263641817146) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 8412724206189379584058) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 990876589812301836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523800663)) (node (node (lf 1220629) (lf 1144046255673950320) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 1035953265466703962) (lf 1515689) (lf 1515689)) (node (lf 123710025212113) (lf 14899380244) (lf 123710025212113) (lf 123710025212113)) (lf 3211529)) (node (node (lf 14966595739) (lf 1144037459110920220) (lf 14966595739) (lf 14966595739)) (node (lf 12027736550504451858438) (lf 1022413881966198798) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579048063144) (lf 107764488110136) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663))) (node (node (node (lf 1597579) (lf 9060433948) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 9150548929844295155764) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 15235153968) (lf 62128917192781) (lf 62128917192781)) (lf 958563)) (node (node (lf 13758505101) (lf 1144016568389681157) (lf 13758505101) (lf 13758505101)) (node (lf 1466515) (lf 9372026955618059157562) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 14765096972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872496543863466033208)) (node (node (lf 1237139) (lf 1116988373152940060) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 9298185957018279116896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328477483077) (lf 96767358402586) (lf 64328477483077) (lf 64328477483077)) (lf 3227925)) (node (node (lf 1297089471455658008) (lf 6862999539014284247086) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7047028805) (lf 1022425976996937748) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 122060556173372) (lf 1958125) (lf 1958125)) (lf 3539291))) (node (node (node (lf 319495) (lf 837765197128482862) (lf 319495) (lf 319495)) (node (lf 15906349197) (lf 9150620987438333214772) (lf 15906349197) (lf 15906349197)) (node (lf 8855446076609772716176) (lf 15235317828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023651)) (node (node (lf 5435957263) (lf 1080981567373705302) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 8855473095452583051340) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 101164599672846) (lf 123709622509769) (lf 123709622509769)) (lf 2072827)) (node (node (lf 10805780631) (lf 102260621656092) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 9372026978707803340900) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 108862389141536) (lf 135805189808295) (lf 135805189808295)) (lf 3178789)) (node (node (lf 10773348921001831055364) (lf 8486340039101441851438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679563) (lf 1022418280818081818) (lf 1679563) (lf 1679563)) (node (lf 7584194661) (lf 14765654096) (lf 7584194661) (lf 7584194661)) (lf 3342697))) (node (node (node (lf 1106053) (lf 837768495797583924) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 9371864826031473524794) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449541) (lf 15235530972) (lf 16443449541) (lf 16443449541)) (lf 7852564533)) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 14027202705) (lf 14027202705)) (node (lf 12013854871) (lf 9371954913417183887446) (lf 12013854871) (lf 12013854871)) (node (lf 15101321431) (lf 990879888884105236) (lf 15101321431) (lf 15101321431)) (lf 1720444884832141422)) (node (node (lf 12550627467) (lf 1026938369496236060) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 120957419634726) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 1080959575597465646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 1022425977802244128) (lf 130306155323589) (lf 130306155323589)) (lf 1957999) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 136348368306183) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 8412553066105004310580) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 1022425978204897318) (lf 16040730767) (lf 16040730767)) (lf 13577312605488510795824)) (node (node (lf 10403029131) (lf 1035930175722176517) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 9298167921729048674362) (lf 1450129) (lf 1450129)) (node (lf 122610110882003) (lf 990879888347234316) (lf 122610110882003) (lf 122610110882003)) (lf 16712130775)) (node (node (lf 10182836929063844724740) (lf 1144050653720461432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 1117019159478976602) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 90170020102166) (lf 123709890896033) (lf 123709890896033)) (lf 3326217)) (node (node (lf 10403111055) (lf 1135032458745249820) (lf 10403111055) (lf 10403111055)) (node (lf 14430036163) (lf 124809469083662) (lf 14430036163) (lf 14430036163)) (node (lf 9150666052578913616040) (lf 120958896029756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 125353386082332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 1080962874132348980) (lf 11879669925) (lf 11879669925)) (node (lf 12396716473473078722576) (lf 1022431476971077688) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974931)) (node (node (lf 9961448974183116652550) (lf 963882479369502796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 963882476483821644) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 7305586271203111387150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641238745)) (node (node (lf 1253401) (lf 918833285130780700) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9371981940512506298464) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 114359544709146) (lf 134705812644005) (lf 134705812644005)) (lf 3162391)) (node (node (lf 1319057) (lf 8264952088618760306734) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 13959299134) (lf 1941675) (lf 1941675)) (lf 3440993))) (node (node (node (lf 1368199) (lf 963865986695086126) (lf 1368199) (lf 1368199)) (node (lf 1062952877965000844) (lf 9372026952319524274228) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1761491) (lf 124809469542470) (lf 1761491) (lf 1761491)) (lf 2056403)) (node (node (lf 3288604689) (lf 123154362794074) (lf 3288604689) (lf 3288604689)) (node (lf 103915996881045) (lf 9372026965513663807564) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 9529966606) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675347516)) (node (node (lf 12416393365) (lf 1080966172666970140) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 9298240003512342544486) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 14765260832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162407)) (node (node (lf 15369314469) (lf 9371783754641110941742) (lf 15369314469) (lf 15369314469)) (node (lf 1663115) (lf 1022435873004388378) (lf 1663115) (lf 1663115)) (node (lf 7315693645) (lf 14899937368) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 1646727) (lf 1026919680013271092) (lf 1646727) (lf 1646727)) (node (lf 1071953480082866318) (lf 8486466146488078221370) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443482261) (lf 127558584352872) (lf 16443482261) (lf 16443482261)) (lf 16712114357)) (node (node (lf 1812111379) (lf 1117018059967332357) (lf 1812111379) (lf 1812111379)) (node (lf 135252279705750) (lf 9150666042126304673878) (lf 135252279705750) (lf 135252279705750)) (node (lf 17114587351) (lf 101165002326036) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902529086)) (node (node (lf 33537319477275) (lf 1135024762163740700) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940559313576148996) (lf 1022413881831981068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 101166881374256) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 3825541159) (lf 8855446057362144362542) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 124809469231136) (lf 130306155323533) (lf 130306155323533)) (lf 8523735143) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 102258473926661) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 9297996781644673400884) (lf 3959808043) (lf 3959808043)) (node (lf 16040648847) (lf 1044959919260631078) (lf 16040648847) (lf 16040648847)) (lf 132506789224625)) (node (node (lf 11476885643) (lf 1080966174076698682) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 9298185936127558189114) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 7674692288364302270476) (lf 135804250415303) (lf 135804250415303)) (lf 2089207)) (node (node (lf 810731505810817156) (lf 837765192095219740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1135039055815114842) (lf 34638710399003) (lf 34638710399003)) (node (lf 1013431976446263456) (lf 103364159832086) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162383)) (node (node (lf 87971266216078) (lf 1135033558256893980) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486466154191170060422) (lf 1022399588717477908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 990900782289698876) (lf 909411) (lf 909411)) (lf 3227993))) (node (node (node (lf 565253) (lf 136348368306204) (lf 565253) (lf 565253)) (node (lf 12684976269) (lf 8855446060660679245876) (lf 12684976269) (lf 12684976269)) (node (lf 16174948557) (lf 936852083230507068) (lf 16174948557) (lf 16174948557)) (lf 679987)) (node (node (lf 11745239183) (lf 1035940073407561804) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 9371909871923351961676) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 90169483231246) (lf 66526426882121) (lf 66526426882121)) (lf 1121531563521802424)) (node (node (lf 5972893719) (lf 1026919677798285340) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 9298276029010826690656) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003056068993060733092) (lf 127553684439066) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293463)) (node (node (lf 11208532131) (lf 9150395804158429397038) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022418280549646358) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 108864805060676) (lf 1958059) (lf 1958059)) (lf 3391845))) (node (node (node (lf 335879) (lf 1008901983103090734) (lf 335879) (lf 335879)) (node (lf 34637904994347) (lf 7896125300132025040954) (lf 34637904994347) (lf 34637904994347)) (node (lf 14430134419) (lf 124809469624400) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 10805715087) (lf 139647037456474) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1080981565830021206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547387064346) (lf 14765113358) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 139104664395965)) (node (node (lf 14564139161) (lf 963882476215304220) (lf 14564139161) (lf 14564139161)) (node (lf 12617908384) (lf 9372081023002843512934) (lf 12617908384) (lf 12617908384)) (node (lf 66528037642343) (lf 103365099356196) (lf 66528037642343) (lf 66528037642343)) (lf 3178801)) (node (node (lf 10846892702916925472774) (lf 8265105211006091182126) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 1044959918455324698) (lf 44535388872717) (lf 44535388872717)) (lf 16175177933) (lf 3457393))) (node (node (node (lf 1253521) (lf 1116991671687872519) (lf 1253521) (lf 1253521)) (node (lf 1369121227842846736) (lf 9371909862027747311674) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854691476) (lf 15571116136) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2007269)) (node (node (lf 12013707411) (lf 1144039658604183652) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9372062999808240975958) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 8560136008302017871892) (lf 1843297) (lf 1843297)) (lf 140204511707358)) (node (node (lf 18143888187405) (lf 136347495645212) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 107763951239216) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 7046766629) (lf 8855473078959908634670) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 1022408385884373028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974511) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 117653515763717) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 9371864822732938641460) (lf 1400995) (lf 1400995)) (node (lf 1071978771065159822) (lf 1022435874480783408) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1085498367919390896)) (node (node (lf 9887580933094851559428) (lf 1116994971229945914) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550840499) (lf 9298194943326812946490) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 107761535320076) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 1252047977019793414) (lf 1008901980485435420) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178115550791936065562) (lf 1144052852273938522) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 14899396630) (lf 1892579) (lf 1892579)) (lf 3293455)) (node (node (lf 122056126677134) (lf 1144046255204073500) (lf 122056126677134) (lf 122056126677134)) (node (lf 5973286983) (lf 1022408384810631188) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 114361826410556) (lf 811083) (lf 811083)) (lf 3391835))) (node (node (node (lf 1613957) (lf 139646903238684) (lf 1613957) (lf 1613957)) (node (lf 12685025421) (lf 8486529193584326639668) (lf 12685025421) (lf 12685025421)) (node (lf 16175079633) (lf 15235252284) (lf 16175079633) (lf 16175079633)) (lf 2007267)) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 8855446073854818779212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 7674638246268285353998) (lf 15101272279) (lf 15101272279)) (lf 1024123)) (node (node (lf 3825475609) (lf 1135006070465789980) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 9150621013826612281444) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 990895282852429856) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 7896044228741662457902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1044959918186889238) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 114362497499206) (lf 2056363) (lf 2056363)) (lf 3359079))) (node (node (node (lf 335889) (lf 1116988373152940039) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 8486421110491804434490) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832787605) (lf 16846028880) (lf 14832787605) (lf 14832787605)) (lf 8121131109)) (node (node (lf 11879456909) (lf 1080987064931844192) (lf 11879456909) (lf 11879456909)) (node (lf 12416606375) (lf 8486511197877514797142) (lf 12416606375) (lf 12416606375)) (node (lf 16980386013) (lf 990876590349172756) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 50031738724379) (lf 1135019264605519900) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9372081032898448162936) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 990888686185218086) (lf 62129454227529) (lf 62129454227529)) (lf 3227961)) (node (node (lf 15503532199) (lf 9298122879135705120814) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531337228) (lf 1022413883174158368) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1941733) (lf 3506547))) (node (node (node (lf 1646745) (lf 918836587625283642) (lf 1646745) (lf 1646745)) (node (lf 1450159) (lf 1080966172667232314) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (lf 8523817079)) (node (node (lf 14161207443) (lf 1117019159478976519) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262794264) (lf 1080987063388209242) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556703776) (lf 108861583835156) (lf 193520556703776) (lf 193520556703776)) (lf 3416479)) (node (node (lf 10478020867438799962124) (lf 1035951066443415580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 1044959917515800588) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 14765391920) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 11342766245) (lf 9372026949020989390894) (lf 11342766245) (lf 11342766245)) (node (lf 14027415751) (lf 1022425978070679588) (lf 14027415751) (lf 14027415751)) (lf 16040911023) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 15235055652) (lf 14027382927) (lf 14027382927)) (lf 62129454063665)) (node (node (lf 1812045835) (lf 1008908580172857402) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 8486511182484352008250) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 84671790792716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 1144046255204073479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515673) (lf 1080989262411497562) (lf 1515673) (lf 1515673)) (node (lf 123710025212065) (lf 127553281785876) (lf 123710025212065) (lf 123710025212065)) (lf 3227913)) (node (node (lf 10805764239) (lf 1035953265466703900) (lf 10805764239) (lf 10805764239)) (node (lf 14430052551) (lf 1022425976594284558) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 14765457464) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357))) (node (node (node (lf 1335443) (lf 123151744991239) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 9298122882434240004148) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 16845766704) (lf 62128917192721) (lf 62128917192721)) (lf 958547)) (node (node (lf 918813498284261508) (lf 1144016568860000314) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 9298276008120105762874) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 14899314700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 113643491687329514818043960)) (node (node (lf 14429642899) (lf 1135002771930857500) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 9371972933313251541088) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 57731139018789) (lf 7969840201240773361690) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 1297089471455625232) (lf 7527082325669036064814) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973352521) (lf 1022431474555158548) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 14765490236) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 581639) (lf 837765197262700590) (lf 581639) (lf 581639)) (node (lf 846773498378748044) (lf 9371981916323250487348) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107619411) (lf 16845930564) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 2214731789) (lf 1117010364258517078) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 9371981929517390020684) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272265) (lf 990895281644470286) (lf 15101272265) (lf 15101272265)) (lf 2089211)) (node (node (lf 12416393367) (lf 1008908577555300380) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 9298276031209849946212) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 8560226086891635212320) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195173)) (node (node (lf 12148056227) (lf 8855274920576303972398) (lf 12148056227) (lf 12148056227)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 14899871824) (lf 8389533805) (lf 8389533805)) (lf 3359083))) (node (node (node (lf 1187975) (lf 918833288956182580) (lf 1187975) (lf 1187975)) (node (lf 792729753094504590) (lf 963872580879171642) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564237461) (lf 1802339) (lf 14564237461) (lf 14564237461)) (lf 16980582645)) (node (node (lf 7674638256168252850316) (lf 1035953267681312868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577257623) (lf 8855473100950141190230) (lf 16577257623) (lf 16577257623)) (node (lf 17114603743) (lf 87970862596116) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529086)) (node (node (lf 102264984453258) (lf 1035945568885194780) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 11140579366) (lf 132506789404901) (lf 132506789404901)) (lf 3391803)) (node (node (lf 1384489) (lf 1116988373153300526) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1022431475360464928) (lf 114912724033677) (lf 114912724033677)) (lf 7584211047) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 95666437472284) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 8486340042399976734772) (lf 15637881001) (lf 15637881001)) (node (lf 13624729743) (lf 1022431475763118118) (lf 13624729743) (lf 13624729743)) (lf 13577312605488242360368)) (node (node (lf 11476770955) (lf 1035930177802911802) (lf 11476770955) (lf 11476770955)) (node (lf 1974449) (lf 9371954898024021098554) (lf 1974449) (lf 1974449)) (node (lf 122610110881991) (lf 87970325725196) (lf 122610110881991) (lf 122610110881991)) (lf 2040055)) (node (node (lf 10182836931263069331460) (lf 1144050653250650119) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622825) (lf 1135033558256894042) (lf 16711622825) (lf 16711622825)) (node (lf 123709622460577) (lf 96767089967126) (lf 123709622460577) (lf 123709622460577)) (lf 3195149)) (node (node (lf 14966546583) (lf 1144039658134208540) (lf 14966546583) (lf 14966546583)) (node (lf 15503777987) (lf 1044959917650018318) (lf 15503777987) (lf 15503777987)) (node (lf 909421) (lf 12616974396) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 106501) (lf 126452897726492) (lf 106501) (lf 106501)) (node (lf 12685025451) (lf 1116991671688183860) (lf 12685025451) (lf 12685025451)) (node (lf 101553901350691461164236816) (lf 1022435875017654328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974899)) (node (node (lf 1215997189231337478) (lf 112159112249420) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 33538930286629) (lf 8855401037858544992332) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 82472901722126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136904835801273)) (node (node (lf 1677910037) (lf 963869282075574300) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 9150666047623862812768) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229124) (lf 122060555894810) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543)) (node (node (lf 1843361) (lf 8412526041208705155118) (lf 1843361) (lf 1843361)) (node (lf 14027399367) (lf 15234924564) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1802302) (lf 1958115) (lf 1958115)) (lf 3473761))) (node (node (node (lf 1630343) (lf 963865983540641799) (lf 1630343) (lf 1630343)) (node (lf 1062952877562298508) (lf 9298276004821570879540) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1728707) (lf 1044959921408114758) (lf 1728707) (lf 1728707)) (lf 2056371)) (node (node (lf 5436088337) (lf 125353251864666) (lf 5436088337) (lf 5436088337)) (node (lf 134702322458773) (lf 9372062994310682837068) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711884953) (lf 107761669537806) (lf 16711884953) (lf 16711884953)) (lf 1711436586065756220)) (node (node (lf 14563877013) (lf 1116994970222805020) (lf 14563877013) (lf 14563877013)) (node (lf 103366442483872) (lf 9372026979807314968678) (lf 103366442483872) (lf 103366442483872)) (node (lf 1908841) (lf 127554087092256) (lf 1908841) (lf 1908841)) (lf 3227943)) (node (node (lf 15369412773) (lf 7896125293534955274286) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 124809334964250) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1818844) (lf 8389501005) (lf 8389501005)) (lf 3375473))) (node (node (node (lf 1187973) (lf 1026919677798285319) (lf 1187973) (lf 1187973)) (node (lf 1071953480082833550) (lf 8855401027962940342330) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443285653) (lf 1818723) (lf 16443285653) (lf 16443285653)) (lf 16980549861)) (node (node (lf 1812127763) (lf 1117018060839911524) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675349635222) (lf 9298239994716249522262) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827031) (lf 7674692292762348781588) (lf 1827031) (lf 1827031)) (lf 1148555360443678942)) (node (node (lf 15944730714125) (lf 1144031961552699420) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512800755716) (lf 1022418279878557708) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404873) (lf 103365904662576) (lf 132506789404873) (lf 132506789404873)) (lf 3350935)) (node (node (lf 7046766631) (lf 9150593962542034059310) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1044959918857977888) (lf 121509793800333) (lf 121509793800333)) (lf 8523735087) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 102263641554972) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 9371783757939645825076) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159878) (lf 15235072038) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1085498367919587536)) (node (node (lf 13624369291) (lf 1080966174210916410) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9371972912422530613306) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7969840193544191967244) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 1237015) (lf 918829986595848220) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1144046255204073562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 10066837526) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 122056529363094) (lf 1144040757645852700) (lf 122056529363094) (lf 122056529363094)) (node (lf 1646665) (lf 1022401787740766228) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 108864268189756) (lf 1007727) (lf 1007727)) (lf 3277145))) (node (node (node (lf 1155205) (lf 136347495137287) (lf 1155205) (lf 1155205)) (node (lf 12685025445) (lf 9150593965840568942644) (lf 12685025445) (lf 12685025445)) (node (lf 14027432081) (lf 1022431477239513148) (lf 14027432081) (lf 14027432081)) (lf 111830139851395718072385586)) (node (node (lf 1187983) (lf 1080976069681348684) (lf 1187983) (lf 1187983)) (node (lf 93089501971846011145191444) (lf 1008918473160212556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438467608) (lf 990883187016384526) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9187586568371679461560)) (node (node (lf 2214797333) (lf 1035926877187244060) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 9372063005305799114848) (lf 12685107381) (lf 12685107381)) (node (lf 9003074083391570215076) (lf 6493992592248802672672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326231)) (node (node (lf 11476967587) (lf 9297969756748374245422) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 114362363281476) (lf 1859787) (lf 1859787)) (lf 3424613))) (node (node (node (lf 598023) (lf 1026916381478387758) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 918836584605384762) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836819) (lf 1044959922079203408) (lf 14832836819) (lf 14832836819)) (lf 9224480056518695862450)) (node (node (lf 11879456911) (lf 1026943867054456837) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1117010363385856086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558312547386998810) (lf 14899331086) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 139104127525053)) (node (node (lf 7969822190145161576596) (lf 112156226453532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 9298276037806919712880) (lf 12349472928) (lf 12349472928)) (node (lf 62129454243913) (lf 114360215797796) (lf 62129454243913) (lf 62129454243913)) (lf 3309873)) (node (node (lf 10847144904496058220550) (lf 8486466139891008454702) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 15234973722) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1974509) (lf 3482023))) (node (node (node (lf 1384593) (lf 1135006071070359604) (lf 1384593) (lf 1384593)) (node (lf 1369155862660497424) (lf 1008908577555562554) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098997070428668052) (lf 16846225512) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16443547829)) (node (node (lf 14161191059) (lf 1080990363466727526) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 9372081014206750490710) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287299617) (lf 103364025614356) (lf 53332287299617) (lf 53332287299617)) (lf 1148555360443678942)) (node (node (lf 33537319477269) (lf 138546787336220) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369576645) (lf 1022435872064864268) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 108863462883376) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 3825606697) (lf 9298194936729743179822) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1022413883442593828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194287) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 117656670355484) (lf 1335431) (lf 1335431)) (node (lf 1532075) (lf 963869282344288308) (lf 1532075) (lf 1532075)) (node (lf 1071978771065127054) (lf 124809335144496) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1085498367650955440)) (node (node (lf 81000833945388945089052676) (lf 1135009369000722437) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 9371981919621785370682) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 108861046964236) (lf 135804653068487) (lf 135804653068487)) (lf 66527500640313)) (node (node (lf 1252047976952643590) (lf 1026916379263352860) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178124557991190806554) (lf 8486529217773582450784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 127553416003606) (lf 1859779) (lf 1859779)) (lf 3326223)) (node (node (lf 1318945) (lf 1135043453861691420) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1022418280415428628) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 990910677894496316) (lf 811051) (lf 811051)) (lf 3440987))) (node (node (node (lf 1105927) (lf 139647037456412) (lf 1105927) (lf 1105927)) (node (lf 15906349233) (lf 8855464075059188760628) (lf 15906349233) (lf 15906349233)) (node (lf 15101206673) (lf 16845865020) (lf 15101206673) (lf 15101206673)) (lf 2007251)) (node (node (lf 1140973581) (lf 1008923973201428566) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 9150593979034708475980) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 990888684574605326) (lf 14564384969) (lf 14564384969)) (lf 1040507)) (node (node (lf 5972959257) (lf 1144013269854748700) (lf 5972959257) (lf 5972959257)) (node (lf 1548469) (lf 9298194966416557129828) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 103364830920736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211553)) (node (node (lf 1351717) (lf 837765194242801710) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 15234940950) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 14765572166) (lf 1663147) (lf 1663147)) (lf 3408231))) (node (node (node (lf 335897) (lf 1135002772535476270) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169894) (lf 8855355991966666555450) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 124809469689944) (lf 14832836805) (lf 14832836805)) (lf 8121131061)) (node (node (lf 14026940557) (lf 1117015861816655968) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 8855446079352376918102) (lf 12416508055) (lf 12416508055)) (node (lf 16980353229) (lf 84672327663636) (lf 16980353229) (lf 16980353229)) (lf 1139548160517701820)) (node (node (lf 50031738707979) (lf 1144026463994478620) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 1022395190134030348) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 999895885439959078) (lf 66527500738601) (lf 66527500738601)) (lf 3277113)) (node (node (lf 11745419427) (lf 9371909855430677545006) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 1022418281220735008) (lf 114912724082829) (lf 114912724082829)) (lf 16980484301) (lf 3252619))) (node (node (node (lf 1646761) (lf 963872583764852794) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 1116994970223067194) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 990873291277369356) (lf 48934106587207) (lf 48934106587207)) (lf 8121147495)) (node (node (lf 12013756563) (lf 1135033558995271782) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 1117015860944044122) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401054597152) (lf 114359142055956) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 1080987063388209180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027664485213765386246) (lf 15234859020) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803273) (lf 14899609648) (lf 136905372803273) (lf 136905372803273)) (lf 3211591)) (node (node (lf 11879653543) (lf 9298276001523035996206) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 1022431475628900388) (lf 14966989003) (lf 14966989003)) (lf 2089199) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c00381c29df71edc3f387f29df3051c0404ef7891e125c0cd4ef58f221cb63f4872c9dbf054476f4ee79dce1cc2391c7eb0e451e563ca87df1de71d040d44ef18eae1e9c38e4e3981d6046a387ce390e1d3bbe025804d05e53bb633287db8fce1f6c31b4eeb8fbe1e52774c73d0e2b1fa438a4ee78fbe1d02376c6830bda106c1be86ed1cee14f2772c3090d693b8e3f5870e9dc3054c76fc0e101013b76025804d05dd3b6e26786b4800f001c3824ed989761c2603187090f2d3b5676a8706885f0e9c09f84f7097610bc76bc7951dab1f7c3c44ed3809209c2768c0d901013b3e0aa80809d9b130425447a38d0a111c26a87a30f661dac402831b0b361bb2725c5ef0d0a392a765c2950526020223dc27f0bee09b2239c4730c7e11ea70dc6c71c353b263b687710f493b1e36386910bf21bc2723c6c51c8d1e363f3878c9d8b03940404e198d86057470c4ec38ee21db2760c27d04d11f0e3eb87c29d7f0e4c2a347fb8ff61d94373c6bf0dce18bc18b4ebd96161fb275dc60b04e609a275cc44709a53ade3f887aa9d6b1a0c2f686e49ceb1ec473a4eb38c820a9c238837100591b6e2e986da9d6310d420d4eaf8e863ab638480628ebb1f7c3ae47618f4e1d82755c447090d3aa638086e49d4f17a43724e498bee18723e4c7c90b451b7636486710db91e762fb82688ddf1a4c37746fd8dfa1fba380c6c10ff61ffc38086fd0fda1e7472485910da1399636083c10b9e3992752c7010fda1b32751c0bb08393a861bc83f09cff1b043d88e750f361b9438086231cfd3a7e3fe879a9ceb1b0426b84d50b3239d2375c6bf0dd53a761c98dd48f631af43fd87ff0e021bf43f6879d1d391bfe37f87b09bcf1b246f34e9d89ae13542c886270d953a6e115816515893a662708dce9d2f0cec6f74e9585ea09cc1a745858b6a16126ecc6c91bb13a4e227845100593a4609581968b0b1b242c24e8f8d3604ac17944ad8256129e2568647094d0f2e1e683cb00593a3635f86cb1cae3a2e35f86830bda1b9a744c51d0bf60e4c34b854c9c530f147144e87840607f42984e838ba63a0a742c51d0a420792741c6c906763a0a3e3c5a30fda1ff43e34e2b8bae38ac124827f03c93a0e33886da9d031bfc3d14e7f8fda1b2a195c6c9065539f63f8879c87930f241e3802c9c1b38343ce4e7b82b22d3273cc5510a7d39de3e088009ceb18b43724e738a3e14840164ac58d922b12738c6850dc91e1e3eb87869cdf087c19c8dee9cdb182c735c7ef0fe21f42734cdd70f9d38a62f18e289ccf0f0435f8e658ffe1bf43ce87fb0e021fb4365862709a5398e2f48e618d7e1b9a72fc7ed1cb71c0472d4e5d8a3617747144e5b8ff61b9272cc69b02560bb272bce430ff539561768e538caa12ba3e0c7e70f8139461a183109c9f168c3d087d70f91393614782489c971b0410a834502ba37fe6ff86ec9c1305747044e498d82134c31386ce8dcb1afc3724e4789ba19c436c4e458f36390e3fe87ec8ea71f5c3a94e418d1e38fe18486b68e131f343844e3d854a195c07e82ec85b700ec0fe81b503a10b46168864105b5069609b80ed0212069471dc7231c731fac39f4e37818e068207bc0f701ea195a71ac29b05d938ce01c829b054a04526eac6991ba9351e1d583a71a8d38c601c814d010138be33c82d49c5b013410d821d03c938ae0ff81fd049138a6364821f0b8134de0fc81f51a6d389e07981149c4b07dc17c4e2381e6053408a4e21893e126c32b4e1f809e0ecc0404e1d9a9e181c6a44747814e178c12440078fd61d1a000c00d000e0004031837f0e061df63f4877c8da71af43b2876b0e021bfc3f687a309aa135c31385910da5386e30086f09c330c7431a84d886231b142ec866f0db50c3e18783110101385e1de80809c2b180c2104b0b8ffa1d920bec17d1615384e151830503b20baa708c1ab0242066a707cdfb09f1383637e87fe9c1704ac0ce4ddf871a00b20bec99102fa05640ae8a99169b1b2410f8ac586720c9a0becb4f13222b1454c817d065a0ccc5a68ae78d8a19c46ef417d93222b9c380873b0fda05f259dc2f5069d05f670489f50d7e09f410d8b3b013605f40cf8e0b1bb62d32705ce0913ea09f435f86cf0cc6196c5218b4b06120cfc1a74b3b9c162d3436786d10cc619842e18a431676073c1254e0b8bc20d0c1264e098d7e0d142f782150dd637fe6f6831a958b2d3c4c88ae70e021fb46f28ac51699379633882a10d920cec6f286da9bb71b142f0867106861b6a573c7fb0f361afc6ff8ae70dca16646ed84d702ba2a62573c67b0cfa1a145a58ae709821134703c12b0951381614e82d89c07146c2974e018e621f7c38c4dff8d7e13bc5738685088e1b942cc84d29bfb0a8432b4dfb9bae1ea26fcc29d064537de3628ddf8bc21b6a562c6bf1bbe1b3c36886590cc619842e185cf14862cec5628df5839e37ce28d83790a6d37c610f8def8d920a841914ded8ffe1d9e3f887669bd70a6418b4de98d8a1b6a6f3c2a1044a0c8a6f2c5ad0645378e36285e10dc137861dc858a9bbf087c364832d06460a744c883351485377635f879b0f3a1c0437e87ed0ffe1b2c2c786e49bb71b2435f86e5054216642f784d713ea0564112832a9bb30a8419246f58d8e1bd26ebc7fd0ff5375628e85fd03c615322c2c6950ded160e2c1807f0b09) (q (ReplayFast.packedGroup 6 0x3abc0d04fa78e0e1c62369c65b1ea50c6636983189f4b3e94525832f15453e9619a833314213e8e03c837a9f430e3c0164f9f80ea11127cec1cf1f37177429b4f998b221b2a7cbc6030b813e5623c8153076e134276ac21f064510ae1d481fb1daa10aa7c9ce81100a1ba27c8c67d0cb63e127c7c6fd0d953e362e586610d9537e610f8df89f1708a41158e929f13071c1244df9866e37e27c3c5691e9d3e166ee84d30b22166472f86ca9f071eac3d486fd1bae1b2c2c786e49f03375c26985990dc93dfe74084d49efb12c43504f7b9cae1b327bcc8051d693dde73e84d29eeb0cd4366476f86d21dbc03143758bb60dd47014f73865a1b327b8c2f505a53d5e2ec8f569edf19ac26686b49edb1bf43f14f6b841e161a7b4c7570e093d9e0f787069ecb053408a4f639eba135a7a7c5db1e9d3d8607b81149ebf1d341b44f5d9c8a1b327adc0130e2d3d6633a8e029eaf19bc7014ea188660f142ed84db1d413d562ed8ea0850b0a1414080809ea7173c3654f518bb619d47a7c3791c053d3672286ce9e7f196c79cc5cf1dfa3cbe72286ca9e533af418d46c78bfe1b1a791c5df09be1b62785c48f09a13bf62238eef8782134a76fc5ff09ce1bda75cc20d0b0d3ace1468289010109ee382875704f53a3606a80809ccf173c7464e4389661a8271cc215063d38ae106858a9c331a2437944198b661062703c35f07291bb635f86ec9bff0aa4759442d808e10b26f5c51b1e711ff61528eee8fe30f0470c47a38d861e8a3f5c04d1c5506960b481a48e8f00dc3a3442f819e10ba3f4c5c71ccd1f9e28c8f3e8fcb1a6c70347df8d8637aa3eec0431c711f6628c8efc8faf175c79447d58bae3c8a3e6c20b1dbd1f2e1508f0a8f931afc72147bd8d823ae218dc6c3063514a628b8528821300c4084453d8a3214f20e2c0330389070e01981c286d700d41b54369806a0da21b6c03506d9028601780a0813b00bc04e409f805e027a08dc0430235047e021811e823b010c08e411980860462086c031021902b602080ac8157010405540b1808202c2057c041015d075e02281d683ab01140ea410f8062043a1b7c03506dd042e018810a8703011c1c04383808e0e0a1bfc04706fd0e1602383848dd31afc374453f8a3214fa3dac7f10f691c2e3fe870a8f671ff43de47778f9a1dda3a4c7cd0e911c4e3e687128e371f3438d47838f9a1e0a3a7c7df0e9d1cc63ef87308e4b1f7c39247818fbe1e023c7c7b30f1d1f163eb87c88f6f1f5c3ea47a78fce1f923acc7e70eb11dee3f387b68edf1dbc3bd47998ede1f123c5c76f0f311e163b7878a8eeb1dbc3c247578f4e1d5a3a8c7a70ea11d2e3d3874a80271fac009474d8fd61dd239cc7eb0e711be63f486f88e1b1fa43a646378fba18da385c7d90c6d168e3e585a280c71c3403147058e16018a381c70500c51bee381806280271bec0094771868a17bc35f815d042a37fa3b6c76d0ee2201c7304e798bce146473c43178d860c5a18fc6c3063d0c663618318863b1b0c18e46cb8d7a1b2a368c6bd0da1135e36084d689a71b0426944d58d82135226cc6c109b114ae28b852a8ddf1754797447b843611ea36dc6c50db51b1e36386ee9d0f146c7434df98d9237e2711c0391c45389e01c8e2683cb01340f24395809e0e52379c6c70de51bc636386f08def1b1c37b40a7806e029a0dec52103790d9628f8364822b00e408a454d8a3a1532298c51b0a6114d628d85348a9714742a545498a3a15222a3c51d0a8d074601d81d086f700f41bd43238d920c8a192c6c906490c9e364832686531b2419445338a3614ca29bc51b0a6d1b8636286e08dbf1b1436f46d98d8a1b62297c5d10a5d3a160268e848df31be4009442d81a20e6c2164f4b9b0235ec34f8d6c9e930e5428f83630cad3d1e32b81031e813d16229845500593d0e69f8d9d09ee368a7a0c5b90b6e02647394f3f8bda14fa79ec63d0c8a1ac279dc6690aea1ac275fc68d0bea14742b68ebe9e7314842dc81d104953b6e3358eda9e6f1a0c3428ae89c0f13947034d67999a09646b34f359a4a05ac6494f338d1a12a431f86b49dff1a3433584c10d6927de2f785ed13ed1aee3358efe8d731ae431c86ba9e6305a40ba8c849ddf3bbc01380f903ca0bca185c68f0b020c2c3594f2f8bea10d430e4f278cd613343584f138bea15fc21d86169d6f1db43b88f128ecb1af43b247ef842a1fba716c68f1e151fbe1a28f268a03140475b87ee803300dc0328019007601c4039868f06120a3c1258f091d4a16d42df8e2d05e204ac0c48187072a1082796c1af06ad3cae01b803b065a3ca614782509e4f17bc3fdc6bd0ff53c7e01c803d1e3d3c9633085cb0d9b1af43664f23851e087c1254f219aaa33dc1598d829e3f13242394f1d82de2f0a78dc039007619b470246cf8d7a1b3a6f5c2151bd53c6611785c09e2f339c647816f1a453c562fa843d0c393a962b685f10c31390e22384d48ff71b3472187fa8ecb3a943b24f13900e3a2a780c66d1e013c461478f089e0300e401d829b1e013c3e0f48c149e1b17d421e86169e170c241754f0986120d5a783c66b1e051e6e3cd87fd0f5213e2782c5f7050e1862781c3090d1e1aca297c51b0cd215d429747b98fae1ee2780c30905ad3bfe26484769dfb17b429e47078fbe1c1c031442d885a3b5676a8062800f) (ReplayFast.packedGroup 6 0x244c2648fb29ef33de449385d90622391c48e4f798622247432d89250992198c48986591f653dc622687e49e773a04344c7f70da10c9e72284d486230c4449383271252196c3444311864e24a41888689924a14be34485258bfe1bc2188c65f12260d0432e8311123d0c9e31386591fc60c9c4938525124a197448f85d90a5e248c7b8891b0a623bbc2b38e811ef22482297c327124e1494492865d123e17647f186230cb217a42e484251d4e200c3db86090a9e3dc429845259fc6188c297891f1e76248c2128ea70bd2173440187870f6e182429290909e7714bc48f866512260c9c49385d320ed14be19389271fc6188c31386590bb21b6448d8eef1d02201475389230a5e117c79d868b204d42461eb83c11235420e2f485c9084a182283bc3270ce6249a193c6631226198448f865b124a3f8c311865912361fa449185d10aea0c9a7f1c659122e3f8c3ff9083124e196c3309076a107420c48989170bbe19ca841cfe30ffe245c32c865f0cca41de492891f1f0e409e75a89209fc73f8c48b500184e6182a7f1c6fd1fc6249c32c8f229fc7196c330829d124a247c4918fad86f214ba7b8c65d0cbe247c0e789129e9f17a433e855b1e9d378e3388de29e9f420c7304df58bc637d272ec37106c9272640188010f721e9c29586a3037e3dc2423c5c70da11f46848880286e7073c2ee8248853f0c3435c429d8b8e0a7c1b989af0da21b2c196865b108e272414e8ed48f6b1ed43e849c3a04e20024dfc55b0a560ca435149bb8ab614a2423c65b0cc626d21b9c29f0b8e1b2c32d892486531ed43f142d18f723f8a14fc3291ea6188c3f485c70da20cb433186610cb2246c4d789b1108a211c4d289c3061a073c2ee82d10a6e0b4c089811106e60ddc14f802d1d66088412449b1865a37c24d3c54f1c811fa62f487e90dc90ca619485c7134e246c4df89af86661b424d3c66b0652171c2f48e7f0d96198433189a71376057448b49a7934e26c41bc89ae9363178c7d689af9386057448f49a7934a057448943298b8e17a43358df90da20cb436586230cc2198c4d789a7108621047c383791e9e26c44d5854f1cfe1b940ac8803078a41dc3e187b70a7a182410f8e5d06fa108c19483fb0caa0aa40519000a1231edc305508f8d1e0c0c71a508d8b8e1b2a845c66306621b326fdcdfb0dc942262e386630d95421e1bc8478a10b177419350839cd21822840c5810032020283fc0c10341070e15981c281fb1abc35582df0a9103ee07e80fb0cad41f6008800b01560dfc38fc7750e3d41ee2fe8268a0f303ac08643fb8b4a16cc1fa43f387f616ac1f95077854e08a4194507582120be4839c7610e5141c62ee8530a0df1cb408c506d805e032c37d506b818e00bc02180eb0e061c8c834c1750215419e076816902150186030805f00ba1e563ca84b6a0cb1abc1df85890a6e1abc82a85d10b11418e284861c883f1dd439b44198832107a830c07b09a1417e0728444a0bb01d4268505b87d6111282cc5a50b660fda82bc15309a1374e3038dd286d715441b550558d5e162a736c5c71cd9414e1cf8706a0a30a6c81446f38d2a1bca729c69b0256394c747504f8d3217f40f18548a09b16ac2df824887db0f7c1f685c085e307cc019804302663ab2174c2f10c920ba2825c20f077e1abc2c644658d3e0bea22cc45908ca195a190c0ff011a0c840b3504981fe195a823c0eb0215411614d8656837306e40e842cf8412009c07b82cf0a5a0742821c1092083002c04e503f85ca195a81ec44d0d3612a281dc08d014d1d2e3a58728a0730214055809f0e2f3b8c38b50378212400c08d5035854a00b280cd0190e311b9e6eb8b0b0dcd0bbe329864505dd40ce36190330f8a1da440186e6a06718ac31990319cc240be6f68316a05b023c06f80a69bbf3d1480884a5024e377a815c20503a139b673686caa0531a3c1754ba3806200d45d150278f4e1a8a812c68109661212811cefb0a5140860778118a03f030c0608d38a03b0224055501b819e031465850198e62046280bc6990a9940562f782150ff5404e1d38c5683af06cc0eb50119e8a12a2807c6550951381e1d68e06a01b1e9c400500b8366070a804c6410651401e72b86d09d1b3a3413650058bf607842a650038e461cba800c36500593ffe2f78e6085771d6415d4ffd83ea3ab27fdc65b0d9d1c4e38987269ff308941954ff78bde27b239dce9f0e753fd633e86e88cdb1a3c3364ff38d0a1ba27f8c1e305e53fbe2cc84d29fdb20143fb86eb0dd2163c7f5c6230d953fa62ff8fe78d2a1bc27d9c68f1f653eee33e8fba9fcb17847e64fe3837e14aa7f0c5fb0d2e0e4c2a34fdf877e16327eec5a1063d3f6e4b48fd9888e3e427ebc301053638ba317c62f1cc13f5619887de9f831a3c7e04fd386020d4a7e8c3391da9386e34a8e1a9f9f19fc3ed46738ce60d046f44fcd868637a27e5c2a303c93f262c986cc9f8f086c1264fc5843609b27e1c21b0b813f063358ee49f7f0c8432b4fbd879617027ddc6cb1cae1ba218cc33302ba0c627dcc33313393ede2ce84d29f6b022c01649f58bde27d23d1c15d0f453dd63318f749ebb173c7ae466d8cda3ece18686b49f63198c6eecddd1ce90c9e0e78530845708ac1934faf8a9e15226fac6751be93eb60e785369f570cd47d4c6630d9d1c2e38587ec9d5f))) (q (q (ReplayFast.packedGroup 6 0x141bf4709819a1c22887c1a31c76042a70bc0e51c2d443601a83a31d59442e04480ac96e32dc40bc816d16c944262dc851b0a4243f4053807701ba441e0e88248a20b12045de5103812639ca880cbcd09ee2f2a87ec5b921f92e865d08bf918520ad45cf4b8981822e2287fc5e10c7a3f3287ec24f2056093287dc60717cd43e61818544a1ef194431e836708ed3c3e1588139021129060978a3f81d6046251ec51b0a3a28f45208555147d2fd65fa8f0f1809402e15a900aa1eb04fc09b8ba8a18f3ab4393810a978f431c0d04b71978e05ac5b850f3985205e45b750f1807600dc12750ef9d5a1a7c877502b8a36148481550cf81a2030c5c44bfb89be0dea522d0cf14892e865fd8ba1055e2e6a5fdc2b105662fea877c75f05f543b61f580a697eb07d40f78bf4800f06cc00350eba1d605dc0b68b96a1d72e840b48bc6a1d3031c0678b74a10b42144c050438e46410a86dd0db16e205d45d050db82ee436a873c01b00ce029a872c24921c70b2c2a250e198ae13dc63050df84920c042a250dd8c7a37a286dc17916c130266048c2303d63052604c1f903de302265ac3b11969436662a84f718bd435e5d484f7174d43565f3816917952e565d284811729434e3e287690639434642e8c749e9f17147a7485d8a36147442e4ef58236334e77a84b690bb217466989878aaa156c4c350cf8aa22922865c0bf1d5911960a18464a1931c5405650c7a0de1cf22a2c51b0a421512842c51b0a3a25f42a9897aa0b7154c2aa8b209ed300840534be38a4e2f8a7a4c13102352ede0238043176d3b76053802102293ade32286510956100c2544e3d98ea318c34f8c3299a7146c28e89919322154c4c44ccd8a36148410481d0998b111c26a42918522187265ac51d0a3e123c1ca4caf9dc602725c9cc6318b613dc5f8499387c6243e1da837a90eb19143298edc893b00e424e486f8c8a194c176485d8a361474406c98b133215444c94799876a037c1f384448ec70d1475b87de8e57037c82d47098e0e432a2b2cf6904e9151610381d0893b03cc0468e7288df2dfc0ba8bae88b319bc370410d8bd219f473040fd8cee4212029c04300a632ba02bc709096d01562d285ad04d9014e023804519a232ec24e85410a86151423780530d6203f4359405397222e4c0228cbb008e334424e854508de1504086805319a60b9422c889a80a70434291804519760b7c662804719a212742a08cd90a72014c02b80550d3e15943cc876305f90436086804519760b7c6628b911726011c668849d0a8a11bc07d854119b20b6c65a872b19a61a7c43a90c705660454655472b808a32ec08682db196a2e445c9804719a212742a2846f0a823364172865708b2116c395446f808e33440228cbb093a150466c8545021a2e4c5c886410cea0b7c16d8cc5196a11bc669845908d21cae66790d11955127608680451976011c668804b17262e4417382e505be33143958497093a3bfc669867505b6203465a846f19b11cae66280451976011c6688e07199e2174335867505b632d44068cd908de149c669886f08d21caa406c203101921760238cd11c0e33140228cbb17263d241d883b31ede334c42e82db11371774701485d99b2333c65a853521a520361d9858888df19d433590d30d3e333c43a846f0e570acc655446581e20452086c0451976011c6688b93172219e48678679008a32ec0238cd117262e44395810d028e05248648cc519a6150434f8cd8821b1cac08684650cf2011465d804719a2012c5c98b9105ce0b9416f8e3d1e92195c66285410a8607740f08cd90d3e334c22d84d105ae13a401d8081079610fc20e472b821a20342328679008a32ec0238cd100962e4c5c882e705ca0b7c71e8ccd1e92195c0f181e11d8e113c42e802d121e0d1444d816509470cdc6ec410d88ca19e415580451976011c668800900a62e4c5c8869d21aa32ac086872b0f16128c0238cd100a6015c23e84970972334a86ac679094619e424e82bf1dfd119686a804719a20ecc66c83b119a60aac0228cbb0012014c02a8cab021a1ca43b082df08ca331286ac679008a32ec5c98b9105ce0b9432b845d19a9434e34f852711e11dde3bb8796a1a30acc293886e8947012c17382e505be1acc2a08f48893b12742518656a19f1274251903ea19b1cfc3918108a1971d040d350c980fa0e541b182e7207d431e0a1814719560acc6624f238ce23c8a812c44720490a9e150869905d908a61538229064543160a58114a18714dc1048e02a183178c12750bf829e389a4ddc65d137542f607180e506a937ee6fd84faa177012c024819c9cb7396c3f050b98b96154c4e4447588ee0fbc23a50b78d1e0bb285ac685088e3e127aecf5d1df942ce7bd86e48c433b2c30fc6210b4a187a858c6851f093f9e2f98fe69c8b391426c50af8d0212cc856c6cb1edb3db435047b38f661fb2855c7f50f6e1822854c3930d2e1292779c7071de537f63478dfca14f108c2a78608a14b156c35050a3855e14aa850c6711bd1427e3358f229bfb1b246fe509d90021e9c350509b8fda42666eb8eb49be719d46f950978cee073c84ac33f05a50ca6194852aa1273de449344ad89de12b2848c29b20ef1a6c1764fe389be1b7a7d9c6a30f4e1f4a723c5d31c8d3de62f08e4686231964188891d1ef2247c32e8665124a) (ReplayFast.packedGroup 6 0x3a54305470b85321c2c845507b843609f483d52178b8a1f1281ac2a3206946ce10d91b2a42b368c6d5869f1b050b0616086568deb00ec01c82d88be717cc37a52138ace3f82908c0bb04cd483e10d85d704fe46fa906c7db1cfa3eda905c5f5086a186a904c1fd03c946462fb9190a3c318fc25744538952129c326865108aa114c02791e0a40f35346818175194948162b3861aa3c347842e051d58baa10d48ea5203886a48061e283f4a3ff13c437a4fc3812e1cea37bc5e121fe3f0a349c6930c0213c437b51fd807a00ec29b50cd82d243328fdc1b5049504a60948455020547e62b3904e9f9f14647e751f78a9e186a8fac6871cf1471e27491c6a3e717ec2a351f1884614428e3c433238d47be3458546a3db0134027854ca3d716fc12551cf8bce473a1edc3c107b547a60da81e4a3cf179c2aa867f0a7d479677481a2a3c72a4407e8a0ea19b03b409b90cc8b0b155433f86a285430a842c247538a321d4a8f0c227044600b28efc67f0a7947760e9853ea3b713947484faf811a059a39dc10102cd05fe39d817e8b3b13642ce87da8ea71a1c3ed425f8ea61edc12f860b03a63eba8ecc5ab0b7e093a8ebc03b006e091a8eac3c507ed474e6798c9902ea34f28e8c17b1a79473e2aa860aa39b156c5a845858b0a0caa4dfc5c5137d472e1e084d8a393023c05351c7878a1e828e2c0630f0a10a28e1c04f072200b2727ce4f09b141ee0f1907a9fe31a647f851c18aaa2d028dfc24d20e63f128dec04b0092066a743d0c30b16380a6f0ce8703c914c62988de10a6d3a8e27480bb03311e863018ea28b470f042d187c51d861e843f84f779ce2111c7bb87fea3773a0426b42d18ab619742e287d1021a09cc40182d1049146e614785d70c393e2610e8f88a36f078c34c904f05d6153c8dac2f50d4546ce2fb827f0bae1864124854f037e46c62e586610a5506f60f081bca35f178c1fc51ad8ab646a64e1810ca1a71b0c86947d18bd21714086855b0fa13aee2fe904f03c6153c75d519f8fda166c8d451918436175c2e04f6387823d8a8bac6bf0bde08541a287c50ed21e8418f863509b13ece7d9860aa2bf3dec7304ebda1163af47ea410b826e042a840c57f2101377e2778dde8ddb14643764dff8caa37fa3bbc3a30eed443e09b910e8edf0e643b742fb82660bea888c047222141d609c9074a2bb05048cf51398cfa45d289ac0ef22b9449e0449138a24b04c48af51098b4e442283ec0c520f941ae098906aa0ff04f483f5065841e41926f5c5a71bd5069601881a4a1fb0eac8c8509586024252864c139224941a6062901ca0ab0e9489a5051826a449a805c1e9201540e609b9068a03f02fc81c41c383e6070a80dc20f20a9143e0a9850e937717144dd50058b4e43f2181c30320a13f8e34c90049f3b031480f4f8781a2406a3f3c6691f0d1f7634187e68fb304bc3ee47cb8d061f623aac68f0f9509e6061827921921d5248ace6f1229014e02080528cef19dc7ce45df8bbe3f8a8d5c6031d813f1e13f8fc6a3532c2c18b51a782ba135a8d2cec90639468e7068e60a343163c2c99030a12f0a6c18090969d9f082c76745358cea14d28cfc69f05f946763348530a33713bc25351998b5610728cbc603083546560a08706a327175c30d519182821a7c25d518f8b6a16fc210518d81be0fac81d518b8b4a16d41244e17841a385a04bc097012a17028c4c0e30889458606f9160a30f17d41e285d50b811dde3bb8368a12b0a6c84a5019a03a03bc80c505d8e2a1cb4055800b023109be03c905c84cf09bc2da826688b3176422c518584fa0d428c1c56d0d7146062f183f0a2f30a848bc517f860238d28bec4811b2d45ee32082eca2f30c2417651778b8e422a8bac65b216545ce2f88546947f03ac51f5047825e411a17dc2fb222604628b8c2a5020541262a4839482030404824516f810a45ba6f9c5db1be503d607a8e58a2df02fc04f516d874a3ab28b5c1b303a945a61f680a6a2cf00d41d08eaca2cb0ec4040515d805e033c098804322b9416e82d817ca2c7011c779516187ce029a876c0df21d9457e0b481a2a22f0acc88b515d9d5a09463998118848f091c2d68250a2b7011c863515985560be28abd019221545560a9912e8eef1ddc25b50cda19a068a8a9c89b03a145461f780a6a29f036c053514d810e027a8a5c20f0101452609981fb228f046417e91138ec21cd251fc12f222628fa8a2c085017e02aa8a1c5752283174430c41a98e7e06a2839c08b01a6029a287c3bb0a1e1342829c04720a5005e00b801d0101005600a801b0101410e7719042821f41cc087436186c20dea89fc00b013d03de08a866b01ed44f6346868b07291dbe023835d0edd44ee10785888a9317ec2a45067826e419a048c2c91c45023e04780910b81042e01881a90e7e1d0439187070012042a89cc2590159431e01890c6a26f252449a8331131944d61ae853b07010a462eb8290a26713746f15131889a12ba897c03701b60202896c401081a1702895c39906ba0dfc1b4874d0efd44a632d86cc8d8f13b43634f0d8ba23c32893c4810235449607682b30211448e015838f03c9448603d807d0a82162a88fc1ed05f114b629682daa23b1c1488dc76105f14466019813500860eac7fe511783e60be288ac44d098219ac23b5113a006042a888c7831d5a)) (q (ReplayFast.packedGroup 6 0x1baa736c3331301394e1808350953f2a7c73c4e158bd21baa6fdc5fb03c2107420b80b91f412d1e0959254953f095c736438d871a12ba54ec67f0b8e15548564a9b8b8e479c3d986ca95330c0472c475f8ebe0be2543d1a30f91270e33e89c3248129ee2aa8551168d29b69208a5d884a383a507c417138b0ec41ca494b851e4872448c5cf0c5a188c7978eee911b19ac7f2479f9cca3fb43748e810c5a3bba141c3bd229503863cf8a8709d20a0c3cf8a871c8e2a640708a6d14f61bcc54f85e9111a2974447c3c11eed1e7e3cf80e114da13cc54f888f14f6252c448479f9122223c0708a6d0f3e386454f8a7b12970f047bb85ef138a224e05d847a8f3f29ec0708a6d11262a7c54d86810966223c77e83c10f3e3a7c7bb878d0f5217bc75584fb138a045c0cf9224912717cc448c0e114da2a6444988910f51224e54c8a7b111e10940708a6d1dfa3a0427c8805247e2a7c2798e1909662a6a448cdd7247e3fa454f488f94ba22367918283953a0a0c54380e114da223425884b31f822a6a446ca9d05062a1c7f48a9f01c229b4342888d1532171c75387ff100a1bf437f8f8d0d9613e45488663084a283c6fa8a5c911b2a741418a871fd22a7c0708a6d0d0a2244446888f09f213ec06788930fc21fb47c68a9112962a6c32d86a10d4a1b3c2a783a903f604f48f183351d5d252e2e884230aea17d430b48939fd22a7c0708a6d0d0a3a7c6eb86e50b321ef453d488f8f523e0c6eb865b0cc21b9454d8a910bca17bc8a1828713890a0e1418a9f09d713ac379469386121a3c35a44ad82420c1c176438781761e8470a843907290a0e53d80e114da111c1418a910cc242c2141c0e114da1a14291828309b629ec52e894b088e173c77e8f911d022a6c3fb88051eea3a9c54c857523c50a0e2748dce840319f437241d986861b6a070cfe9153e04ac34d84ef0506223c44980e11ca63a3c1c68655054a0a8c01684a90172066c0cf81d9035e2a1a0ecc4b1070d03867f48a9f02561a6c2778283111e224c070820103b2396432a82a5095212bc258838d005a02e40cd819f035e2a1c1c3c38709822a6a1c3c67d1bf50386449888f012a04ac34d84ef03ca008c01382a322621a6c09582ed1126223c277838701c2066c05b83070101038634d812b05da13bc0a8808101aa059c0ce409582561a6c27786030176382c0cd80e10d26077c0ed8ecd202212b42548095070e195413687cd05d93b360a9808107620eec20c469389de394c74791ab071a089c81a40e18176180c07180e1245d115622a81668c2712f47b84453a0b2117c1fd4441889a3b32141c283153217a42f58a9f0d262712141c5e5050627142f791ff153d0a0e94d828307fb008c013816685070a0c05d84ef0bca223c449869b0256066c8cd838707fa10742df83cd04da3b8480843fd9126223c05d8283025613bc0cd919b070e1a6c2f2844107fa020410d815304da184c22942838506086c0ed9258a53702ec94cc4ef1c15466e277919b08320eec0a9844101014a5e8068e70800f07a40035295810a02b2333c6670db1449606091251dd2442a949c14b1c4d3e5e1e2843507e101d603a8114844b08947cb529181d6431a947c3c10f8948ee28d923aa3a305d48e8515d83f64572893c0c3224d41f61cd907ca0ff05b483f50a989c642a2902c5d12409490e19f9242a407175490146f78d8a1bda0dec2a30379406e1df901a8ce7174c339528d9c3e02040248418a173198485c49c98cba27223edc5671ea11e963cf87a50fb63b0c2cf831ca31705d480f4489808e010c24445d98bb247f21b9c28f067e19dc0e7837323161f5c110916123714a2e05d8e14a513179c30452878ab6263a942c3670a9e3d5a941c4230a2940de0759036a4ab1a5c92a4efb9df61b2a940c35f06f53f763b38e7d1fb949fe33a889aa4fb1c94823527b8bae3c1293cc0b701cd49de2fa841aa4eb17a430452058be24812939c42309f149c633a8f5106f2153c7be84709f7b17d47de4ef5826a3bd27eecfdd09b149be1478f158bae3c52852c65d214949b610d91bea4d3175c934526b8bc219ca934c28f048e462c124902d237149663019258a4cf02ec13e92658c063f12931c4b309f13a8e0d78ea2a4c30cfc518525f843617dc13f8268a4bb3b0c403876b1d02111c730859909b1496e518815d127942a622690a8a4b302ec13550a9897a42a27a7c4251e9d495e0ae91ca8b3b05742ce5255872612ba929ccf719ce05b40bc8cdf20763202928c173191d47c63508609096247c274ac5e71d29493e8d0915ea49b175c30c524b8eca0c5a2a6d1c30a9938c61058e30a493012c0248194a48f00f401b83f885770aec3f9524384fa490a8dac7a7236949161a183549f6f1fcc3f687db1d3e3eda921c21b06e5490633e8ea69c1b1f247068e70a47f17a4738523d851e1bba906c6c10dca200490687fea47714742c18c74a3e71a648f95239811a453a15ec299057948de139923585ea0d5a919c345021939261438e48a0630d142f7821520610ab629582ad0d4548c670684d489a71f6c3cf84d2a45f1e84916c5bf04d948ae2e986dea4530a6c18082eaa44f067c1ab52258176066a911cee7023948862da824ca43f175c125521d8bae093290dc3451ffd3ca679486cea433085418e4b1f8ab62c7a74ac5550b0a) (ReplayFast.packedGroup 6 0x14745a786450c7a1acc150855318e9222e28d8b451212241428e8b4f0c8a194c31e819f112e22741a582ed05d6051452e86b30542154c54e8ae103b627f40c3888a95c316bc2dc8e8d1d092a761a585af0b7201fc742818704d92976322851b0a3a18f42c182030d6a22ae1df8586913b067c44b851b168a16e4329863d1bde227455282a11156153c87f8b5b0b96198452e82d3037e14ac3bd87f31f723c9252ec6450b72146c2d3851d199a09247b78eb89157067c44b889d0542191431e86b2913b16e46f78aa50a362d1428e8b4f0b4e18f434e85530b0630ec6f48fb916b5225e28d8b450a3a2d3c2dc85a706120c042c182a10a8a154c5f78349069a0922445cb8f1882096c6114885877a1bda440c997134215544ce487d818e04dc0ba81a08f5f171c85947ab9c1e1b923cdd0990fc11a461dd8ed08bff17a42e391388a9b35346e584f71b89152e2d291988a131ec475a44ed96fe2ebc0ba8bf085770aec36644838afe160404040658cb62a7200fc065110e007c0278049083214246e74065803e12c4032888109da21f4027804b1a3a370424188851dde3a7c3d4854a80cb007c34d80648a97013c02484f908461062276c01f009e01242588419078a108c21084f90bfe17ec3d48ae11155019622689f8803f12c427488870f36228c442854b10fa224400f85ff14ba22aa00fc4b109d2221c3cd88a3110a152c43e804f009a007400d8065003e012473286910f5613e421184250836225c3d787ed1d3e3bf444084ed0922153445588179d6a03823d7c6d31f1a2274445857515911a4673e86fd1dde189c7a9454b809e01241e28aed112e171c348841b084613e43d787ab0f6e39f437e86cb0c4e3fbc2a5469195da225c2e385e50bfe17ec45580e11cfe3ad43ff88050dfa1bfc36884fb02da205a2a5caed112e013c02680490836108c304854f1ea2152c348888a95c342640704a5d8bca17d43728a5d112d1e6e4428aff112e13a444384b115c22204589887d084a1e6c77e4b1389d201b4034909f09a12b8657f88971ca2222c25884ed11563e845704aff8ba619c47e64aed8bea013c02483c51d612b86260889c8d23154407045f98bf21a448f64ac98bea16ac1ff86168f431e84470928a954315b48f74a49866a18ba51bcefd14fa48fc54149f98096013c25749ef814e175c047499989de065a4c0c04f22c91fee2df85ad248d0a865898ddb16ae1fec55082a11d021fdc4cc8fab1bf229223fdc2a11d021fdc4cc8333146d0a863fd89ef154226040ac84f3054126064c087fa93df1fec4cc815d13011fee4cc8b591cde2a844f78e7516ae26647378aa102ba0d0c3fd49ef9cde2a845ac8e81100a3ad44f78b4b068a41ec4fc47fb89ae0f042ef8ac88dc317bc3fd433d8bc20cf410f90090dc12afe0ac8e0c946f1b4451b86ce95170cd47544a378cc629243308b430b9e37d456449ef8dd61ba474585ef0d0a2d2c4fc8e9d15d90c7e223925d1fba0c7c3ff859b1cc1260626a84470d8e2bb23eece8b1cee1f72470c3af07291f1e14c866324950f7619f8e5284d72bfc1ee8b3513021f1c1e08e6f1516057413543cd879a02e421048df8a2e485a3e3cf23157d1eee28b85cb0f8e3c923b2c765063909ae8dd826a87bb3fa427843d987ba16441ec46f78a3a146c2c444f189e2173c55f85cb164637d451b87bb1cde2a2c198829909e2172c59185cf157e1bdc5978b3720621a0c3ed8b2889e339bc5458e6d166e39bc54584f1068a27bc83d8b2921361b42278cb3709e217b459485ef13de1bdc59791f9164619847bd44f1966e39bc54587fb042a27bc27887ed1bae3a2c83d8b288ff71fec46f8629205d237e73086230ff51bde59b85c71cde2a2c37b8a370662198c3f787bba4ce27ba37bd0970b8e2cdc7378a8b164619844c083330fde27bc19f8301230913c64c08e6f135e2a2a135ce6f151613c459a8e6d04d62cbc2788b350d13171c34446378c463a9a278ce6f151613c459b8637068a27bc1358b2f0bd2201447088df1ce20254570463789e22cdc40291fe89e31bdc7378a8b0d861bcc7638b2909e214645708aff0d0e111c31b86591fc91bde7378a8b053228dc37b926b16691bde7378a8b1cda09ac37b86290fee1eec3668b348f7739bc545829924d628da37bce6f15160a6451b8b2f0b8a425c591462f8b8e1b32135c7f71cde2a2c3178aff04d62c8c7288b35248628dc14c83310cc63f243b58e6f1516487418e426b8c5e0a1c2fb86f70b5616fc7248f050f762cd433983431fca0924296840104d51eee31787f70f76172c8d986611ee51bde31785f70fee39bc54586f7166a26042e58661229518be4f788050ed639bc5458fe7166e17bc1a28aff0c5e38e47378a8b243b05744c04601843618027bdcf7b23ff1bac3748eb50bde1a1459489ef1d3a2b82760c685216518063008ec0a3c702340164f939f26135a8d0c3431bc51db631a862d068a1db471c519fa342493c8cf86cca347065c049819aa33719e401d803905ad2a6614d8a98890b12147558381083e0462003c045000d452e19986cc9c871a047214fc78bae3f1a88dc5a5082d42c62df83f0a15b35d42938d50a0b30df42a987caa01b0d143e84feda2361cd27c0ce9f1f013e8633e9241201a42927b8d04f13b939d60ae8e749e5f1a144b54e79868a)))) (q (q (ReplayFast.packedGroup 6 0x16bc2db90471772012c484841a91f309ec622851d1c0e12848358bb891db09ec0ba8c4518d2264c86c80c7013644044768c4908263d02476c0ed22b5202e622846b18d1202647c8ed311d9157e5a186f68ab32da48718b6e807f00fc28d855f0aa6156440480628abf00fc28d851d11ce202c2af806281e3012c0784587874e10a476b84b6885f146c28e86f70b0e1a74302842e96db03340638b6ca06f04fc0988bba981b011c0228c0ca05f04fc7f7c13d185d3f960f38e8517e93ee68f2910a9713033c5c44a45806200cc5cd4a4398c244146274a3d8a3a28f45228ed30ab6290a75cc0ef1de91a9e13186a69d6f11ac16a4d4787de41ca13dc27b17e2317c5c84b2f8a36147c1dc8b2e912f225c63a4d378a42147c024808b005a194432981870306040a522c51d148a28f2632c3ad165d317e0c58c709873185c8684be598ca217259bc12f206d1a9e322865305e509e6042827884f709ec62286a7166e2f9461c851b0a3e0eb41bd851d1c0e02a42d785b7083a12845d88c5f07de2faa62fc3cf0b6e169c5b383f722de11ac388927d173130e65f2840317d92cde622851b0a3e30e41da8b3706f60f3c62f901f16e5317e28d851f076a0dec28e84351c0e0f3c59b80a918be060480f8eb70982160c42e8b7c987302a462285af0b6e147461c8fb88d4f09ec0548c450b5e16dc1be841b0d4e146c28f83b506f60f3c80f4bef825e4a4238ec7510e391a9e59b8b7e88eb146c28e84748c2b0e748ca44758c2a3ae2216c141096d09ee6228fef085a2f0c7f28beb166e2f9c062804108be11ac5f484751732351c09d8bef006205c45f08243047a2f7469b86a704f53f965b38b3508d62faa216cfef085a3f92815ce3d0542404e63a889718b53f9662280a918d23f947a0c993007a16bc2db86510ca614740278e071e82107423584a102053f966228c6913263ee60548f478b5e16dc20d4ddf89023bd2632c5af0b4e185a62fc5b90b6e026401e86450ca2194c325851d0a4218f40278e071e82049c6ef84671e8d10b60548c450b5e16dc28e8b37085a30e670384ef083910b67f7842d188a31a428383ef1f7110b66228b3717a6313462a901318723f945d5803118ca117c1f7847518be31b409d90ff048608f42708c03184213d40f886070859404e0b88fe51755402635a82eb8b5e146c2d3851d0b060bac30e4b378a36147c1da8b369fdf3fbc63845298cc2172c2944fa38a36147c04683ef1f4645427fcc04b01f23dca7f7c18517e111d6328851b0a3e18f41dc84749fcb11ac63247178e2e02721cac3b107293f7632286510096013c2554fb580923ed27e6c349168503c60788e729f93194431e84709f7343fc2704f1d80923c72470c51d0a3e23827bdc30108c93dce290851f006e478a131c1ff04c63a127b4c139222d333619f8ccc96271c8c83342d58ca618f411b82d5205507560f681d4920703040668b84910b16bc2d38b13110a240c30c48859ed2169c7828e49040622127b4c287061205141ab4ed38aa615441504e6b8c1639ac31741c18c8a146c28e863d03821aca707ce0f009a16bc2dc8ed31c1f194c7074f1d8072148428f809301e600b277dc17516d13b4639e81a09117194c31e919b05a60b5411c888a9d633a345298a17066624fa746ce8d066a0cbc5554e8d93460cc44a94c2998522f7c0bb90f3093a2e7a73bce53189139467288be49cdb39b41d583a918a539b68098c609327146c28f89929ca7315c29d8c0e9ca32f6c29d8bee9c9b31d460b853b18a1383e6e08ff89bdf31d46228527180d2ca65948bee9b83058c0b28e729a3b3d9426d8f6898830efc1754b35966a2e5e0ba816b172d2f8e107888485d7083437b410785d62f8c107810706120c044428545188216bc2d383470c392f8e175810717c616bc2d383470c312f8e175810717c61514620c5b90b4e3932127c5b90b4e093a5f1c30105d511d623a837a96b316bc2d3861c96af0b1c1264b359e3a2e622c4c1ff1d09051643a814485d7041c59a8b5710ea041c0a2c6450ca60bb417581450b5e146c2d3851d0c3a18641de80e3040642042c44b578a3a041c32286530a420bac1ab8293050e07923e3c3310f8d2d2e1de91b89687191431e86b4966f0f9c1bd43958a3a147c24b8394966b19143298293050e3a141754b2f89b60dea594cbe317b12c8e2dc85a704962c4e13f828b1d092b862d390dc953b0acc83a410795c2041c54e865314bb29747164ae1820e227631e8f02820f22740834a9d820e0c2444ec89d247514a677d852885730a6419882b8920f301c61982b3175d240e1018e84913b147444e855b0aa22d4a44ec51b0a3a47045a448978c0e3092445c0f11e811a9e5f790fb17b90aee0059038820f146c2dc85a70a42222c08382bb06b20c141809106857709f415d85b9020e37bc552851b168a14745a786450ca643fc1448b5b1d0a0bac9148309149a0a84198855318750aee28e851b0b06222c08383090a3a146c2c186450c7a0d640e0c6b5077e3ae2083c51d0a36041c2c183090c8a194c52e82ea820f0cb428d8b451206241c28e8b4f0ca6227417a83090602225c1a382a10a8a293433f865d0aa630140e08c23019a3f4487f8aa5133a2d6c14c85cb0d9a0aec3fa87f3020e1ee43d3827b0a520e8c353490981f2440a44ec51b168a) (q (ReplayFast.packedGroup 6 0x304411c838500c2079201fc80b000a079c0858c4518d2264c736827b0b5e16e428d85a70a3a148428f803f03ea017c1f7837b075a06a40f282df0852151411c82c7237d10a65cd8bff17662ff427b80eb1bbd06a6604823917e9017e002803f03de202c0858c4518d2264c13d81a9181e13dc02f41a984f6202c002803f03ea042c0f381f905760e1402e82df03510e1686d82371df62e6a15dc5b90b4e2fdc5ab85448353147429081e504a6098c0308b9b16d22ecc5c192951c022902030c23721f23f1c42e405f80be01745ce8b6b17ea15141558175035100fe405800500be01740858c4518d2264c13d90e1175a00fc2a282ab058e30ec0bb806116fa06a682181a880c3202c5d6827b18d2042c0028c451326438401f8545058e30ec0bb851b0a3e0fbc11c837b18120eb403082df148500fe02e827b188a2fd47f28c0504a607c416f8c23177a098c5208b8f0e66449438d8bd5252a3e8c5be401198c207d46004005988a31a42358005175209ec87a810b057600fc6228c691326314c0678e6d11da2f340088fa316ed0046002827b188a31a44c990f51752314c06782bb0062318462590530e8200440ba81a28577004413d8c4518d2264c0028c53019e042c17a8e6d0a36147c1d6837b08d6136c1e783ef21ea2ea42148b77070a05d43c488270e0d00460028c4518d2264c736827b0a3a43640088b770576381c250846b177641ac86b42bb821600440028b77188a31a44c98e6d007e09ec6228c691326436462980cf08d643d486b906b11da2eec0c79100802309ec6228c691326001462980cf021639b428d851f08d60fbc87a90d706f601e41d6803f11da40ec8804005988a31a44c9827b0b0e09ec00284f70216311463489931cda20dc01f813f0a36147c39280310e06018c77187230eea0aec1bd807911e223b4880801120762dd2008cc49207241ac0088bb907060b7c73b42bb988a31a44c9827b09ee0f3c1f78b7502ea027e15d809e8e4b09ec0028c4518d2264c23590d68ab31c0c77184ba800b042c6228c69132639b441b803f101209ec09f82f5000a0f3c23585590e4a0e1438380570e821e045b08b951756063c5cb81a28f0300fc09f82f5070a3b6402b88ed17ae1e040ba8b7309022d8c0c78b7a8f031a745f2472598d231144c98e6d106e00141e785af0b6e41cc20d4559988a264c13d8b8920e643a2002cc69188a264c7368809106e001225dc16b22990e160188033005e15645b0403f981a0b7c5db400584f604fc6228993007a146c1c2879111e210a43c487850e4a3bac25d803f000a11ac5d2803120ce018c5e48041176e24245c340058f02414c00283810aa6235c26d88b091e309ec09f8c4513263124023848118aa2ee40c78bcb11da11ac5d348ed82d229123c8cc45132609ec2c3c0bd171243a40459150870b04fc25b87910efa161c06780cd1712312460d838504c6394a2c3c4b70f2e161c8888c48906f3114634899304f6146c28e851f075a381c1bd847d08d60f3c1f784db11da43a441b48ed98d2311428d851f075a0dec1f7846b132609ec86c84f721ae23e45ba4837827e12dc2c3878b16ea2e9c0178175104e018a404c27b027e311463489930a36147428f8c5721c2033c40483ad1c0e0dec23e83cf0b0d202613d813f188a31a44c990e110122df45a18c57019e39b46278047005e3bca404cc4f008e09ec6228c691326315c06790e1027e39b42358bad006223b2085cc4518d2264c736827b0a36147c8178837021620246308c5716fa4384067846b07de2eb41bd8031075a313c02388ed80ae1c0c52187231ff2419c5ea4809988a31a441b810b04f640bc4c98e6d0a36147c2358809185e30b45b78b9f09ee033c1f7803106f60eb4615804700ae1c0c2408723176a419c7fc8bc490133114634899308d6202441b810b0c8a18f435b827b205e39b44788c69188a11ac4c9827b11fa314c5d48b77019e3e8c47687031626440247ecc69188a11ac4c9827b033e1a7c47e84f721ae2dd41f78fa320e643548808b89148b03b486348fd98d23114235899304f623b413580cf1712136c8398b749013191431e86b70b5e146c2d3851d006229145d482d50d3e186c40448f1988a31a441b810b0c8a18f435b89930b5e146c2d3851d00822e2c34f88f111fa185c7694b8b96ee351c5c548ed98d209ec622870300c61c8c3c590fd17522ddc8338fa3179920de41b81f903f607d460c8eb717f120de61881f703e6308c75b8c04821723b413d80c7188a31a44c98e6d106e2d0c235810b17592d0e13d8c4502ea11ac5d6483798d209ec6228837168605d42358b9e968731146348993106e23b413d80c7005e191431e86b7205e39b476b9163185520de476827b0c8a18f435b902f188a31a44c98e6d106e2d0c2358ba8968709ec063802f188a146c28f869f04d631942358ed9008e2e9241bc8ed04f6031c01786450c7a1adc8178c4518d2264c73681751dae2d0c34f88371de52d0e5a18c4a9daf146c28f83ad06f6136c84248ed84f640bc6228c69132639b428e90d921c2202c86b88ed185e07ec5a18c4b1c0e12848358bba968707ec13d8175018e00bc02390530e061c443919041207123b613d8c4518d2264c870880b21ae05d486c80c7005e40bc736803d09ee30b40fd88ed11f2312402387030e46) (ReplayFast.packedGroup 6 0x214e5ab8e6f10fd203e3f68b0b24ce214c5ab8e6f11051eee3dd880f10e2198c9338859116e3d4c3f68b0b16ae39bc44a480f8f763c04150865b0cfa499c42c85ef116e397c7a946bb8caa1aea3ddc7250bae22dc2e787bb101e216c5a18f2b20292d0e01b803b16860cb43eb4b4390b6203c2f787bb0bae22dc2e7915f0cfa1a145a18019118d2d0e01c8037007600f43ea8aa1a22a226242dc6610cc62d7a407c7bb101e22da422d267007200f433e868510b64454426480fa4ce210433185d70b9e00dc01d87d5051e3cac422824b0532084c92547bb8bae22dc2e79267006e00ec3dd834510820cc4845828f0fda092c74f8b0b0426203c3f888528f77499c01b803b0f761f5442247bb90162a842eb86bf006e00ec2f78b43051e3cac12582130f760f0444148b7a4ce00dc01d8725116e2dcc424886716ee0d145ba4b77901622cc2e59267109200dc01d8ebd16eb1f5443d4b73806e00f49014b43806e00ec3ea4aa1a4ce00dc01d8857068a1f5444448e98be22a8245bc725116e21c401d8df311d2172c5a14b6d843e43c2370c2150dc12d8e32d866310e52d7e405886c96af0d147ea4b43a4ce216473788950f8f08541a287c6965f00e401d8679066e3812594cea71627395c8464b0582560ba2548c679061a1aca522c5e90c15199e2e986668eff00ec01e877e9327086c75d490380862fba47ec6611ea51ebe2f487ae91f300e401e844d097a11da478c5e9111d23b633e8039007a11cc39384b1115a4a5c35048d7806e00f426d88b588660fca252c65d007200f423984dd115e22ec7ec85cb0d9622b43fa844d0f8611dc85484e30c7222d482c84a4916316342228037007a32a46dd83d51b9120de3f68dd72481209e7c787e2901700ec01e86750ba214da404c5171dd91e462e78f628f13195423c47858c72191c23c47818caa11da3bfc6691f351d2e44485d911411d2632d90ae8e8f021405f871725291ac6264866b0d611ca64638f0110d11c9e01c803d097a11ca2ecc66f0bb11c9614d830123351c4e34d91308d4f0eb49404587805e010486541c383861d2c864450d818a459a23ac1ff05d1116e0988bc6885f3b9c0d0438588b611a432b41a9870a11d40d489530cd6253c33e842f12861b94250ceb50bde038474e891488eb1ffc37e86751f1a2522217c3850352254c32c90b5128910a61598cf4884f3f8407041a99fce25340d489470cb219d433586711292253c4a885cb0ab642bc3638942870b19c44a841a98c7206a476f8952835306a4335894e835319e449586590cea19c44a4895124de25340d2c55b0bd2172c33e8ea7100644e44e187b92145042e43781a50352042c87f83850a1a0fac2704385835200141b386510b72169c31e8349069a09248718478834b06a408581a5070a10bc01b8d3682bf057c0024385834a06a408580370b5e194c31e8d37085208e41a582d7174246e4214851b0a3a07042c18a3d171e031462b41a58352042c1c285a70b6e00141b380bd034a008405383f10a36147423184db08ea0d4414781c10b0638f413582a1084e316a23ac23d18be10a20d2c14b0ca618f40d28115085208e41a582d2870b06a40858385034a10be1a68429a19e2e140628c1a870b438c0d4810b017a16e40108349069a1d1a0d4c0510c8a194c0d4838508520144085802121da2faa214c10b034a06521c2c10b00a200141b3851b0a3a0e145f384291ee60694026804f1702030c5ee8239058e2ca472888e688530014028810b070a2f9c8c680f302bf0d9c31e815e870b014406280d117021a9c5ee41a997ce03140688b8117ba098c17941a5806e148428f8fb482172dfc0658c5b034a2dfc06480bf02162e120d2c05b00a22fc2084c00506ce3f2202ed0f70009016e1a6886e80a3014406390e901822d7c2058b7a80a306a4067805b000a0d9c28e863d006e08e40288b89047a2ffc024808b04c630dc7398c0f01d201742938c57070a10bc5e5842901e204245d38729056a1d840d2911f032630b483290d8885f08e45ff849d20162e9a214c05103521a9c5c44385819e01440d4823917fe2e240248037011639cc074823d00b61d143a48727021241bc5dc4109986e00dc084405d819e06a411c805117fe2e241318c0f009200dc0458e7301d208f461b805b00ba1d143a48727070a2ee4084cff901e243ac5d382b502110e1602d906e80bb06cc02e81c480a303045c880510c7a46340028367009212740afc65108f101460248037011639cc07481a9058e08e420584070ca606a41318051000a00d42dc851b0a3a304c6018bd3189a31b40d9835d0a4e14ec82a8b050efe004c195815f15210b1e1de847485770d741bf427b80b604620d4c0cd019e240c5b68c1b011643b460f410b8816308204fc1f903f607d415d8c18800b3114002845f18d101867718723013d017e06390670e2612ea01fc0ed221d00461cf8eac800b09ec622851b0a3e31a44c9800507720dec23583cf07de0044106805f007e10bc5d4817516ed017e6228c69132600141dc851b04f6067c5c9851f17f62cbc2a7805e8023311400283b918d2264c28d851d00222d647b5405f92f614a44c14011988a31a44c980050772004201fcb7502ea2e9a008c6450c7a4022002c27b0a3a1484085800503ce202c01f8c61002207e40fa81ef183a))) (q (q (ReplayFast.packedGroup 6 0xfe600c837908a23a4c1e480a307f11bc671983848dcf16942d5841a8dc304fc09e86a4838706cc0e142d78cf20b5a332c019206a3a3a141c019050515660178558807f030401f437f81823ee2006c71b0f0602ac006837e8c6f07c412b916a8c1b029c120808e80f301e403b858a8bb30ba47e582ec8b4719f43418b0c8977031c25d405781a2015a12cc25b04b235922c8ccbf196e095c665458d884a3bf474f87a924c514ce0ae831c8a4b33dc0ba8c9a8053009401481668853178c11080a304950ac60498166855f05dc787425f80663ff212ac1350235091e3b58ec31d021fe426c85910da101ce2f08247049a06dc0e8407180320204767820d0d6501be00c80e51c2e3b3c359403d8032012c77c40198e4a006201bccd91b6609746b540198032499c7f488611cde229c10a8037122201bc1988299007a24142e3883d00e2422a037c06f0032149443c406f80321a5443c403d8e4e0ce400c803d1fce202c47a403d9fce01bc01e87270032229c10a8299006e006448885cb0cca0cb441e86cd00e31fb4585831d02ba234a037c01924ce3f9c430403d80323f9c43c4037868600dc34a86f10b4a16d48784037803200dc79188bc806f0064446890d0bb223d401e8037120900f61e78f790bb201bc03880730c0a156c458403b8d82168a01cc5d30c3900de147860c803300dc44680390e4a21cc1a185e121e2087c44c8019065e20d200cc637006e223401c83430bc243c410f8899068a17644778019054217142da821323ae09cc39288730bde1ca43ef867b0d061da412f88fa807300dc01c833b0bc22db201cc0370e4a00ec01c82730c1900ee33e80190c6e22544388729065e20c201cc0370bb219f4392863704aa0d0c01c874b10da1ca4197882a807301c400c8073006e176434e858d0cfa18dc2f780390cba17142ad87d10c163ecc1a287d310c61dec214852a806f1c9412a887704aa0abc48586e70032240431b85ef006e00ec01e877f0ff6043447988030bba1edc299854f0c16183c2e484231cde22ec45083f50dc24762157c2af007200ec3dd82b119d11eee31b80190efe09544808e6f11421f7c76188071c291dfe12a87ee85630ac418487ba8dcf095431b8039007a09cc8eb832d06721f52157c2550c6e00e401e82af04e61f5a293c16f1a490abe12a87c504aa18dc15782150fc90abe12a80191202203c3bf88f30b8a00e401e8819055e1f3c522852719f60ad41598d93068e3612157c6370bde09541848e6f11420d1437382af0f75206612a80191202203c3bf88f30b8a18dc2f78039007600f467591d7215a0ad419c860b11421f3c1a286e6901f095448582550032240431b880f0ff623ca407c0190cfa09544808637007600f42ee86770a6e14cc43b86590a9e39bc45083450e520abc8d447fb84aa1f443f7c3450fcb39bc45047d7a3ae0cfc196833910ee1f5645086e10e52242c342911511911f1639288768f7700e401d8d53056a33b2394c2992061006600c8727806e00ec3eb401984aa0d0c2eb87270032242a393c255006e00ec37087d511411b8633e832d0c6e09548188299067e21da31bc25524ce376c42f460d8686475a214c2af08510f461a286e084ab1eec9338039007a09541e887ed1bae1834424923f115a445445c810d068a39bc43d460d8c1a19841e887ed1bae1eec2e386370e4e39bc394888306661fba394c3d10fda375c3dd923f1d3e00e401e8e7524822a8443f4727a47e00e401e881f222a490441a463787a21fb46eb87bb108a3a9a306c03b1be60f443f68e9f119e20ac73a8e6f11110f4612a87bb0b8e00ec8468f8d0da2196c331832d07a218346f9886d10563c6c4d788888c1b00f4459867710cd13c631b908c87a300ec45c8df311dd095601e872904aa1fd43698f5311fa2d8c33b88ee84ab01bc03983d10f7618141e78445006e13c42128729194200f46db83d30076355c62c85e90e4e171c35f92670f6e1f14304860d0a9e149c29a88ef10ae0954086472989e21eec2f48727247e499c01c803d222a213478088690cc642343f68b0b10a51c9e21285c710061ffc3db86fd0c1a1b44139832d23ad13c61e887bb0bd21b8c01c803d0e4e13c488a88bf111e232a393c7bb0deb196c41b908c8d7710946e244a5878a46ba1e8c037007a129445a8039007a129423984b107a23c7c3dd85e9007622e432d88ed1f42153c29a88b2894b129447c83d10f76171c2f484db103222bc4568e7f0d0a3aa40ae833510f62cbc43344a587a219ac33a86bb09b6118445c84a511651aee335865907a21eec01c8037007600f4239872709621aec317832d0dea22e43fd90c08deb19d47d088d711651aee3dd87ed1bae49043dd85e91ce2231a1e8c7bb07a21aec32c908c8d770f443dd85c70bd21aec447908d0cb61984468877f119d1aee47c8039007a3d4c368865b0cc60cb446388690d761bd21e8c3d10cea17748fe43d18fca0f4447c880f0e521eec2f4888f0e4a21aa407c7ed1bae49043dd43d18fda375c3fa87b70f721eec2e385e90d7e499c33c866b108221b4439855b13760434305860907a2095446f47e5901e1eec2f4888f10b218fc933885b0fca213242dc7bb0fda17a444788590c8218fc5858b5710b61f9625e87e490b73f4443f48598fda2c2c3dd85e924ce23e4407888f109a) (ReplayFast.packedGroup 6 0x155c59e47898c821e222d6c5ad21611a5634a85d8976702245be4819820620625d6d27f05b52e560668b948e231c445ca4b8b8262488c0d0471181a22e2a04ec085005e1c1c388809c9753148432b4ba7809a07fc0404b7583f62dd258fcb1f04d52e966138c250cad0db61d0836c91df01244774ba1809a02020eac1b303a90bee07782fa87530ea46e4839f1b790ea61d4839b1b852e7e5cf80c7019e32425cfcc89019634e25c8cb91196202fc6444b9d903e11e4081898095231a3c5484b9b8092034c0404b959f3a3e1c65e4b1f8aaa2c7a5c8c0c7018231ea308c3bf09a1183e308858f0c1d2e3e2e3865b1cd517f679286612045043e0fb810e85ff17f48f6410f8272043c17f4b8b818632ca5c4c04f075a02025c2c13703412e0e0208cac9703030c0648c788e2f1c5c8a2474784b61d1a1b1c36308f12df605587151da12dde6838b2f1a3d0046023801096eb0eac8774083810632ba5b9c25b01592db606f844496c71cac3cc83bb08ed2d7e077827a801f003c0ea4b518baa3e5a5a1c6691c050156782828700a92cbe268847d16271f648019046961b0ec424b8ae982921342461c48111852a863968a40953b12bc18288629537169c2db83f4950f41a4524c71f05750b1633c82c50cad02b60d08ee9015927d65038a29068a26a24e4c12f1fda2902115c22b005912ae34b84aa937f05ac0b48c80937704d480c43d59b8a32941ea8db8935f07cc0fb8d508a4f149c64943d986ce0f624c0c371005921a63e991ce8c130afc711422590d208921ebc5c90f6e1e1c1eb92850c11244633c851d0d324112486c15101c60a0a485c55506490b0633c82c09213113425f84768d2301243484905874e3ae2238c6410caa11c2480c5b10b76106a1c0d0690e3e0e0247fc3e701be0ed40a5916121ce020401281cd121d1e5609f879491f70364024815505051c2e35e870a91f3057418e8ec90f91226610a889891eb267458b889915e123ce05d819482af06ac0ab48ef81ae0202476c04b009a0ba246fc04d04060202384c13d0e11235e3c38e7d0dfe0f6a21fc18306a910e621f84390101234e0c586e68d1b05cc65344418d1a1102468cd251a5a181c69a48cf82ce42ea465c15d1c19005e00a801702cd21c63b38e7d02ba469c26a85a110e1232619787288f8306ac0d6848287b70f042e4842507b6135a29ec215068a0c6a23fc32d22650c9634087c10f4e3f3c29e847f0d410aa60bb8c8e82c70aa40b183248ef719743bd87a70a561a8c0df82f505a51b063608e4e80fb01f47cf48c78412083c16b48bf8b92109494448bd8b9e3cec77e47a18f4216fc1e581df235522ee589923e91432284784442b8966390c2aa842a84e3078c13848078bda17a44fa46e1859211922cac0ed153908ce06f8233011e45a21edc4fd02d60f6a18bc331062d10ae06786a50d421b8421544d38b321654269462d8b5616cc1f0808f229d15b67bf856c8c47188c3168806917317748ce46eb85360b4a138c5fb202e0e3c05d8271044e088c42b802d024a3fc2374c68b0ad219a435945718d1615c4793456d8dd222342b646e98ada201470a8ff515fe0a822b6c8051fe620147fa856d0fee3a2c37486eb0c46163c2f786cb117115b64028e150fee22ec45f86e90dd6188c2c785ef0d9622f42b68e9d15dd22fe4028ff2917b27ec75f89dc917720147f988050dd620143fb858f11763fac37448bb900a3a2c57488051d1627dc47f80948adb17bc2b68ebf1ee122e65a88af31d3a27fa45bc1412239164e0ae8592916b0f047228f52916702dc0d6819a916307f48f448af895a384405c8856915b468c42b48a79c024512450c4ad10610f3634c85fb23da3a241c981e102560f3441e84ae91333bf40ae91a4912b06b40d5808091131b049474365903e0d92441c5c7200e48fa15ec663057921fe2ba8f0c90f71a3c18486b50c821ae40d78f09095a212428a48798d5e0d6243bc4c91f810af6019803106620af2439c7df054121c631a831c90db1e9c72140038016000c0628fa7015509ee09987ef22263892078c0ef0e2a1cb413d910a80330064078469180321a42435c019121121a600c8e0e90cf00646e044838032120a431c0191301218600c8dfa8c430064310485f80323b3242dc0192519216600c8fbc90af006481a48538032470a426c0191d9d212600c8e16908b00647c548418032404241ec0191e890a1600c8284906f00646f5483580323aca3e6c0190f9920c600c8eca905700646ff43cb80320f2a1e4c0190791207e00c8e9290330064739480f8032387a016c0190059020600c8080861f0064187480b8bde1f9204ac0190129201e7a684d48ff700641dd8ec48fdf04cc08c438789d20e1a030c0c700c1116e077845a8c2b011c30a431f8d0a0c7a003c033000d1f963428a86807f05a401f42258d920892286c0410a19157e1de855e8573198c15c47df8cc629223b6c5ef0ed91f5e32d8a9a8e9719743a542bb87320aea3eac1e922d51f46060910a8f8b02fc94a4129854a04a23ddc67921290b4e33c82d285b319e416c42818502076c13347a98cf242e23bfc67913911dbe3608fb68ed719744df47698cfa46a23a5c67d23591c9e01a876e8e4b00641df820d1dc11c260fb87088a5b19e4296459386663ca218bc6fd0ece0a648458593062d)) (q (ReplayFast.packedGroup 6 0x6141cfc16f11a10dae23e8c2318221f64396873d183a21f4601425f88c232b462b41378fb20034399409d86921aca031c0470e06018c3a6877506d5000604e8001192635dc6ba825f198502766548dc31b76097c66c400197520e7c0fc809d000204dc6408cfb1956097e15d80850e3e02aa000c0530e0e000437d87190efa02ac15d8cce813b014c67e8c9f04be334409b809c966f32a4683918b19b1240e64e817519f50dae1ae836b0705097e67e8175193d0286098804319d6324c6c08d750fb2031c0ba83a50e662cdc12f8903055635440f782db1ac1002e0668131079e1814395800b1952341c0ba8b728017033409880430c0a1cac1f18ba9079e07e45bc8b95190233ec1d287030df63b8c396811b001602825cac13100861f640ba873322da32725bcc0cd0262181439583cf07c62de45b98c8096f307e406681310fb2240c39683a50e7a38dc64e4b7383421cf439f872d1dc644fc08d4b4781de10bc08d48fb81de3d2245ccef7083112ee25d8e368ec72ce45468a390ec62caa445c48f18a121ae2c18fdf04063a2242bc493178d1ea642b82ec8bfb172c2fe4475826204720f4c30508e9075e0f481d6825f04bc83c478597ce32c2316c5bb0c5915f62be88b88c77012443544858c6a1212037c3bb00dd16c62778b468ab319fc3d44479818e15620d2c65f034911a6025888a881b2e546d6427582d62de20dbc1b704ea0d2416484650122266213ac1b7069209d2200cd452256350a13ac1b7097e09d402481550802083c05b8080880306dc13a8c090c0a057c260844d11f6100406c840d17fa3f841e78c8b00c211e431d823480c3481c4068ca91a9e341c030887c84eb06dc1a4827509de32f40cd808d01f232ca13ad20704e911167f0880d194232a213acb811b5e32946818d4d1afa335409b8b72836f09d40db846918d631a45e643e5831235fa13ac4911b9d08462d885bb084106de302827506ae06b40db812b098612fc17488df181106de0af84c1097e130c226844509de322c85d80812532101c0c380b92262495431c86430c921e142c18b9d07ca44b40dd81b704212dde4068b76997b06542498198996f18e48f0426991be09a213acdcf030a0d5a057c0c3015e3bc413a48a7994a340c66a8d1b114e1f6259bcd0f166e33aa659c33902cd32c62db85af083932be3208e58995b1b247df4b73810a2dca617cdbb185e35d2650d01f19b1326633586b284f7340c6c38d7d1a3634c46ac80ed056609ea648c3c523012f1e6e38dd31afd16d62da8bc722351e667198f0311be40a2326c2e911be3c0a23cc15f0f3211e4326823497ef2fdc66a4c8f8c0648b48cb4c8da27a0d7c3c24c8b8cea421a644ce631cd229122dacbc7049616d420b4a0f8a3e14742db85af141d07360e68bc898ff260c2e38c7e990b3694697816d1a952fee6428bfb19ca05b466e4bfb990a05dc5fd4c8599e634f40b48d28958b0f1437383f0908b21145624c838d0a1ca245cc1cd117131fe4c2891d1306251c3e3893298fb38cc1764c7b9a9a32940b58d3098f303cc0b34c65877e3a1c2c14c61861a0d6262fc3bf1c5531666028d3a98af118439d4c55951a0cbc51c4c4d818a03446614c1389b6144a065c3bb1825032606480cb1af114962928d3e984b3c5c4dfc9bf184a337a5c8cc8302ea336a5c0cb8117210e7e1d2839f1b69312e6988d0302de32921fbc3c507ed31266548d4f02ea341a622ca3f19d530ee0ba8c92986f3524650817519fd30be3038db68e1f05a40bb8d2a846b178c11a85c089771c3c25d4c2d825e04e46884c2b878a465a5c0c0cd17010fde2f183f708be0fd2612c175190d017e6548d071a9e017c69a4c239a3e343c3038d18972b181c6d94711972a1c42610c8df05d1306e1848c1a97ef407c6524bf597ee2fd469e407181ba01c260fc469179930766498ca90c0e328260dce1b0d293066036806909a130466088cea982701f42684c119a0e181c67f4c0f814e09140474c099b8a35f43038dd097fb0eec2224bf997f235322c8cd031a9a05a4698425984b216445fe8d70980b33ac0b48d249807387469d4c0187ea13825ffc3c51ea92fde5fb8c9902d634a25fbc16d17ed26062d385b707e10f261e4898106c908ae114816304552ff612e8d5c9033194c328881897f705c46904b9f940a10945054b8380862e0a11fc23f1e310b061608b9e97f33cc466e816b18fd29ee03f90608a0329ec58f85c70a021b4259acb3516ce2e5e5cb8b6102d22d925e6c38505862f32477c20d11dd2fde0bc8c8497eb32340b98d2097df24cc4c18331128d267e4cf894f066224ea12cc2590b212f9e65a8f4697cb2e9c1744241846209042e04bdd8b4e16e41264bd5a302029a2d2c5a52441261e5ea898719c92f568e9817902ee31fa4c3d1d119192036302898710192f160b48bc4979b053c7b045318bba14c21fbc5e307ed2a8655087208653171432e832921492f2e176885706e21e225e4c67520e12f1e2d591ea86cb0d940164bc5970a38ec8334bbd906a0d3a59fc139218d29ee53d91cd167d2eee0708a7323ea2a525dcc6630c5d2ea60188035005e31f25cfd15303722ea22aec2dd0cae16e42ae4b3d973e2cf25c1c04717052e7e0668b9e967b2e7c06880c919150186030873e8ac30ec4785455d84da3a122abc55d0ac2) (ReplayFast.packedGroup 6 0x292e18f8da8937f0c248c1413b9bc604ea477c15d1a511dfe2ad877e834f19742ad85e92482270c40182f50f6e40041a7413b834e00345a6813b0326104c2058fd3063e34a46cf8d131b2a23bc6cd413b834e00344df8fd308ca0c7c5fd8cf31a52367c69e8cc71b1a26144a3813b068a0dfa4dfc1a703291cee4c1898512c63f644b841a7832200340c78fd302b2069a18fcbef130e31520d3ce6f24ce069c4c3831f13e1069e6cf8d3d027e34f46898cc701821cec0d3498797de0ccc19a8a0a91df120448248e793aa27c47ec89e091a315a414f48b986660272456c307069d229e2a7863a838f0c040e386ea863f2a3451c8b3905320d1418f486b8d022b92415c68f22f116b663f897e8a9b0cc404e431f96020c7c57142318cc6037e14c8764801b15341aa800d01ca0d4c1058f7b007a0ed4239400d9b9e00340ca840b0a9901d6067845a801b00340c78dce801b373c2a680df00ea06442018353217a0d54718839710d6003203ac0f3011a059c11880f3207637e403a423182ce08a4456882b07920dc419184030b59037e6e7819101be0f3c118898717ed08c606f854d08120d541188c6b07d9037e2a680df0322100c6e58d1b1b7e120445340df81be1532456c22902c600b23a1c481026d00366a68dcb19aa346c6df813f01820684240800d0e85225e82681b50795222e1a28e3888a71a9c2294431886e10c4187486b9b4e35340bc8ca490af352c0bb8d0090a718e48bd477d9d1a285c1998a528eeb3e9449c899b0662253206fc0df20751d8e34785d88e9b19e4822473ba0ba1cf238fc0c116f91bee0a08b748db33a3449f4307860e0c1404046d78cb63eea31dc67d1cb61a8a30dc65d0d45181e884808d200917562f48e0c8b77172c8594557831e423a29bc0c11765149e33090b28a03173c3e3449993fe0d14553432b8b72194c433832a87f710a41e440e781ce0fec7e144979a66329c0b78d048147028c1e44269851e02d413444958ba61b62175c5af0b4e0bac30b4269843649ec2fb826888df0efc1dd861a88a717d4210444599c2095c6714417877e0eec30f4401800a0e941cc8c4e87d304ac0ed82e887532a8c525872913f50e56024804f08310e4e0f0802c870722b417640b58bee02d47e2436f8b9e0f42158c5d5241509e612d827883871d8c4f8406395460d144fd406196de2d945b08b6903862daa005ce4d11cd00060008061046e146c28e8605065a0d1c1a581c12476155c031800b18d1018e00280350a361474302847d180e30cc5f8923b18b607d409e8051163e1094031888b18e1002e302851d0382317c258842307761cac82f84631e46146c28e838108de002a12fc215007501861a18060836f16ec7e1409d8b8e0f42030c4ef1d32000425f84c3013a0d2c0db88ef1fc202e411e84ef098211341e28453082e125c24a819700c2117c073825e836f13bc45c4015897e130c00a409f9a0a05d4653409d89860272030cf51079e066c03080f31c4e0cdc158409d80020eec04e834701ca2f9204ec0010292012c1dd88348003000487f81b7000219141b790130776118c302872b112e001428d851d0c7a0cb42588383072631d45bf809f074a0e54280809d17e10e565df906b175d0e4e2d785b709260e5431d842087071814000836f20260eec0db872b112e146c28e832d096213042318381172e140491d43818a361474302880d24750dbe30281b70002117c31e85a70a3a1304632405f85663542000c001077e017c0a981ad11be0d24582436b9ace095c12d8cba86d335b468789c919d50d961cd83808167149c675405f8166130400081b70c0a017c230845f06d20d9434b838286cb06dc3028001098202cc02f846108be0da422683bf0e56118c23e836486d340ec03b8245048614dc7ef436588c232b422f808d079e0c840b3873b174a03a407c8ba3178231745f98c47019a3d24021813107421cbc399874d1d5a0dbc0f385231fbd017e02f836b036d017e0db845f089a11840598001098218141c18697195a017c1fd80e70bc63f0a073c5a90b760fd202fc605000206dc22f84c108c20e0c26183bf00bd02ce0db836b0c0a000405983572096090c6f940b386d206dc22f84c300020efc231860506ae406c09483931d123f8c02688df07960d9405980e68707160c2ed8c6486d318142608001036e0dac435845f098611841df85db00be3192160c853226103660aa835681430d741cc8382812f30ec675405f9d1210dc46f4001836e181419684b108fa13041b484230776113422f8001033e46247f084ef079e0fa47a884df0a0231dc6dd912b1b86125c24a8405080e067404b825e800306dc26083690002181430384e10dae1b142778bfd01b201dc22f844d08c20eec395805f09322c34160918f0495017e1b480010c0a13bc5fe80d90335002e2808d4e800306dc22f84c309820da41968f5109be0f3c1dd84630c0a1cac21184b108fa3f8402f8b81088a0ea42808001092e002a02fc3cf0776118c302872b080e100402f818d16ee002e5c8800b0141017e02f89bf1019181e22f8f5709c10ea659b8d4e86d306dc1b4836b868613821b4c857079e06dc23e8c23178e123c1b583ef08c630443ec83a9185e1cbc3a6836906ba36f46e186071aed0dae5e38c23098206dc60e84bf0986118c608836b165e))))) (q (q (q (ReplayFast.packedGroup 6 0x312113cf351a7503161e48055018a492414042238bd23fda108cbb91d5228aa062c88d099a133c1e4805524920f54108808f013a29dc53480c515190276047839f02ba2c0404e89e08423492433588f30c06084490880bb04da0e5c2de85b90446089c40f903e87ab223441a83fa87930f241ea8055099a133c41488311e110f561e4896312fe25c44c285e9157d0e7e047839f07a90f261e4841980aa3c421e4c88d02b20f2456f8b3316622bf43e48e8108320ccc19a8a891bf228d220cc8050fee2cc45998adf0d0a1b942c786d0879305641e4841915ca2a3c59c8b030b8e111c26a8e810fee3dd46fc8a3a883305641ea85e9099e133420c868502b21b9424b8e0d1601125e3d888cd1069106602a841909070cb41aa441982b20f540ac839e87930f245728b3916060ccc22384d51d021a221eac5e907a90fee1968c61063d0f262f483c907ab2b4c57185c71cfd0f262f48e0d073e0ccc580439f8d0a17a470686e50b662c021cbc6ab06ad0e0e5f68bab02ea2dea185cfff1bda14f2142c0971a7509162318da68423133c266828481b746f41c1408f92fe2b7c20c8b3280ab3fa40a9808f0c220154287834d0c3e0d2482b83b70762036c0c28dd911a642847ac830123e6091206dc08f00aa0d2410880da848b0c7c3218daa842308446ec40db811e084404784b10a1e054c308805506920d3430f8ddb01b508461378c1914f6060c42f408f8612015602a850f077619ac0718153072e084402a850f077619ac04780e302a642ec18580808423015428783bb011e38640a9918904220d2c122839f02c608a40ac818302ca0f24027883487930f1421083c90bca0f544604245848a006c00e88ce848b2124783421180aa023c108839f048a143a1eac8e51c1a23321cfc50f21760a0619586b6842301541dd80e30a1e19ac0a98397042109662b98c98842301541dd80e323120f14287866b111a023c70c8153217602041ea819d073e0a043478c9904f615cc1088799060609642d6872b092d0fc612d825d1abd0846108866b193203ec1048e1307f50f5602a83bb02a6038c287866b07a90e7e2d788e108410e560ee854885ef207c6fe405585ee015482b828f082d015617b81ad02a60e540c18181073e054c30f80550526218c4748762872b0bdc0d6808f02a642ec24184cd0c410bde0a98fe905ee023c1ca8725077e06b442d81e711be184435683f088332a2457e8e4b13d90fc60d6864d015f061c6bf8cd706d602ba1eac1870c990e5e0c0864c85ef06b4047839505ee0e5c53d885f03062d321cbc2f7048a2d3417bc08f072a06b4783826b20ae29ec42f818701760bdc196834b178e2ccc4bf8a8913da2bf433e877085ef0edc1d8927f15ce47cc17b82e886c710641d88a0f005241244e28543036f10742d581b6848b060441541b99d522bf206dc26b1b5234cc6d8831f062a03f45478a891f422a12047c08f0a1e038c0c4815301b5023e0478185031606240a984f307aa415c53d85610c220edc373824521421b9c7ac890102a60d8c61583c507e2115c0dc436389c237448f98642848b2b2493b41b9969a49fc17482f70d32244463e82ed063e06e412242f783ca190c0e3831f1b5509166d58cf71b06345479081fb1391023e0c48153011e143c07180db87762112062c701247d023e1a5818b018a023c0a980db0ac2323a06dc1ad0312054c12240c5831613cc3c280db011e0d2c0c2818902a606b41b1862d048a09ac82b845f0ac218441cb841706862e0c469841b1eb213842fd83cf0c8633646838d8b1b92360468f8d35018a00c46168b5f05ee4712321c26b163e416a2d9c5c7200d1036581815d151d0d8e0d684f301b6023c1a5832d030a06240a9824520ae117c53d85610c22105c469920109c20cec8f985d90cf60d8c5998afd12fe27b43b88a8886c730446118363147d0916230824487ab06b40c483d487e710346b943d58d1e054c64c839f8d5a0efc326436398220e7c60e40db88c6023e04780db0696062c1338153191e15841d88c8d035a09ea06dc18b0696054c3c28603191e09b42b085bd06c5023e04780db08ce0fcc1a5818902a631f434790570c22105c60483d515790d8e3478c1e84b327147038362848b133432640db830a023c1a5818b031206b412c864702a6036c2b086110a8e091206dc15301b609ee7b788df193109661a585fb0c8e09161228a7b0bb1091606d85d90406326206dc25918962472047c18b02a6036c3c2827b08ce16cc122808f0c86324460745b381b616cc5ea8021067e0452323c68f0c8e18e47ca424583161e1406d815320ae15841db88d312022b148e4408f8f0a036c0a98857014e0914635808e90af0f1420d8863193215cc7038c9084f706141a58189048609ea422c66b0c991c5e05f90188dbb0a3c92646b78cd621146fe43b38766448446f45c3800a0d9c54d4207840e0ba22bcc6a7039a2e222bbc63d0c8a1ada229c5790aee02021dcc2a3216d04ee21a85f52282243a084c3b911bd03ce0428716801b0424006845302761b74446826b245611642ef86df0b8603cc6428985034f258c4bf895911e225c2079c1a701e636920d3c98512f6069c4bf44539cde215a1b0c36108a5292e7e9831e90af3f4c52540f39a96215c0bc80f31f5e328a525c13b001a292a586c08d18f1) (q (ReplayFast.packedGroup 6 0xa640628055130a258c34286bf111a09ac32f8671092a25c41098104818b023c02a80c5130a0d040d340c5811e24cc4c2897f0bd201544b1868512e21b942238801111a0154047898512c61a144a382990d7e20244bd826b0cbe04143a9845912fa0cb483d872912390156047822312c601544b8830b130620a44c2833f051e03147ec826a861725c44c1898512c625fc2f4923f111e1ffc4ac86fd1bea3e344bd40c5861a0312181c3450615088e1118b4d0605093632486b48447023c4b1830312e220a443386c9049a056410f91870bc626141118e0c8607023c4c18933128e261c18192671239072e0e584d8860726146418962849b023c4c189330cc6258c4ac8f3912e100362eb821f169a0a3c19c800d04990bfe3318790853f17bc75442258bde223a006c4e121ce48e4006422384460f14112408f9cde023a140c15d11f2166c7064213888e134a0f1c2990cbe072e36187a483732004920411385fe09c2047cddb011d0446223925681771a3c18486b50d7223b4320857f0f822282047d267042602ec5468887151e023c02a829b03720cb40888fd71fa60a3c3dd909704d6044c0d681cb150a02040f180e10ab23ad20dcca8d1f8206e432d826a842702ec546808f063e282c33181b9951e27042f78a8d0372038475a870114ed084634285ba83732a3c5348685151a42cc2e785cb14b21f6c5424111865a0c7c186828f018b031463040bb80aa023c05d8ae324ce2ce447189f1068a06e4196831f1fae071c7e08301051e1eec84b8113022209ac7e981cb164a06b404081e3165607942a982e9030e17d41e5843b0dd9078e2f886990ade464c1d79172837327c41a286851ffe1ffc3b3853d02ba2c0205dc0bb03c609ac19983268177499c05d40c58f821ae205dc0c503c609ac05d88e70cb60ccc1e88345037102ee1358281066602ec39488e683c701547e040c5811e01544df826b018a078c1a288e683c709ac32d8333233e0a6405d88e707a206e610a85cf0b96164c55b8df515f102ee4d68a210bde232c515409d8aaa2e3a047c08f16722a3c199809d064e09aa047c08f01762b7c544817d0bda232c57e40bb811e027413580c501762a3407085c70aaa070c196831f212e0a6c1ee8a8504e61dec43440bb811e027413580c503722cac05d831f24ce425c1ee89f1164a09cc80640bb8aaa490440187c30f6e479c3e581d306fa105c4f88603017646ac90885bf04e6106c211860e80af05041ce80568387196c3d741178532242a047c11711ba2cc4544833304e2023a08bc09d04d6045c54685c70bfe0c7c84b87bb07ba2a140df82730ab646c43da8a44822f027413581b90d32045c196831f1fa645fc83d818913e20d146d8411795c603140e1829b248220043c687a7082e27c46ea91b71fe20df431381170915070e47180c507f628e20dcc09d04d60ccc2ff409d80aa06e45728a8f03862cb4343809d14762ccc2f38b390666084c3df86fd108d027659686870a322ce459985c70cc602720e1c1b9151e2ce41998055038623445938f250fea1ee459c88d1164e198459985c7053e153c29581bf0f75070e0dc8b33151e2ce41998a3b05322ee43f68b0b03862a3c2cd840d0639070e5998a8f16720ccc51d8bb90fda2c2c3fa87b70532171c4c989f3081a48620dcc05503c60a040dc8a8914d22a3407085e9247e200c3ff87c30dfa1f7c1098a0a8373078c14081c3166205f419985ed0371070e0f1828100aa17a437288030f86084459581c3042719e472083030a9e47720e1c1e304222cac14085e90dca200c3db8055063e28e40e1829907922c9433489a70dca1ffc3b388030f8614fc0e991ab1602084c29943c98aa21714305827301764992108c2810bd21b943ff86fd10061f0c02a83331d5208442f4829f0606153c0e9853f15f508462f4821083c701540f18a8914d22a3491f87ff0dfa1f7c3368a0a83c701541fb8adf16621a1419983c9053e0c0c2b481e31642088c2e585268793237413883c887ef015433683f6882f1dc458043f7863e0fdc57188e314721a141fdc72904e227c21fbc5e90b8e0f4483d89ad13aa198c76043d58cc61c2a1e4cb33151227b46418a3480ab3fa402a40d99eda3fea062c67d10d50276385844716050156062809d00aa0a3c20b80d909a1069e2ef81a6813b376c062826b0e7639bc062826b07920c9c933809c864f1034193409d811e02749208a770e022a32193cae516722c0c7fd8447064d0f2602a832d14950aa60bd82a882ff37142318c36818b14bc44680c4820b137c4b8888f12b1031606283c9096210645a6898512c6260c4bf923f0ffe1bf4400878d0d0a251c8bb893312e23aac08b908e818b22341e48b4d07ee031457283c900aa04145fc8467094a0f241fb8055018a2b940828bf916722a3c199810715822fd4581840d1eba2f443318661183e28ec59386a901f9041626684cf16720f5404d8b39151e0ccc5608591020a2c0c206817f1df90fde22b866b018a041c6fe80c516720fec2708a8f066613342678ae511ca103458183f7088e10dc26a80811d0215f43fb8f25164d0fee0628b39099a133c57284e107ab2a3c19988e5014a10345818081088e15f426a8b271d021fdc792427597d609d45e7439fa1d62f821cbccf71a7e05a469542818d0a1a0c56e40c58832) (ReplayFast.packedGroup 6 0x9c632d86631449044e34c91f30a920e3c1c940a786722d3476a835506a60594304828d014e044a01dce6f0075091e33582f6847717a42e387df227228ba116ca510cc62d72111d207217e31ea10cc54f0ab63d4454b42178ab60ca201dc0551ef200ea02bc15d0782015c8ba41cf93a2232c4e740df842a0d1481940578c4a072a01dcfe90076037c02a8aab00ae471c5318a731502111c7778e81100a41ec40b40578076037c02a8aab139613a40d781cf00ae298a0e7ca73044a2a0206fcfe901bd071669f8c9b02d634aa089d25305521492082cca51b4e05ec68140df80aa00ec06f40f98d1615cc1ca40df81be13a40d78ea3244a46f41fe802901f20f2c138838681bf037c27481af00ad037e43b81c501be280c4ee89e913ee232a06fc215038a06bc06f926f022605740e78b5b15ee2d5456885eb0b92111c28c8104839f27dc79b834502ba08540db8e6106021ffc73e876711160c6c31a832d24ae0d3c3758acb039e08b411d82d11585044e58e8b15161e168c55c8113068a17242aa82ab06020fe464441c5838a280c4ee89e902ba49bc70685e913f5071606f848b022606dc088c15d15ee2b445298681088e044474681e2836f05741a285ef0cfa23243f28a2682272c7456c8a310d0a232205bc345016d037e5798b5d13fe2c6424c80b782ba202a01dcfe90075023e32d86a0807700ec937805480cb19f43428a70807700ec02a8877011e2a94554865b0b8e015454186cb0fe61e9c3fa87b714ea111c34088a9114a13a40d780b701c2149c03287d7239e16144e684b504ae1c246a040b7835e196c2e38a830d961fb474f87f50f721fcc35e84e90916285c1568a971d4229948e581590332065c83984651849023e04782a114de3f6453e408f811e038405b80df0cb6423206fc3fb212e3e3454940b78d061fb46eb8ea6811f171c0d784e90916037c5388a070cb619f419a8bb90fea1fcc3db87a7011e1a6408985fb0a3a13a40d791bd0a9e156c2a4854714d6077489183890cea22bc0408439016e06dc0cc40df8916171c0d784e90d0a0c2c53f81a70cb6211c3fa87f30f6e1e9c06f808fa4ea023c35040df8d32044c2fd84e9035e46f42a7855b0a92151c53c81dd22460e245e488af010220d421c80b7116649e420e81250486225a047c4b12505015e2198c128077015c20d803a80af015434c8113083606bc245808f00ae153c19981c515ea2bc44ef8adb1452196c2e3821502ba037a0e2c333038a27f458b8a4d088e057414c82472431071619984df066617ac108865b0d022e3c31782730fe646d41ab4057835e1a642fd91ed09d215242a381dd071e0e2445784390102144c28a80b708c2015a047c055091606bc34c811309d2023c26b869902260ccc2e383d113b6212c427829d1352274c32d867d0fea1fcc3f6829902ba1edc3ac87a716160c742cf8219042e0f54224844b00261be43c98745038a49d435086a3074e10b20e2c6990bf647b42a7855b0ac6151c0e2838f07120ae445788352469023e245869902261a1424b8685035e1a6408983330b8e17a41e888cb053a279c3f9865b0f4e023c5c792370d45023e0d78699022617ec8f684e90a9e156c2a4854713c607741c783890cea22bc21c80810a2a02dc02bc363033100ee02a81af066613a4293805700762bd45788aeb13be2b6c32d85e70aaa08545c7859304ae1f5a01dc33300762d3c1508b170d0e196c223815d1ff622d43f98acd0f4e10cc75084db168a14447698f7c80770ccc2e3803b14020d044f5403b8b8e0ccc10a85eb044600ec32d86810c5e1fd43f987ed0f861edc3d38e9f16160c9c22b87f1011e2b1c75084db09b22d02193cb11067e3a5201dc5eb042a171c1998b1b16a6111c0ae84570a321a1c4238247243200ec3fa8629159e1f0c7508b490aa22a7a111c5eb042a171c19986bd0422196c340862f0fea1fcc3f687b70f4e3a7c585811707921fc414c8a1d148e136c2aa91f0822f2c4408b8a3284230ccc20c8a511636070e3f6829902ba2c2c90c4057900e070c02b89d915aa0f7415040578666171c1e889db1096213c4eb829d0cb615543fa87f3171e1f5c03287c30f6e1e9c0f580570f95070e40383330d0a232c0e182a113ca196c10883270445070e2e383d10385149e27481af237a3a8c912802901f21e820e1c6850386279a279c65b0d020a641e48faa89bf28044dc89eb0cb61a0414c83c9177113662ad91f089af27641508a23094b19f4464448b8d3213a40d791bd053648a48bf84ad03c2077424544978542196c85a822313c9122e21c81250796218222cc8c71155115e199844702ba091c18d41cb8c6218ac31981ca87bb196c10a83450b2507266f9927103920f7221dc67d1ffd015e93a80570b09106e43b8054883329445dc82a0882f28c446489e8881b153c2ad8f5116110f263f68e9f0fe61af41e443fb90e6284a1fcc27324c20d3a1fbca4f119227fa1eec5e307f10ab63d3865f0b8a156c15688088793111c2ce43418cb60312193d097160d0c2e22390b51f22198c5094223866623241e885c71459084e41a8356834f0cd41998a08820b0f0436040c58d9a1fb474f815d09ae13542d086350ec9023e8f38257239d01567f4808f018a3a0c02a408f811e01544c280c50676069a062c0c500aa19cc04789471266))) (q (q (ReplayFast.packedGroup 6 0x362032c03b09ea041c006877d24ce019457b8a29156a29d44ef82710b9e0a6410a876502ba2b6a032c03b09ea041c006877d24ce0a3c0888065146622f450e4065807604442fa8fab0cc61fcc3fb87a70dfe019425980cb9c86153c939919280cb2b3c11f8aa8801b17d4364821f1c52003419c894b04de27ba02bc0571e460192062ca1f140e26a44fa815d0eda15b203eca6713a6129456b406580fa015c1e78063007639bc93380c500ca032c5128a270cfa09c459440cb8196197c33e8b2914e623244ee40c58d0a03141508775020a0ea2062c6850bd248fc3ff8e7d0dfa031408b815b1fb2232c50a415b94120b44199823a822f1a1450980a51cea28ba062d23f100a1bfc3ff86fd10021e9c3c685e90d0a1f7c16880a5088e17544658f77204a12cc931865f241a1224243815b113e0f0c1cd84fb0d4a04cc215848480fb015c7918e6f00ae018c01d877d24ce084c156807d16b60a8458b8a4d09e62a9203ec77d00fa285c5298a511466029e32d85c7018901f63be807d014e1a0408b8b1d088e05740f18cc4822f197c7d584f30fe6103443640a784222d7203ecaa91556171c10c874880af018c01d807d014e499c0d3805700cb0a84511867d022d015e0328057144a287c50c827b2481015e2f4832f00ae19f446489cf13a609ec100405795ae2ac44ed85c900ad01960328a6714aa09ec75341a7834e06f40e58a2d016e26ca0e5c685065e0a64464828113c906f653e8a5f044a271a0d3c4f50bd248fc40286ff034e06f4259926314da2e7c4658a1a837b284c4658a2e834f48fc40087a70f1a17a4342816f0966197c7218a6d0a9e15540d388c9039d069e52b80e1204a0df48f9416f8d0a05bc46488cb13cd05be53f888f14c104161858fd91459029e6f284f509c20ce45a680a7035648e47138104822f29bc46489d881970a845388af30a9a276a057ca13149e26d41998302814b0fdc553407d80c600ec05280af24ce01f457a8a2915b62bc455a8a7513be197c197829902ba0f042e482150bd6072c869407d80fa29445198a4d0b1a287203ec1bd065e01f455d8acf088e057434081e309a901f60de8299065e0d0c2f086c50ce2468403e89fd042a23d203ec1bd047e197c2598299065e041c27a84250b9216344f582150bd6045c2fd807d019609bc22f8463186a47246c88cef192a0f4c0b790d280fb23540838d9900fa096410e41178b1a1b0c58881170aaa069a10ec5fb0d3217047e1821d1a4d09661ff8da0843b088410e902d103e325c32b816f1c6633c211fc299065e2c6c44c8a00837b2a0c5528a650b1a2aa20d3c7d3117d02be0528063007613d43be926709c2319c08880af15b62bc455a8a7513be171c2f5825e815f044427a84e1015e0ab2088caab16ba044458e40af815e29445198f3f143902be27a8fab0fda02bc10884b309e6372c58b8abb01961aea057cdd71d3e28dc53240a5843e3a5c01d84f509c20ce44d88da680c7018c91e80af014a499c44681a714462bbc4ec8ad5066a3eac2f787ed1d522c2c3118e7b047d069e933888d1cde069c1528a26834f22347379267034e0bdc4468e6f24ce069c19a85c70e02198c75a80c501c214740de41a7943e2b644e985c70f8e39bc53341219ea2429c5ff40a5815e018c933888d0d0a39bc052877507520c2c516829f1365029601d888d1cde0f1409080a5142a28c492d85d4814b48fc40286ff0ffe1bf42f485e311060ccc7c681a71c1a0cb40b68865141a13f42be822f06f237cc211889507ea029411c88ac824348fc3ff86fd10061f0c40085e924ce223473786850d7e1f7c16884471196228c09085710d161f9c12c8a9510120a5c18480f9095a22545de4121864e15f41178120864f223454a8bbb1012074c14b8e2c84b32234451825880c7018c18ec5f50bae499c14786dd1e263a942c081218612048218dc68505a2223c4658a6280c72234031427b90061ffc46b880480c702bc01d8e6f00c60c6c933827a86371dd456a8aef155e29bc511815d05fd09ee13d8a1f144e28644fa879e84f709ec56c82f793ba29cc1978e0884f742243fa87ed0fee1e1c74f8b0b0dfe09ec73a83db14a909ee4e98b5714cd018e737803b015e499c17b877500c60c2c13d8a1102ba28b2031cb1500c61e8c551430b8d0a3eac33187ed216a375c4f2921b14f90bde91f87ff1cfa1bf417b88bb1106422431381a706663bbc50242f7a47e1ffc73e85e90d0a0b444658efd14c50b4620b8a80854b281c45c89a884f713d413d8fa5066648fc45d8a05173e200c40286610f0e1edc37f8a0d210613f42ee854f02f20f645a1427b8d0a220c5088303136508fe4ec8b5714dd08be334857b06e904863478120842729d457b8a2915b6277c57882150b8e0a64331815d0ec902be93381070d1e0c240de8f6f06121a3c0908289061223b4347812100f6084c0f380770cd609ec3268189015d017e02f8d6c824323b42ec88950242084a0dec30911da1a3c2fd857101f222547848353042608dc11784ad037a193c152823e857301ec47682e918fa07f42148bca855b1df44e68a0313d626e44fe884702ba111c31182990cc61dba14ec02911da059c09287a884b31a2c2b882ad053a22541a48258855b20d41a38eda853b0d5c187843105390aa621b829d814a49e211fc3cb047d) (ReplayFast.packedGroup 6 0x38d437582e90d3248220b2c3010dd5057613588d90aa6236a0abc5af0ca6169c1a482d7199a186203ec143009616dc418807d08861382069c5af0b4e034a07fc5af0b4e03fc30c413b80da01ac37b412f97e22ebc0ba823d16fd04a65ed810b000a00d45db87050ea239440eb4127824e2f7c0998bb0824f04c409e8bb4821316bc2d3861906ae03fe5f1861c81a7124c06940e7867e000203ec4e10bc601f206bc46d1ec1034e2378ae8818b436c5b38be102f62e62051c2e9054e079203cc02300360084110885880530e5c014807919cd027e03b807b1db9024e05184e0805b04240e2400d88da38cc2ae82f2800300040d6800c802b08ac0b2802c801b00540a881cf001a04ac34d8305011b11348988863095100060068015039e023400080932489000609d800d002a073c0468093097a0002049c155041604ac34d8e6f032e066c8d180d710c611542574001801a04ac0468001044603140248015011a05540e7800d01a6022c0ae843f06423f441fe883d0d362a72000c0c5011a073c00a800d08c605740ab8e6f060a20dc0aa83050d221a6c21f80010126117c024844d097e118418381290542039c07f82dd0546049c04f901b1891039e32b84e10b52039a04fc69b22621b1c23e866506b60e4404f855302f904a634d9131082a0a4204fcb3d050a04a40bf836d0ef21dcc3ab872d04ee027c0974157801a023406280150092034c0ab415d839e065a062c1cf0335023600681cf011a0314049815a811b023461281cf08ca065a046c1cf001a0574046815b82561a6c737815a82bb073c748800c818b00340e780c482b70ff40b340c59cde041c062401183de00420abc4bf060d04ee18480148253240c6a1410982124944691410982da05e464340db8d361ea206cd23b120e28f2014c70f02e2348a00ac1cf002a003401481ab035a04ac34d82e901b212fc5d34029839e00a203cc16d19bd018e1598d0c802b0d441a1800d1dfe00341ab81cf002a036c03181ad035601e200ace6f06ae04240c081cf035a06bc00684e10d360a7417480d9085207f400a407982561a6c72c80d905d21a6c898878910c601e40dd4109801a04ac00681cf2176036c0ce869b1cb204a415180b902dd03d607a8d7881b700340d3835680c700340958109001a055c06d8293052a018c0d5834b0db605744318cb680c70424031815b0019036e0ab800d02120d5c0d581ad00c60d4419d81832526036c09d81c304062c120abc063001a072c85f81d9009e0ec40f181571061078e031835703960764796804f07622254377923903ce060c30284e11afa335465282791b5d076600681090e25072e08481170019036e253804f02ba113423b835f075a20c437781cb01b60d8209dc157097e005a084c063030a0a3c1ab40db88a604ea057c4c11e65018e147800d00c6036c006835700c60d440d681ab0daa02bc0d381c311be042448441c38ba617d430c40f59aee330c6ba8a871a49036e6578494815f2c14006406386ae06ac00681c303b2062c0f186ef20e603d42eb80db00c63964057864124263782031cf0500c639220f1c35703b2061c17441d9801a073c7054063877a018a0e7c4ef001903d607a8114839717d42a5861c83870d5c0d786ef09c1017e1b4805f19d5056e737815a83770ae42bc40db837647ea014c00d1cde1a6c09581970052036a0abc4c302ad06f634f9148836f184c27041a781ea43120b7c02d107a0e320b3c4a7009e2102057ce590caa1a6c09580af095d057631c863f0951056e014812b0d36036a083d1bd02561a6c083412f825e111412b87d91a1504be68487d919c101e61d9854100f1041e8d18106824f1a5c16041178d360362088c12b0881041e1fe8841024e059a082c56916850366095900f1cb1032e5b88be0818b04ac0ca40b789ee2412057c6a70f110296550812e80fb11ac1fa40738bee483a032cead0e661fba031c28706ae06ac1344057896238fa006cfe9001900e633e865f1651003602b85d70bea003436290ff051e07641a180390cde1b7491e926904660824039400d80ca015c2fa806300760a3c933800d15da0ac42a78107014a031403e80af0cfa045c464815d1f622772057ca7115e6276c14c8345063102962eb8685014a02bc0658a31142a02dc4db40cb8d0a3f6432d80cb020a486c4d540a58d0a029432f8e430fc61f8473e8dd70dca166406c87bd05a1029634280a50cc642d453f88c913cd041e1958e28801b499c14785f5007613d40068111018a01f4083867d022e0cbc464815d13ba0bfc4e74117937a29cc2f78a8a8223175c3428111015e041408b8a31036e26da08bcfd90666286c1b789aa815f284c057815d145d044634286bf0222197c06c82d10636111c2f784d30532272a088c685014a05bc33185ef216a279a006cb4d0672181c006410794e22bcc558850113b504163428a15134a196c2f786e5019712cc40088050f4e1bfc06540d98cbe12cc3428fab1f061fcc27c87a7084647dc721406580ae2bfc083805700c600ec27a828f24ce00343be80650562153c06c8af7145229d44ef8adb03863eaa06cc77d01b2294c5288ffb0d0212cc32d8f6c81b31df406c8299020a1a04259865f0d421f8c37e86cf10e22c72082cb1b16ba08b4223815d0d9e188c3b740d995522aac34084b30cbe)) (q (ReplayFast.packedGroup 6 0x290a002cc71001a00140c4805a800b00fc2d3863d1bd201bc006805d000e0084002846300a208e400e83811c7a0a8403e886e800b01bc010800d00ba438c00e800506ce146c1c0828f038101be010806f08061004006815700ba118c01f8005006a194c00082ab00e20b4c0bf8239019630a413e858902fa063c085911c80e30174871803f049e12740b9406f8042043c01f85a70c7a37a402e803f00e205ca02ec083001a00fc329808b00ba38bc802405d801a020c02e80e500dd022e00386510c7a0a3c5b14083801a00fc0308021021d01863298001018a08e416c403f801a0d2c00680e7004200fc1a38463046e014600e800506ce146c71e8def131500fe006823701ce0084002803500a2100c0ab840100c200fc1a38287110a3f940c7810b024e3abc094406f87762132030c021001a08dc073803f04fe3f94028823d16460a2c201840102ae001401a805d0ff604b40a481550216206403080830e05014600e80e700de008628e851b001a00741478582801b008400685b90b4e43941a8402181ce0144010801d0a3614742c180ff028901c6003849d00e10086010800d0b72169c872835880e3170c2704021804200740844021803a039c045400d801a0084570400d801a01740388cb5000e1944329852117ba06240c2810301250036038805d196a001c00e85af0ca2194c2d380e7013211bc06981850206014400e86f70412003204cc01d0117146c28e858300a101c61aa80218042039c028c01d0b5e169c30c90d08043007402e83bf0dee080c003851d0a36160c069913b05dd003600385b90b4e1484049824a800f001c2828c70800f001c23180210b5e001c285801d0b4e0034620861700a203148684051803a310428585af0b4e185c01fc01d025e4342006c0210b5e001c28585a720c613b40064021800e118c00385a7004216bc00e8653007e08e462082d90c2e036400385af0b4e008401f801d1882185c281850b0416191428e80511ee609f43fe4051803a05c4028403f800e008428585a706b216e486f4021800e118c11e80070a160d5c0038021007e3dcc0aa85af0b4e418c322850309ea00742dc851d060a1ff41368b9b098a00ec028c85d18d900fe00385030a1613d426d9073175e2fb45e9803f1719008600e85af0a36169c28e861d0b05003600e851b0a3a160c8684007835e1454006800700ba063c04c401997e205e45bf400d800e003402e886f21c6093a003c00d00ba127403881150032119404582ab004208e423482df17e2318c6038c1700a204fc003402188ca0c04010411590de003402e849d003a16bc2d381150c2e43440b9cbf1187a05b45eb4115801a017408a81bb0556146c290823902ea042c2dc8071003a14742c187eb033904562dc85a721ca0082087c01d00df16bc2d38c38801b1454006805d00de0d1c087818f10dd043e006805d00de0d1c28a886f013316dc2dc801903260262037c5b90b4e0084871824a801b017426d800c804300742d7851b0b4e147430e85832055003600e86450b5e1944325851b0b4e147411e90730c3a160c80982a11c7a0b240a686e1013e003200ec06f10ea01bc034801d02f600841a4830d0a8a204c08a81c480df05ec0b981c302a6069c08786450c7a01bc1a841c3834e194c0b985770abe080c71641a782f605cc07181a707760c3a0d3c17b02a205cc07182831e7905ce0b9817b0c8a18f40d381c30e4a1aca0e1c173034e19142d786530b4e18f4359861d14b9069e0bd834d0385057e0fb88b6821f05ec31e81cf02a6069c1dd80e30396043c3cc815e821f072c0e781a7077605ec0a980e30102191431e834b0d66082408741a78c8a18f40d381cb0d65069e0e7817b0d5e1c940d38c69021f118c08741cf9f9a05ea0e5c34902f504a6200817d024e04a45ec417d82fa07ec0f78c0a82fb30c40f68c1482f70c2443a8173099e05ec322863d06121acc0b983bf02f9002e00283670a3614746f7800a838b30f45d782b5180d070e01086af16b2404c87c81c2834f19142d7851b0b4e147431e861d034e1aca0e1c00506ce146c0e0cdef131105ee44e817b10f205ca0bdcc6902e6118c322863d061205ec78482c70d6505ee18486450c7a1acc0e0817b111a00141b385b70b4e08f460041c182e60c2408785af0a36169c28e82d504121874455410f80421a7432286510ca618f45d28baf1866241c087415782ae098c60641bba1c616e42d38d1d01ba09220cecc07000e305a0bad03702e905fe0bf8fef17d1055e0238041170d01c600283a10746314a010c02100020c34322863d00e21acc43a87c080e301c40b986450ca6146c28e863d03761aca038c17300e200840b9834b0c8a194c28d851d0c7a0d2400086b302ae1162010c02102e601c62318c688043057c010838300422cd40c7908f0001008628e851f02e605ec26089c500e21484876801b004243fc049407180022a440b9819d00e2118c13a8f1d0f0901c60b9819d029e0efc357800506ce191431e84631302439c038835683770b4c0d3c209115506760b986af0b5e194c28d85a70a3a000446382d711560b5430e419b89022a1a0bfc141027e2f7a0bec831038105ee264817282eb2fa409a8bb082e7191431e8ee482e30e7c8758bc302e22e62065cb7101962d9c0b98bc282df00040738fd282cf) (ReplayFast.packedGroup 6 0x2ce0f387268123324c69d8097044e05e40488d6e81370c146b6405f9a4a003e0c88d7e800f079c1f282f5000e324c007835104860ce4586805e801f01fc17a80071926309c00783e51a1e3494077813303ce046439a876105f20aac04f83df1afe0d442048106801f0f946878ceb02f628fa003c0e907ca343c09981e700f601fc07180071b02082446f8d511ac2003c69280ef02321cd43b08f6919d611ac6be400f85ea0f946878183198635cc02f800f05564a4a003c02f05ea079c1f28d0f013634940c18cc3017e001c675836902e628fa003c3e51a1e010c2339293000e35ea04dc09b07ca343c0778159037a1fbc6bd872f08ce1c8c67580b3208d03a617a81e700fe0f946878d75031a36041d280e900020aac0d38d2502f60bec6be84631e95069e01783e51a1e04cc0218183198602fc88e40e9874a00bc1f28d0f0266079c0218d7d036634940c18cc3034e02fc51f911d01d233ac15590c483670f9468780ef034f343c0de8a3f1af6118c675419d831635fa0c6c07b00fe038c46f8d6107ca343c0c680ef01d6349467581832526330c6b982ab001d06361f28d0f00f601fc07188df1ac208246a881b3005e04cc0f3804302321cd439787510ec21f547b482f919d60aac9498d25010e35cc009825d06ba330c0bec4071aed05ee0b48c27016600146be4173855600020b8c3bd11bd05a66be816902f635ea0b7c16f06ad05a60b48d0f009612c40b8806882d335f40b48d790a0a35fa0b4c1691af60e9c0be8cc302e635f427a8069009e35dc240907d1de905a60b484631af905f6024817d02d105fe2358d7482fb05cc6be846300d105a60b48d7b1afa05ee2818d7e82d333ac0b98d3b019e108c6be84f509620e9c28a81691a4a06440348cc3009e1d0c6bb416999d603ac0678169221d05d61658bac82e735f40b8c5071afd05be16f818d1ae63584661826704ba04a2091c1231a1d05761cd8145882635da091c18f1afd0016876872b0bae0012089c20f101d0316091869b098612a2004c25b001102b676d8f6f106102762f3809c801b111c0064073a3e6013c089403b80e613d401d8954814f01a4288407392aa00046ed8ab3155a13840568a5506660cfc6d280c500e62ac40538aae815b02b44aa40c592aa000418680c514aa128c19b818506a503164aa80010aae25546ed8aad15661384000833f018901d674086ff0f1e331427d84f900ea3aaa094c15d122a3fa40ab8927111a249448d8145123a246422384b302de0a644898673212e04a20b7cfe91252055c493888d124a19f448d8311001905767f4892902ae249c44689250686246c0a2891d0ce211342ef86db02ba245c49182010782109440183d70f6e247c2ad908282af246c7f48929122a0c4485a891902de0cc40ab416f92363fa44948311216a246436787ed09de375c1e6902682bb3fa449485ed0b6224820a2c1450c2624620abca99122505160a284eb12510516849891b088e21dc7c88924801f04cc88f825d0eb61cb4386800f0fdd01ce0b780730bae00040c4828f1f1204ee1808166825f01844b78681134104a6494891f12463e8449240c5866623ba03ec50300d101e61a286d680e3153c2aa842680d31374034406f84fa4912034c07100d21414379406989b601c42828e6f00fa01bc038850500f210f443d806880f321ec062406f89b601ba002c00500f1035e00280d6824f00141234115800a1bc2087c0050589042e0028240821300143a64107800a08d2081c0050c190406002838481ff00144f740fb800a464207bc005225903ce00280f681bf001408040db800a03ea06cc005059d034e00283ec8197001471040b5800a195a056cdf90001024e2e3927480e3136c038407d820e476a038c07100f9020e3728eb50d0a259a03ec09310ee02d4062808300d302b40348061015a01f43ff8ea680d317a403440ad92e60a847ed899a80fb1bf473e80ad0da601f2062c96f1346257c4bc8f3f134102d628a84f509ca00ea03ec07d12ad02b64ad89751dfa25aa04cc943066224ba00ac2290029024e27185148117395c7a940838bea46e203ec95f1fb22552038c4e70a2901be27a81b7007501a64bb895d111e25b2033c33f1fad018633e8f2e80bb1904126405b91da036a028c331046100fe2f780de804305ac80f401d817e03ca00dc27f0169006619f81c6802f39944488ea6801b00349064009818202b2001c009000500362cb84d2801707cc2ca400785561bea002cc6921fe001400386510c8a0034285801d00da415c4fc81850016039c00084a3187a310c00f831517ad001e87f8006801b00147ee801d0276013c026804b0a3a318c5df8e4d11863142003c00b000a006c00390ed0019002e002801d0a36147441d8839105a20bc005865b1f1a19fc2a984b11ed90036002806900ce01ac03685b90ca6039c0658323002d002e7ee801d0276013c025851b0a3a208c41c882d105e154c5214007800e0074002813b021e039c005846300c20d52005c01d0276013c025851b0a3a3f745c988c102ba290a003c5af000a01242db804f08420074002813b009e013403685030a0a0bac0039013001a002c63a8c3d0472006442e400d8a0a0074002813b0a0601b417580072026013c02682370015001e7ee801d0276013c025851b0a3a231447588f71da6)))) (q (q (ReplayFast.packedGroup 6 0x463464980851af604fc017871e8083001c69d8d7b005e03040b484f7074e1e54019c47d00a900be00f8d250246001c69d8d7d005e35ec2318ceb02ee00ca017c01f1a4a001c69d8d7d005e35b4048918d1af205a4023402f800e34ec0988001055635f400f8d25018201040b4802f08c635ec0238d79231a324c0bc8d6f059a26bc3af910d02fd011e09884f7074e015423e8cd3023900be00082ab014a33aa010c47d168d007e017801f02b202a40038c271ae6065412e8d6105ce0b7c0238d7d00020084236845d0dd60b0c05a4047800e34ec060808902b202a40ca801f1ae609746b080470e7a1c540554047800e34ec16f8d6d027a0682017c159000e34ec0608ceb18b200bc391873f170900be675800720ce34ea00fc0071a761f4438c8731005e007c687402f805e001c69d87d10e2a1cf406082df1ada04f483f81a10067039c6b7402f8152099c6b080071a761f4438c874f0faa3544094802182b2001c69d8001180a05b41668d6e803f04c4810400787ca343c6bf8185031634946618d7301de001c6b0826704ba007c38c87310e9e1fbc52087d51ada33ac6a882cb000204a200fcd7f031606146928d73000e3584661825d011202c2003c02104a60134003847d07ca343c6bf81851a4a03bc0c58cc3000605a4017801f1af6054c268915519261f1438c87310fde35b43558032805f0084129800707ca343c6bf81851a4a03bc0c58cc3005e35ec09a84811aee0ebc6bc8c4d22ad00be6bf818b00420eec1d88c8e804335fc0c58cc3030a3494001801f1af600bc0f285390d3200cc1dd83b707620082019c153000e11f41f28d0f02d2309c268908f008d00be00f8d7b02a6001c23e83e51a1e35fc0c28d2501de062c661804302d2309c01581b1036a354401981e1138a35dc01784d1211e1a3c023c0f300023112017c08907760edc6bc8d7520d20d747ad40219aee35e46ba835d06c9007e6bf81851a4a0f9468780ef026a094400383e51a1e12046bb8d7f030a34940c5871b1986100c80e8c4d1af1001e6bf81851a4a0f9468780ef003e35ec12a80071af2062c66187330e36022462680aa800f35fc6b9818b19860084017804d000d00be0178003112900be1f28d0f1afe061469280ef003e35ec12a87330f060ed41d78d75057635da010c4ef1afd007e1f28d0f1afe061469280ef1ae6062c661819f000605a461384b102a60084017842301c602045d08d6104ce097442a885101e2047c27f8491091a1c844768e8f1cde042439a87ad05ea0a5c00f800110861d443ac8315208e1f5415b402f9afe06140c58021000600bc0278894805f35fc0c58d79189a0f946878185198635dc07a839b026e03a2010c3bb076e0ec407a40079ac2099c12e88508007000c692817302f5000e0038d3b07ca343c077802f1afe0f94687809b026611f408d87350ea2000c17a81e700f601dc03f818b091e330c6b980211e96082446f8d511ac209740ea402f800e34ec1f28d0f01de01ec03b809b05ea079c03f802f004230847a5402f800e34ec1f28d0f01de05a404d81e700fe415c34e80219a1e04cc8a340078042001c017803187d635f2017c03119860304029802f013500c604d819f0042001c00182f5184e00c420a810706b100c61f08d7c8043001c1e781590136324c0108d3b044e04f425d4021833a324c04d8cc3004234ec1f28d0f02661c5a010ccc31926001c1e78020800f000c04d804700a6330c0038031080635fa018cd3b018200be09e81e71af2025c80e87190e0e00c401a8d7d02fe33aa003c0471986014c001807700fe05a461383e51a1e03bc0038c93005e35e4626809b07ca343c0999019198500be5b6840501fd001e04d8007017e00bc04d83e51a1e04cc0f38065012f0e841d38d751af6117c6be4047808e067469d40478006101c6bc90731926079c6bf81931a1e057489a4003813601dc03f8169184e02cc04b8d25000634ec1f28d0f01de011c399871b031a324c6bf818b198641a46bc8b6d0bea03fa0c6cd7f0136000c69d80971a4a0f9468780ef008e1ccc38d818b198602fc80e404787ca1fbc6874003812e35dc023809b03ce04f40018c931e6a00bc063818d1af20e6c757418d83ce026c6bb80971a4a000c6498d7d031a330c2058d7e831b031c017813d008e407438c87070c2a06320c1c45b1a1d000e6be809b027a067c0598d7703ce01fc0b48c27000a41cc2708d791986060c1cd8002830702cc6bb80470136079c03f8169184e0014839926b1af21c44000809f07362cfc67540979afa060c0598d7700ee40ec04b81731a7506361cc8d7b08be35d204bcc931a1e031c0c684811af6118c6758097147d063604d8d0f0266079c23a8b8b0e6a00043b0915883070f940bdc09b05ea489c69d40e988ce33aa064ccc3032635fa059c0b31af9001e0038d78816735dc023809b03ce02cc649802f01d234ec1f28d0f026605ec6bc80c907363ab40b987331a4a03bc3f7417b813603a469d83e51a1e0f3c6bb83e31aea0e641ae81731a4a03bc3f78f5f0e5d05ce0c28d7e81d302cc64983cf1aee026c0f3813d018e03a46bc83e30e4e35d2074cd77008e0e6c23c906d1a4a1c548a2800f801e330a059c3cf1aee026c1f583ef1af235d405980e91a7502ce6bb809b07ca343c09980b3033a3132074c13d019e) (q (ReplayFast.packedGroup 6 0xa669f80cd000a07dc0168d82800b12c40108029000e345469f8131008630fc886873300663d0c6d3918d1a56001407783af20a2365a019c0071a2a34fc0988043221a1e5c1d18032805b07e40f881eb1aaa358c16580991ec900866d38463007a3d0c6d18da9000e345401084810806365a010c0211936015469580871a7e001c68a80ef005a23ec397873902c20c4c0304021993601546958d3f000e345401680c70262008202acda708c600f47a1846b1b26368c64d8da9032233240038d15080645f420191451492365a01ec0291b5213bc02a40299b5201f46d340079b520624003401b9ade002611c8d54800f34fc01480a7003603046d18f43016e0d4c0c78d2b1b1e064c0a3813f199202240048d6f007a013c6c98dab006a02ec8858719000e0282060c18f1a5634fc0538da7178a118c67b40bb84ba028200dc01b031e34ac05d8cf701da34fc0538029221d02ee0c78d2b029200a461f8193199202ec1718114817734fc6c1813d0a6d006e69f80a70052368c09f801b0286063c0c98d8f1a56068c664873d0e820dfc38a875d04b609748348d6f1ac6367416f804f1b0645746d5401b9a7e029c0148cf7031e34ac86682ab1b4e01a400d40a7819e0304053402986a630fc0c7802908ca369c171845d021102de1ce80b39b2e100c6d440b1825a04cc02483051b05029e6ce840b1991028616f8d62813336ac170852d187e037c06c80db08a245c2046d051083e12040504033806612da01ec20b076a039401e408b85ce040203bc01b1532015200dce6f128e01dc00d897f0b8e376c18f808b02523fa41e889848117017c02a401b80aa13bc737808b0252015434d812b24be006c22680c503b60232045c08b04d6015426080ba811717cc4c28947068a015403b843b0ffe0c5c54c893280a301443b6923080eb153c2aa807480f31fd440184f080ef376c4c14075a09e2652037c65b00ee390c2a7806f0d0212cc4bc86cb00ea1fda03bc65b0fc639f437e89791f321ef2037c5cf0b96257c7a8898e80c300dc7f4896e806f00dc4b48079006e25a491e896d006e25a401d806f025209fc2eb85f700c2497c23d926d03b6077c839833f03a202c2037c06112ca198401b896912860d142eb828f00de25ac7528e6712cd01be4a1834500c22594330808b0875018601b896900c217bc2f6812923f2259a030c5cf006e25a44a1806f0a9e15d42b3806112ce01dc09487c706e624ba03bc5cf2486497c49781d321161ecc29f406f8ba201bc782812880df1f1c07e892e806f00dc03b8963125e250c0378129013225b423f8729111a018204cc03700de04a44a185c701320f42037c06f014e25aa037ce6f006e01dc4b181af016601bc4b640b38bd2171c04c913880f302cc723896300ee25a457f896d12c201e401d8e651d6a08044b385ef016b41ec09440798cfa196c59489691bba05647c28635169a01e4049c893025101e64a1867d206201e404c85cb1bea259200ac163002900de053896b0dc604bc19f829b212e25942e280930ab600da053c07710ee258a049cddb12da171c15585e90dc62074410896b025e156c3dd80930c1606fc06882170ed60e9c0af407780ee020e933812880ef02d403b87ff0dfa020c4b685c70f8e24bc84b8f8d12c9020e1a2888d12d601dc40185e91e4600ec7a780a680ef385405b8129068a250c74d85e901063a9c03080770ea902de2f4907b0105029e4b280a712c102d67378942816722344b540b184fe086c90f40ad82562662055c1fd040d02a65a586dc814f0f0421283d6814b1e6c721409b8f6e47c203bc1e100ed025e34586b080a317bc73c4031842a014200fc031003d025601880ac80fb00c403e409180620722042c031014d01a60188068802b00c400a40818062243203dc031112901de018812680db00c4183406b80621c92032c0310505017e018809480a700c4897404f80622122026c0311069012e01887cc809300c4040404780620c3a01bc77b0fa500c60188037000101068559128806f0c0447640318062376c41d4031806220fc01b88330bd2171c02081591cfe2092020c04d009223b4924834d0006099c1b58156806f010485d8037105e00c441f81590a122092020c041104a00c441f85ed15da206c277888f104501064178037809e01342f89016806300c47f38832806301340188601102100c603585f90c0a01b4018858b107220bc2aa804d009200da018c5f9009601ac60d402f8cfa4274086401f8a0e01f2007c0011275001e0228f668007007c661805f003e330c0078d79000e34ec0188c93018e000c6bd802f1a1e04c4077816b080e35dc2179050801f000c6bd802f1a1e007c66180071a76003c69280b7090205146bf4031800635ec0038d3b006235e427b80408063007c6618031000635ec0178d0f090205f2020c169006600c600f8cc320e6000c6bd80071a7600bc687800f1a4a02dc0188d78801f007c00740039afa118c00f8cc3000e35fc0c88c59000e34ec00f8cc3000635e46bf81911a4a033c01781828007001c69d802f1a1e007c66180030d22053c0aa8ceb1ada03ac52087350e5e1cb43b087230e7a3da4157887d1aa235bc1218c92805f032400fc02f003e3494003804102de343a020cd7d0082118c675802f147d010600f8d25000e34ec6be80411af2) (ReplayFast.packedGroup 6 0x10e00581870032099c0c4803d004e04a403380008017011c232800100860d2401e81870302062400c800319ae002c1218747194d011e0c48c7300860d240c08189007a061c00c82ab0006335c12d82e51b12335c69980c322161c643ae8e25028204e46e6808b1a09010e16f8020807b06246d8402787e232e412b8cc08027004c1a48ae680270c1403d8e6f069200141808019060a00f43ba85e9001e197c17a88a70cfa39bc0218951069200141808019060a00f43ba800f0cbe0bd40098027131a17744e1807502520d141f983b51eb1009e2ad876b056a341a009ce6f008625441a4800506020064182803d0eea0bd47b29293004e004c89b874b0ab60c5469a40439cde0d24002830100320c1401e8775001e197c17a81ad008e01b47b28043004e004c024403d82a200f402985f50151011e33e8e6f0602003c1a48005066206a432f801905ea06b40368043008e0ed444d8049834a44da023c00f066206a460882b50ed644dc1bb889a808717a4453403f8002003a01ec3490b4a493404091b8806b20344c882a0806704ac848800080571a6c72a4017967618ea007cfe9127e24c400b892f088e1a147c087ed0f9e00ac4968033127a3f6485a8f8d001e196449a8fad045e0de47a885db1272430c2a785e90b8e182c423807b04e6120a019c03f005724c47f4893f002e24bc1e08f770bde17b4015401789de005c03b8fe9127e04ac1e68033126e067c75a88050dfe13ec258903c806700cc7f4893f1262017c094805102b2065a00bc017125e00d425e81af00d1005e01a801709b624b200bc0350086003c4988fe9127e223449e803d002e24e2021c9311fd224fc7ec84dd127900f64988fe9127e3f6485a800f0cc221fc49a4035807a3fa449f8931006a24e42f485c7002e24b403c87b7008619840908934808724c47f4893f216a2ca4497868309de0f3449b403f9e4624b201ed1a1127900d66358035127a3c8c01a893d007a19bc24a403d926224b41e08fe9127e00d449e8667001e19f42eb89350b9a00f47c98159067a1b7c495832d007e024a01ecfe9127e00f409483451bca24aa01ec5d701f6086c23d827f0f3a03dc208840f20e60b6c2da40359fd224fc49885d7006a24b473288911d6a1b9449b85ef025203ec10d847b04fe1e7407b8411081e41cc2da920505b500d62fa8435078a47545a8810b06ce464c2a7852917fe24d2019ce6f125500b62758076805702d449b402586120082009c07f0025008e1e38e5c80430d4400c8352803b1334267804880370c24347809480330064763834d0de6386c14481890d29006600e834b069a006400082e922fe059434c827d1161006600e834b069a07a4429801b1bee006200dc2291bce028a00cc01d03d201ec1a682e9035e01dc1a5800504fa0a3c00c86d90eea008c0f2869905da006c4cf802500420182012c4b31f4244dc2b5801280471dd417488530056008c1dc81e1036a016c4cf806109663e842989136803300640b3401d804a06040c4834b069a00740b28465001500760128187031208e4653801d19ad00a694389a0801734cc6828d890016356a012c001030206241a5800502ca08e43468d328043113425f838b0955006e02e86410c9201ac35940138cea0ddc8a98534802319043c04009877e237a003ce3320ed001600280071fae0002003c00519ee001c51f8d14800b001400480211a5500260038d1501de00140048d9d01c6004400983bb01620462009c0091b3a001c68a8da320a202ca008c7350ec200446d1800500123674071814b077601240f380071a2a02c400d850f0d3a011c17e8d82802300440168cc88023001c68a80ef000a00246ce80e3029602240088059017e030c64d8d6f009e004c6c983b507ce4584024809f004a03f41bd401380123674002814b009e36ac39a87610e5e001c68a80131ac600a46cb83af009645746c140298a760232009c00500123674071814b000e34540218c3f174e07fc1d78d9706ba0234009853903620794132826101a6040a008c089000e345409a87330e361cbc077800500123674071814b0086442c12980291ade013c6d591191aaa081402483b5075e364c6cb803506ba023400880130a72358c0d881e48053001c68a81350e3600140048d9d01c6052c02191271ac605c46d583ab03f2446488685871aaa364c47f8c9a801300140148d2b001202f406a8cc9048a368c00389bb1a29002612280091b4e368c0038d15026a00a469580ef08d6364c0168cc90a1a0942016c005031636a2004cda71b4600a469580050296001c68a81e7005a326c2358d93001236ac4078d97033636a40c58cc8805b00140038d151b4604d40148d2b1b52062c38b8cc880530084002401b800a006c010c1851b51006e6d48d2b0042365c6d3849f0936001c68a80ef0036364c1228da3074604d423e8005029630fc06b8679021e09540658d550e661cdc15f878b1b0612e41789215017a203c1068350804334ac00d8d93000e345407782451b4611f412a87330f060aea002c005048a368a002c0051b26006e2358da6801307e40fa801a800b12c469f8da9014e00840038d1502620d9c1d180291ade037400280091b060534016811300ca365c7a1848106ba3ae43bb8d2b079e40ea016cdab03ea07bc6aa81751ac5002601081f30011))) (q (q (ReplayFast.packedGroup 5 0x18434280570f55010602089448073010c4a28039129a1bd44a780411292176c1bc810501c219dc341800f0cc62ca2020c0430dea253c33090b500b6018201cc945008600e44a486611f1a42d43f680611bae3ad40708ebf005100e67d68029929e19f401b8029247a2532014c7ff0dfa010c32d862f065a001c014829b001d00de021865b128a42d410084a100c100a602180070b8e003c6fa877f1291005e003804c801b17a40144007800e0cc400b80e11d8e00e4025400780860a6400b80411fd200f483d812924661ffc3b3888b001a0564003400d8086197c14c8fe9007a19f40068046806719f414c865f001b003402440178a7200cc00b8fe9009500ce32f85c70066209c2c24033865a0bd4010402f8b8e19fc2aa85e70d9a00243fa87f301a21f0c3ac87a723ce477c0478585008a07ac1cd81410aca0af440a4017808200bc00b8e6f008500be32f865d001e425c01940178626155400b8077014a00dc095800300be13bc00391a30252056c1a284b1005d005e02c85c50066425c007829900ba0cb42aa83130bd21afc00b812924660d1440087690fba0c9417a81d3160a00da00bc1af04fa005a02ec67d00b217140199097001e1ca40414059835e06e42aa867d0bd21e9c35084b100d21b94274809b10050136007832d002500a644789448017002c1a7401d8fea00f42e5851720f604a410a899d0bd622244af907b025226742f5847d0fe61e9c3fa87b7007a172c3308523003a01dc26d84e910ee00a40d789a1025e47c200ec0550ae203e400e8fc08053263c0148551132d00a62a780970051007603d84cf003a0134154403b801e00f44a9805322ee17f43f983670f4e023c30d84b105ea1a64239847108ca0bb201ac035063a297a01ac94100b2000452b805b007600d47f48a65216a198484b8a5a80b713bc0884059806a3fa453286f514c1006e00d914280ab00f403789a080a7376c75840519bb61dd2027cddb133d012e6ed8e8c8093376c4bb40479bb625b2021cddb12a101066ed8994807b376c4d140359bb6298a019cddb131900ae6ed84e0804f132c263804c80270c0401040098b8e0102003c0ad0007000c0108007000600143638a99000239bc573899f00263ac2003c025000713bc1a4800b015e06bc013847d003206ac0d680031532045c5828007005600fc00483b110c602ac1f481dd039a04a4019825b006a2c4c0318d10806b32ac68384070c3e00d2019cd17165e33e2013c3490065002e0c380190016062401e8027008606040018d6919ae34cc6ad80c322161c7431b4043830e00640058267007a0624013812900020c0402182cd0041) (ReplayFast.packedGroup 4 0x1c7f4899d0016003c00d854f110200347f48007007a00242e3803102b206bc2748199032e02e4092807280373fa4003803d0012003c8bb87f30f4e0a6400589a10cb611f409786c3001a17ac1928997007625e44c78f390122257a006c0071fd2014c007803d0016268432d812920f6265c017809c8017001c7f4831d133a00f4004800d001e45dc3f9866305320c243618979088e1d4c4cb86e9003a263a003c0070012003400782990d0a009419690310105001e342800924ce04a41a285ef1cc21ffc3b380070bae0a3c005800f0e523f54019804e80170cfc7c48301001604ea003c68524ce04a40068009001e1ca40288007009d003619f80128013006c03b8009099200240d486928013006c03b8043129e00a44a0802d12a600d4211843d129a17a400b800900e200340304035803601dc0d784e9010a00a44a08043129e196c00d8077097a018479c8944805b006c0164029803600a401689528037006c7f489528037006c4a780430072250436987ed1bae006c01b894e803700d40218039128217d400d89450fda39941e08e9f1d6a1ef40708ebf00c1006e0218039128200d447e801b129100d64a68041006a253a020c6f5008500d6021804101c21a0c4a280390fd200d2020c041129217a40d487e70d1615a44a08fe1084a)) (q (ReplayFast.packedGroup 3 0x2001c33f06720006000800709de000401f80070012001400186c700be0a64196812b032e056409492191d861fe46d883451f5200f2002c00100060d547f48df1001a09f400c8005001636ba006c27d004200640068007000a002c2778db0801700240058128801b0a3400a844f04163f446ec8609001a00ac011837100220554431400d8032003a005c3451fa6014a001c003000f01840038fe90016003400d400f804e01a2006c00b1fd20074003899d1342003419f8017000900360038fe912f2111c01e801d133a171c005847d025e0024007800d07aa007c637401d851e3c5400580071fd2006e02a8076801b) (ReplayFast.packedGroup 0 0x73780030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25159 : (runProg 6 (evenMask 217) (s25159,get4 s25159 0) p25159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5311,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),Z6382,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z174 68),Z4388,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),(R Z5564 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,(R (R Z6747 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5821 u109 109),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7167 u46 46) u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u79 Z732 79),(R Z4886 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1788 u39 39),Z6042,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2710,(R (R Z7687 u64 64) u128 128),Z2710,Z2710⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4015 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5383,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2029 103),(R Z6482 u47 47),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z251 u22 22),Z4414,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5581,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2233,(R (R Z6873 u64 64) u128 128),Z2233,Z2233⟩,(R Z3073 u64 64)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4779 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1479,Z5839,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7303 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4902 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),Z6130,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z7760 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4190,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1118 86),Z5405,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2066 103),(R Z6594 u95 95),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z339 4),Z4596,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,Z5692,Z1319,Z1319⟩,⟨(R u106 Z2271 106),(R Z6979 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z4814 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1539 96),Z5856,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2649,(R (R Z7458 u47 47) u95 95),Z2649,Z2649⟩,Z3471⟩,⟨⟨Z879,Z5228,Z879,Z879⟩,⟨(R u53 Z1879 53),(R (R Z6232 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4250,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1156,Z5529,Z1156,Z1156⟩,⟨(R u106 Z2174 106),Z6682,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z377 68),Z4664,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1376 91),Z5799,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2398 u78 78) u109 109),Z7069,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3209⟩,⟨⟨(R Z620 u15 15),(R (R Z4868 u78 78) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R (R Z7577 u64 64) u128 128),Z2683,Z2683⟩,Z3586⟩,⟨⟨(R u91 Z958 91),(R Z5285 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,Z6310,Z1959,Z1959⟩,(R u117 (R u86 Z2788 86) 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z5332 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),Z6402,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z186 1),Z4398,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5568,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2213,Z6781,Z2213,Z2213⟩,(R u121 Z3026 121)⟩,⟨⟨Z461,Z4720,Z461,Z461⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5827 u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2491,Z7189,Z2491,Z2491⟩,Z3355⟩,⟨⟨(R u79 Z738 79),(R Z4890 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u103 Z1797 103),Z6078,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2716,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2716,Z2716⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2052 u39 39),Z6494,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2918 57)⟩,⟨⟨Z281,Z4419,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5585,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R (R Z6883 u64 64) u128 128),Z2238,Z2238⟩,Z3086⟩,⟨⟨(R u91 Z535 91),(R Z4783 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1498,Z5844,Z1498,Z1498⟩,⟨Z2581,(R Z7358 u46 46),Z2581,Z2581⟩,Z3418⟩,⟨⟨(R Z784 u32 32),Z5199,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1837 4),Z6150,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4206,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1124 86),Z5412,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2100 57),Z6630,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z346 4),Z4614,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z5702,Z1326,Z1326⟩,⟨(R u106 Z2280 106),(R (R Z7000 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z4820 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),Z5861,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,(R (R Z7478 u64 64) u128 128),Z2661,Z2661⟩,Z3493⟩,⟨⟨(R u86 Z897 86),Z5232,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1907 117),Z6266,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4278,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1177 u95 95),Z5552,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2178 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z2974 121)⟩,⟨⟨Z387,Z4678,Z387,Z387⟩,⟨(R (R u91 Z1388 91) u95 95),Z5809,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z7094 u64 64) u128 128),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z653,(R Z4872 u78 78),Z653,Z653⟩,⟨(R Z1734 u42 42),Z5974,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2694,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2694,Z2694⟩,Z3594⟩,⟨⟨(R u4 Z973 4),(R Z5290 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1964,Z6330,Z1964,Z1964⟩,(R u53 Z2808 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z5336,Z1018,Z1018⟩,⟨(R u103 Z2018 103),Z6430,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z208 65),Z4403,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1224 86),Z5572,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2221,Z6823,Z2221,Z2221⟩,(R u121 Z3036 121)⟩,⟨⟨(R u106 Z476 106),Z4730,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1439 96),(R Z5831 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2502,(R (R Z7247 u64 64) u128 128),Z2502,Z2502⟩,Z3375⟩,⟨⟨(R u79 Z746 79),(R Z4894 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1805,(R (R Z6098 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z7742,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4034 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5395 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2057 103),Z6526,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4489,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1300,Z5677,Z1300,Z1300⟩,⟨Z2242,Z6934,Z2242,Z2242⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R Z4791 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z5848,Z1507,Z1507⟩,⟨Z2608,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2608,Z2608⟩,Z3425⟩,⟨⟨Z811,Z5203,Z811,Z811⟩,⟨(R u68 Z1853 68),Z6174,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4220,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1128 86),Z5416,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6650 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z353 4),(R Z4638 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,Z5707,Z1335,Z1335⟩,⟨Z2293,(R (R Z7021 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z4824 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5866,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2667,(R (R Z7511 u64 64) u128 128),Z2667,Z2667⟩,Z3505⟩,⟨⟨Z914,(R Z5250 u109 109),Z914,Z914⟩,⟨Z1925,(R Z6280 u46 46),Z1925,Z1925⟩,⟨(R u117 Z2780 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4298,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),Z5556,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2183 106),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5813,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u79 Z2446 79),Z7132,(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z658,(R (R Z4876 u78 78) u109 109),Z658,Z658⟩,⟨(R u106 Z1743 106),Z5990,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2700,(R (R Z7656 u46 46) u95 95),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u4 Z982 4),Z5296,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R (R Z6346 u64 64) u128 128),Z1971,Z1971⟩,(R u117 Z2833 117),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4002 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),Z5354,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),Z6450,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z2907 u128 128)⟩,⟨⟨Z225,Z4410,Z225,Z225⟩,⟨(R u57 Z1242 57),Z5577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R Z6844 u46 46),Z2225,Z2225⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4775 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1470,(R Z5835 u109 109),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7282 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4898 u78 78),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1822 4),Z6110,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z7754,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1114 86),Z5401,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2061 103),(R Z6558 u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4502,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1310,(R Z5685 u109 109),Z1310,Z1310⟩,⟨(R Z2266 u42 42),(R Z6968 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4795 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5852,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2613,Z7428,Z2613,Z2613⟩,Z3443⟩,⟨⟨(R u65 Z845 65),Z5207,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4238,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1135,Z5525,Z1135,Z1135⟩,⟨(R u106 Z2164 106),(R (R Z6669 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2946⟩,⟨⟨(R u68 Z367 68),Z4652,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R Z5794 u109 109),Z1339,Z1339⟩,⟨(R Z2320 u46 46),(R (R Z7036 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3205 u128 128)⟩,⟨⟨Z599,(R Z4842 u78 78),Z599,Z599⟩,⟨(R (R u96 Z1658 96) u128 128),Z5870,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2675,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2675,Z2675⟩,Z3566⟩,⟨⟨(R u91 Z945 91),Z5281,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1946 u46 46),Z6294,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u117 Z2784 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4310,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R Z5560 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2187 106),Z6716,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z424 65),Z4697,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5817 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3317⟩,⟨⟨Z666,(R (R Z4882 u78 78) u109 109),Z666,Z666⟩,⟨(R u106 Z1755 106),(R Z6014 u46 46),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2705,(R (R Z7677 u64 64) u128 128),Z2705,Z2705⟩,Z3639⟩,⟨⟨(R u4 Z989 4),Z5307,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,(R u117 Z2843 117),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z5312,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),(R Z6390 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z175,(R Z4390 u109 109),Z175,Z175⟩,⟨Z1215,(R Z5565 u109 109),Z1215,Z1215⟩,⟨Z2204,(R (R Z6763 u64 64) u128 128),Z2204,Z2204⟩,(R u57 Z3010 57)⟩,⟨⟨Z436,Z4717,Z436,Z436⟩,⟨(R u91 Z1424 91),(R Z5822 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2481,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2481,Z2481⟩,Z3351⟩,⟨⟨(R u79 Z733 79),(R Z4887 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨Z2713,(R (R Z7696 u64 64) u128 128),Z2713,Z2713⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4016 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5386,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,(R u57 Z2914 57)⟩,⟨⟨(R u86 Z264 86),Z4416,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5582,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,(R (R Z6878 u46 46) u47 47),Z2235,Z2235⟩,(R Z3074 u64 64)⟩,⟨⟨(R u91 Z529 91),(R Z4780 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u95 95),Z5840,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2560,(R (R Z7306 u64 64) u128 128),Z2560,Z2560⟩,Z3413⟩,⟨⟨(R Z780 u15 15),(R Z4903 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1833 4),Z6140,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4192,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1119 86),Z5408,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2068,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2068,Z2068⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z340 4),Z4604,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,Z5696,Z1320,Z1320⟩,⟨(R u106 Z2272 106),(R (R Z6981 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z574 68),(R Z4817 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5857,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2658,(R (R Z7467 u64 64) u128 128),Z2658,Z2658⟩,Z3472⟩,⟨⟨(R Z885 u22 22),Z5229,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1888 53),Z6234,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R (R Z7832 u64 64) u128 128),Z2753,Z2753⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4258,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,Z5530,Z1161,Z1161⟩,⟨(R u106 Z2175 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z378 68),Z4668,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),Z5800,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u103 Z2432 103),(R Z7073 u95 95),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3211⟩,⟨⟨(R u79 Z637 79),(R Z4869 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,(R (R Z7596 u64 64) u128 128),Z2684,Z2684⟩,Z3587⟩,⟨⟨(R u91 Z961 91),(R Z5286 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1961,Z6318,Z1961,Z1961⟩,(R u117 (R u86 Z2789 86) 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3954,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z5333,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),Z6406,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z202 65),Z4400,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),Z5569,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2215 u47 47),Z6787,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z462 u42 42),Z4722,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1429 91),(R Z5828 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2493,(R Z7193 u95 95),Z2493,Z2493⟩,Z3357⟩,⟨⟨(R u79 Z740 79),(R Z4891 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1799,Z6082,Z1799,Z1799⟩,⟨Z2717,(R (R Z7732 u64 64) u128 128),Z2717,Z2717⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5390 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2053 u39 39),Z6506,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4420,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1288,Z5586,Z1288,Z1288⟩,⟨Z2239,(R (R Z6900 u64 64) u128 128),Z2239,Z2239⟩,Z3088⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4785 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1499 u95 95),Z5845,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2582,(R (R Z7361 u64 64) u128 128),Z2582,Z2582⟩,Z3420⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5200 u109 109),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1838 4),(R Z6158 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4217,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1125 86),Z5413,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2102 57),Z6634,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z347 4),(R Z4622 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z5703,Z1328,Z1328⟩,⟨(R u106 Z2281 106),(R (R Z7005 u46 46) u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z4821 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1646 96),Z5863,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,(R (R Z7483 u46 46) u47 47),Z2662,Z2662⟩,Z3495⟩,⟨⟨(R u86 Z901 86),Z5233,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6270,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2758 53),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4282 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,Z5553,Z1178,Z1178⟩,⟨(R u106 Z2180 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u1 Z389 1),Z4680,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5810,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u79 Z2437 79),(R (R Z7117 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z654,(R Z4873 u78 78),Z654,Z654⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨Z2695,(R (R Z7632 u64 64) u128 128),Z2695,Z2695⟩,Z3595⟩,⟨⟨(R u4 Z976 4),(R Z5291 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,(R Z6334 u46 46),Z1965,Z1965⟩,(R u53 Z2810 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5337,Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R Z6438 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2901⟩,⟨⟨(R u65 Z212 65),Z4404,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),Z5574,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,(R (R Z6828 u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z482 106),(R Z4768 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1447,(R Z5832 u109 109),Z1447,Z1447⟩,⟨(R Z2504 u128 128),(R Z7253 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3376⟩,⟨⟨(R u79 Z749 79),(R Z4895 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u103 Z1808 103),(R (R Z6100 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2725 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4036 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5396 u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2058 103),(R (R Z6530 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u103 Z311 103),Z4490,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1302,Z5678,Z1302,Z1302⟩,⟨Z2248,Z6940,Z2248,Z2248⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4792 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z5849,Z1510,Z1510⟩,⟨Z2609,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2609,Z2609⟩,Z3427⟩,⟨⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6178,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4222 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1129,Z5417,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6654,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z361 68),(R Z4646 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R Z5789 u109 109),Z1336,Z1336⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7030 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z590 68),(R Z4825 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5867,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2668,(R (R Z7521 u64 64) u128 128),Z2668,Z2668⟩,Z3540⟩,⟨⟨Z917,(R Z5277 u109 109),Z917,Z917⟩,⟨Z1931,(R Z6282 u47 47),Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4302,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5557,Z1182,Z1182⟩,⟨(R u106 Z2184 106),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5814,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z7133 u46 46),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z660,(R (R Z4879 u78 78) u109 109),Z660,Z660⟩,⟨(R u106 Z1746 106),Z6002,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2701,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2701,Z2701⟩,Z3632⟩,⟨⟨(R u4 Z984 4),Z5297,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R (R Z6348 u64 64) u128 128),Z1972,Z1972⟩,(R u117 Z2834 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4004 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5355 u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2026 103),Z6470,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2908⟩,⟨⟨Z228,Z4411,Z228,Z228⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5578,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2226,(R (R Z6847 u64 64) u128 128),Z2226,Z2226⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z515 u15 15),(R (R Z4776 u78 78) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1471,(R Z5836 u109 109),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3386⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4899 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1825 4),Z6114,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z7755 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1115 86),Z5402,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2062 103),Z6562,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4506,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1311,(R Z5686 u109 109),Z1311,Z1311⟩,⟨(R Z2268 u42 42),(R (R Z6970 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z4796 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1530 96),Z5853,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2623,(R (R Z7433 u64 64) u128 128),Z2623,Z2623⟩,Z3451⟩,⟨⟨(R u65 Z849 65),Z5223,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4242,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,Z5526,Z1137,Z1137⟩,⟨(R u106 Z2166 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z371 68),Z4656,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R Z5795 u109 109),Z1340,Z1340⟩,⟨(R u106 Z2385 106),(R (R Z7052 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R Z3206 u128 128)⟩,⟨⟨Z606,(R Z4846 u78 78),Z606,Z606⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨Z2677,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2677,Z2677⟩,Z3581⟩,⟨⟨(R u91 Z948 91),Z5282,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1948 u46 46),Z6298,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2785 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4374,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5561 u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2188 106),Z6719,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z2999⟩,⟨⟨(R u65 Z427 65),Z4698,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1418 u27 27),(R Z5818 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7151 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3319⟩,⟨⟨Z669,(R Z4883 u78 78),Z669,Z669⟩,⟨Z1761,(R Z6018 u47 47),Z1761,Z1761⟩,⟨Z2706,(R (R Z7681 u64 64) u128 128),Z2706,Z2706⟩,Z3641⟩,⟨⟨(R u4 Z990 4),Z5308,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,(R u117 (R u103 Z2844 103) 117),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5328,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),Z6394,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2859⟩,⟨⟨(R u1 Z176 1),(R Z4392 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),Z5566,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),(R Z6775 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3011 57)⟩,⟨⟨Z440,Z4718,Z440,Z440⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5823 u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2482,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2482,Z2482⟩,Z3352⟩,⟨⟨(R u79 Z735 79),(R Z4888 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1790 u39 39),Z6054,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2714,(R (R Z7711 u64 64) u128 128),Z2714,Z2714⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u78 78) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z5387,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,(R (R Z6490 u64 64) u128 128),Z2044,Z2044⟩,(R u57 Z2916 57)⟩,⟨⟨(R u86 Z270 86),Z4417,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5583,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2236,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2236,Z2236⟩,(R Z3075 u64 64)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4781 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1496 u95 95),Z5841,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2574,(R (R Z7342 u64 64) u128 128),Z2574,Z2574⟩,Z3415⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5194,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1834 4),Z6142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R (R Z7763 u46 46) u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4198,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1122 86),Z5409,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2082,(R (R Z6626 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z341 4),Z4608,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,Z5698,Z1322,Z1322⟩,⟨Z2273,(R (R Z6991 u64 64) u128 128),Z2273,Z2273⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4818 u78 78) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z5859,Z1568,Z1568⟩,⟨Z2659,(R (R Z7473 u64 64) u128 128),Z2659,Z2659⟩,Z3488⟩,⟨⟨(R Z887 u22 22),Z5230,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6250,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2754 53),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4260,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1162,Z5531,Z1162,Z1162⟩,⟨(R u106 Z2176 106),(R (R Z6690 u46 46) u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z379 68),Z4672,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1381 91),Z5801,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u79 Z2434 79),(R Z7078 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u79 Z639 79),(R Z4870 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨Z2690,(R (R Z7601 u46 46) u95 95),Z2690,Z2690⟩,Z3589⟩,⟨⟨Z966,(R Z5288 u109 109),Z966,Z966⟩,⟨Z1962,Z6322,Z1962,Z1962⟩,Z2806,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3963,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z5334,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),Z6422,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z206 65),Z4401,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5570,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2216,(R Z6789 u46 46),Z2216,Z2216⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z464 u42 42),Z4726,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1433 96),(R Z5829 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2495,(R (R Z7214 u64 64) u128 128),Z2495,Z2495⟩,Z3359⟩,⟨⟨(R u79 Z742 79),(R Z4892 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u103 Z1802 103),(R Z6090 u47 47),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2718,(R (R Z7737 u46 46) u95 95),Z2718,Z2718⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1103 86),(R Z5393 u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2055 u39 39),Z6510,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z304 u39 39),Z4478,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1290,(R Z5672 u109 109),Z1290,Z1290⟩,⟨Z2240,Z6910,Z2240,Z2240⟩,Z3092⟩,⟨⟨Z546,(R Z4787 u78 78),Z546,Z546⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨Z2601,(R (R Z7387 u64 64) u128 128),Z2601,Z2601⟩,Z3422⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5201,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4218,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1126 86),Z5414,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6642 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z351 4),(R Z4624 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1331,Z5704,Z1331,Z1331⟩,⟨(R u106 Z2282 106),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4822 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),Z5864,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3498⟩,⟨⟨(R u86 Z903 86),Z5234,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6274,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2759 53),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4290,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1179 u95 95),Z5554,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2181 106),(R Z6702 u47 47),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z392 1),Z4681,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5811,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u103 Z2444 103),(R (R Z7127 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R Z3237 u47 47)⟩,⟨⟨Z655,(R Z4874 u78 78),Z655,Z655⟩,⟨(R Z1736 u42 42),Z5982,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2697,(R (R Z7642 u64 64) u128 128),Z2697,Z2697⟩,Z3596⟩,⟨⟨(R u4 Z978 4),Z5294,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R Z6338 u47 47),Z1966,Z1966⟩,(R u53 Z2817 53),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3993 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z5338,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2022 103),Z6442,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2904⟩,⟨⟨(R u65 Z218 65),Z4406,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),Z5575,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,Z6842,Z2223,Z2223⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z487 u78 78),(R Z4770 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1450,(R Z5833 u109 109),Z1450,Z1450⟩,⟨(R Z2505 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3382⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4896 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1815,Z6102,Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R Z7750 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1110 86),Z5399,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2059 103),Z6545,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z315 79),Z4494,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1305,Z5679,Z1305,Z1305⟩,⟨Z2250,(R (R Z6958 u64 64) u128 128),Z2250,Z2250⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4793 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,Z5850,Z1519,Z1519⟩,⟨Z2610,(R (R Z7397 u64 64) u128 128),Z2610,Z2610⟩,Z3428⟩,⟨⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6190,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4228,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1131,Z5523,Z1131,Z1131⟩,⟨(R u121 Z2125 121),(R Z6662 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z365 68),(R Z4648 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R Z5792 u109 109),Z1337,Z1337⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3203⟩,⟨⟨(R u68 Z592 68),(R Z4840 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5868,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2671,(R (R Z7530 u64 64) u128 128),Z2671,Z2671⟩,Z3545⟩,⟨⟨(R Z938 u27 27),Z5278,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,(R u117 Z2782 117),Z3829⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4303,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5558,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2185 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z421 65),Z4690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z5815,Z1394,Z1394⟩,⟨Z2454,Z7135,Z2454,Z2454⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z663,(R (R Z4880 u78 78) u109 109),Z663,Z663⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨Z2703,(R (R Z7666 u64 64) u128 128),Z2703,Z2703⟩,Z3633⟩,⟨⟨(R u4 Z986 4),Z5303,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,(R u117 (R u103 Z2835 103) 117),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4013 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5362,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2027 103),Z6474,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2909 u128 128)⟩,⟨⟨(R Z249 u22 22),Z4412,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1268 121),Z5579,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R (R Z6862 u64 64) u128 128),Z2230,Z2230⟩,Z3052⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4777 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1472,(R Z5837 u109 109),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3388⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4900 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1827 4),Z6118,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1116 86),Z5403,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2064 103),(R (R Z6566 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2932 121)⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨Z1313,Z5689,Z1313,Z1313⟩,⟨(R u106 Z2269 106),Z6976,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z563 4),(R Z4797 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1535 86),Z5854,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2634,(R Z7449 u46 46),Z2634,Z2634⟩,Z3469⟩,⟨⟨Z859,Z5226,Z859,Z859⟩,⟨(R u68 Z1863 68),Z6226,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4243,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5527,Z1146,Z1146⟩,⟨(R u106 Z2169 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z372 68),Z4660,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1369 91),Z5797,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2386 106),(R Z7064 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z609,(R Z4847 u78 78),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5872,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z7574 u46 46),Z2678,Z2678⟩,Z3583⟩,⟨⟨(R u91 Z952 91),Z5283,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1950 u46 46),Z6302,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u117 (R u86 Z2786 86) 117),Z3840⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4376,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5562 u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),Z4699,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5819 u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7157 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3331⟩,⟨⟨(R Z676 u46 46),(R Z4884 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨Z2707,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2707,Z2707⟩,Z3642⟩,⟨⟨(R u68 Z999 68),Z5309,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),Z6374,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u117 Z2845 117),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2878⟩,⟨⟨(R u1 Z180 1),Z4396,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),Z5567,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),(R (R Z6778 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3013 57)⟩,⟨⟨Z452,Z4719,Z452,Z452⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5824 u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2484,(R (R Z7172 u64 64) u128 128),Z2484,Z2484⟩,Z3353⟩,⟨⟨(R u79 Z736 79),(R Z4889 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u103 Z1796 103),Z6074,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2715,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2715,Z2715⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4023 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z5388,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2050,(R (R Z6492 u64 64) u128 128),Z2050,Z2050⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z276 u78 78),Z4418,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2237,Z2237⟩,Z3076⟩,⟨⟨(R u79 Z532 79),(R Z4782 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1497 u95 95),Z5842,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2576,Z7357,Z2576,Z2576⟩,Z3417⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5196,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),Z6146,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4200,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1123 86),Z5411,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2095 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z345 4),Z4610,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z5701,Z1325,Z1325⟩,⟨(R u106 Z2279 106),(R Z6997 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z4819 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),Z5860,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,Z7477,Z2660,Z2660⟩,Z3489⟩,⟨⟨(R u86 Z895 86),Z5231,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4266,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1176 u95 95),(R Z5551 u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2177 106),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2973 121)⟩,⟨⟨Z384,Z4676,Z384,Z384⟩,⟨(R u91 Z1387 91),Z5807,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u103 Z2435 103),(R (R Z7081 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4871 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2693,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2693,Z2693⟩,Z3591⟩,⟨⟨Z970,(R Z5289 u109 109),Z970,Z970⟩,⟨Z1963,Z6326,Z1963,Z1963⟩,(R u53 Z2807 53),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z5335,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2016 103),Z6426,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z207 65),Z4402,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5571,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2220,(R (R Z6792 u64 64) u128 128),Z2220,Z2220⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z466 u42 42),Z4727,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1438 96),(R Z5830 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2498,(R (R Z7237 u64 64) u128 128),Z2498,Z2498⟩,Z3373⟩,⟨⟨(R u79 Z744 79),(R Z4893 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u103 Z1803 103),Z6094,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2721 53),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5394 u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4482 u109 109),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1299,Z5676,Z1299,Z1299⟩,⟨Z2241,(R (R Z6916 u64 64) u128 128),Z2241,Z2241⟩,Z3098⟩,⟨⟨(R u4 Z548 4),(R Z4790 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,Z5847,Z1506,Z1506⟩,⟨Z2607,(R (R Z7392 u46 46) u47 47),Z2607,Z2607⟩,Z3424⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5202,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1851 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4219,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1127 86),Z5415,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6646,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z352 4),(R Z4626 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1334,Z5706,Z1334,Z1334⟩,⟨(R u106 Z2284 106),(R (R Z7015 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z4823 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5865,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2666,(R (R Z7488 u64 64) u128 128),Z2666,Z2666⟩,Z3501⟩,⟨⟨(R u86 Z908 86),Z5249,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1924,(R Z6278 u46 46),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4291,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1180 u95 95),Z5555,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2182 106),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z398 1),Z4682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1391 91),Z5812,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z7131,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,(R Z3258 u128 128)⟩,⟨⟨Z657,(R Z4875 u78 78),Z657,Z657⟩,⟨(R Z1738 u42 42),Z5986,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2698,(R (R Z7651 u64 64) u128 128),Z2698,Z2698⟩,Z3613⟩,⟨⟨(R u4 Z980 4),Z5295,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6342,Z1968,Z1968⟩,(R u53 Z2821 53),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),Z5339,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2024 103),(R (R Z6446 u64 64) u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z219 65),Z4408,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z5576,Z1235,Z1235⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,(R Z4772 u78 78),Z493,Z493⟩,⟨Z1469,(R Z5834 u109 109),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4897 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u53 Z2727 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1113 86),Z5400,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2060 103),Z6546,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4498,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1309,(R Z5680 u109 109),Z1309,Z1309⟩,⟨(R Z2264 u42 42),(R Z6967 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3102⟩,⟨⟨(R u4 Z557 4),(R Z4794 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1527 96),Z5851,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2611,Z7399,Z2611,Z2611⟩,Z3430⟩,⟨⟨(R u65 Z843 65),Z5206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4230,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,(R Z5524 u109 109),Z1134,Z1134⟩,⟨(R u106 Z2163 106),Z6666,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z366 68),Z4649,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R Z5793 u109 109),Z1338,Z1338⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3204⟩,⟨⟨Z595,(R (R Z4841 u78 78) u109 109),Z595,Z595⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5869,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2672,(R (R Z7556 u64 64) u128 128),Z2672,Z2672⟩,Z3550⟩,⟨⟨(R Z941 u27 27),Z5280,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z6290 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 (R u86 Z2783 86) 117),Z3830⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5559 u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u106 Z2186 106),(R (R Z6712 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z422 65),Z4696,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1409,Z5816,Z1409,Z1409⟩,⟨Z2472,(R (R Z7136 u64 64) u128 128),Z2472,Z2472⟩,(R Z3263 u95 95)⟩,⟨⟨Z664,(R (R Z4881 u78 78) u109 109),Z664,Z664⟩,⟨(R u106 Z1752 106),Z6010,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2704,(R (R Z7672 u64 64) u128 128),Z2704,Z2704⟩,Z3637⟩,⟨⟨(R u4 Z987 4),Z5305,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,(R u117 Z2836 117),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5382 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2028 103),(R Z6478 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z2910 u128 128)⟩,⟨⟨Z250,Z4413,Z250,Z250⟩,⟨(R u121 Z1270 121),Z5580,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R (R Z6868 u64 64) u128 128),Z2232,Z2232⟩,Z3072⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4778 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1473,Z5838,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7292 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩,⟨⟨Z758,(R Z4901 u78 78),Z758,Z758⟩,⟨(R u4 Z1828 4),Z6126,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z7759 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4048 u78 78),Z88,Z88⟩,⟨(R u86 Z1117 86),Z5404,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2065 103),(R (R Z6568 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z335 4),Z4594,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,Z5690,Z1317,Z1317⟩,⟨(R u106 Z2270 106),(R Z6978 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z564 4),(R Z4798 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5855,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2635,(R (R Z7452 u64 64) u128 128),Z2635,Z2635⟩,Z3470⟩,⟨⟨Z864,(R Z5227 u109 109),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4246,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1151,Z5528,Z1151,Z1151⟩,⟨(R u106 Z2173 106),(R Z6678 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z373 68),Z4662,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1375 91),Z5798,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2391 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z619,(R Z4848 u78 78),Z619,Z619⟩,⟨(R u65 Z1689 65),Z5954,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z7575 u47 47),Z2681,Z2681⟩,Z3585⟩,⟨⟨(R u91 Z954 91),Z5284,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,(R u117 Z2787 117),Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4386,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1212 86),(R Z5563 u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2191,(R Z6744 u46 46),Z2191,Z2191⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),(R Z5820 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3337⟩,⟨⟨(R Z677 u46 46),(R Z4885 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1787 u39 39),(R (R Z6026 u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2709,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2709,Z2709⟩,Z3644⟩,⟨⟨(R u68 Z1002 68),Z5310,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),Z6378,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 (R u103 Z2846 103) 117),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25159 ok25159)
